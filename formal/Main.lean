/-
  Main.lean — `pg_valkey_replay_lean`
  Pure Core Lean 4 executable replaying `ActionTrace/v1` JSON traces (from argv[1]
  file or stdin) and emitting the exact JSON array of per-step observations
  matching `Reference.apply` / `Model` in `joint_replay.py`.
-/
import PgValkeyInvalidation.Spec

open PgValkeyInvalidation

private inductive JVal where
  | null
  | bool (b : Bool)
  | num (raw : String)
  | str (s : String)
  | arr (items : List JVal)
  | obj (fields : List (String × JVal))

private def JVal.get? : JVal → String → Option JVal
  | .obj fields, key => fields.lookup key
  | _, _ => none

private def JVal.asStr? : JVal → Option String
  | .str s => some s
  | _ => none

private def JVal.asNat? : JVal → Option Nat
  | .str s => s.toNat?
  | .num s => s.toNat?
  | _ => none

private def JVal.asArr? : JVal → Option (List JVal)
  | .arr xs => some xs
  | _ => none

private def skipWs : List Char → List Char
  | c :: cs => if c == ' ' || c == '\t' || c == '\n' || c == '\r' then skipWs cs else c :: cs
  | [] => []

private def hexVal? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (10 + c.toNat - 'a'.toNat)
  else if 'A' ≤ c && c ≤ 'F' then some (10 + c.toNat - 'A'.toNat)
  else none

private def unescapeChar (c : Char) : Option Char :=
  if c == '"' then some '"'
  else if c == '\\' then some '\\'
  else if c == '/' then some '/'
  else if c == 'b' then some '\x08'
  else if c == 'f' then some '\x0c'
  else if c == 'n' then some '\n'
  else if c == 'r' then some '\r'
  else if c == 't' then some '\t'
  else none

private partial def parseStr (acc : List Char) : List Char → Except String (String × List Char)
  | [] => .error "Unterminated JSON string"
  | '"' :: rest => .ok (String.ofList acc.reverse, rest)
  | '\\' :: 'u' :: a :: b :: c :: d :: r =>
    match hexVal? a, hexVal? b, hexVal? c, hexVal? d with
    | some d1, some d2, some d3, some d4 =>
      parseStr (Char.ofNat (((d1 * 16 + d2) * 16 + d3) * 16 + d4) :: acc) r
    | _, _, _, _ => .error "Invalid unicode escape"
  | '\\' :: c :: r =>
    match unescapeChar c with
    | some ch => parseStr (ch :: acc) r
    | none => .error "Invalid escape sequence"
  | '\\' :: [] => .error "Truncated escape"
  | c :: r => parseStr (c :: acc) r

private def takeNum (acc : List Char) : List Char → (String × List Char)
  | c :: r =>
    if c.isDigit || c == '-' || c == '+' || c == '.' || c == 'e' || c == 'E' then
      takeNum (c :: acc) r
    else
      (String.ofList acc.reverse, c :: r)
  | [] => (String.ofList acc.reverse, [])

mutual
  private partial def parseVal (cs : List Char) : Except String (JVal × List Char) :=
    match skipWs cs with
    | [] => .error "Unexpected end of JSON"
    | '"' :: rest =>
      match parseStr [] rest with
      | .ok (s, r) => .ok (.str s, r)
      | .error e => .error e
    | '[' :: rest => parseArr [] rest
    | '{' :: rest => parseObj [] rest
    | c :: rest =>
      if c == 't' && rest.take 3 == ['r', 'u', 'e'] then .ok (.bool true, rest.drop 3)
      else if c == 'f' && rest.take 4 == ['a', 'l', 's', 'e'] then .ok (.bool false, rest.drop 4)
      else if c == 'n' && rest.take 3 == ['u', 'l', 'l'] then .ok (.null, rest.drop 3)
      else if c == '-' || c.isDigit then
        let (raw, rest') := takeNum [c] rest
        .ok (.num raw, rest')
      else .error ("Unexpected character: " ++ String.singleton c)

  private partial def parseArr (acc : List JVal) (xs : List Char) : Except String (JVal × List Char) :=
    match skipWs xs with
    | ']' :: r => .ok (.arr acc.reverse, r)
    | xs' =>
      match parseVal xs' with
      | .error e => .error e
      | .ok (v, r) =>
        match skipWs r with
        | ',' :: r' => parseArr (v :: acc) r'
        | ']' :: r' => .ok (.arr (v :: acc).reverse, r')
        | _ => .error "Expected ',' or ']' in array"

  private partial def parseObj (acc : List (String × JVal)) (xs : List Char) :
      Except String (JVal × List Char) :=
    match skipWs xs with
    | '}' :: r => .ok (.obj acc.reverse, r)
    | '"' :: r =>
      match parseStr [] r with
      | .error e => .error e
      | .ok (key, afterKey) =>
        match skipWs afterKey with
        | ':' :: afterCol =>
          match parseVal afterCol with
          | .error e => .error e
          | .ok (val, afterVal) =>
            match skipWs afterVal with
            | ',' :: r' => parseObj ((key, val) :: acc) r'
            | '}' :: r' => .ok (.obj ((key, val) :: acc).reverse, r')
            | _ => .error "Expected ',' or '}' in object"
        | _ => .error "Expected ':' after key"
    | _ => .error "Expected key or '}' in object"
end

private def parseJson (input : String) : Except String JVal :=
  match parseVal input.toList with
  | .error e => .error e
  | .ok (v, rest) =>
    match skipWs rest with
    | [] => .ok v
    | _ => .error "Trailing characters after JSON"

private def escapeChar (c : Char) : String :=
  if c == '"' then "\\\""
  else if c == '\\' then "\\\\"
  else if c == '\n' then "\\n"
  else if c == '\r' then "\\r"
  else if c == '\t' then "\\t"
  else if c == '\x08' then "\\b"
  else if c == '\x0c' then "\\f"
  else String.singleton c

private def jsonStr (s : String) : String :=
  "\"" ++ String.join (s.toList.map escapeChar) ++ "\""

private def jsonOptStr : Option String → String
  | some s => jsonStr s
  | none => "null"

private structure Epoch where
  timeline : String
  seq : String
  gen : String

private def Epoch.beq (a b : Epoch) : Bool :=
  a.timeline == b.timeline && a.seq == b.seq && a.gen == b.gen

private structure CacheMeta where
  epoch : Epoch
  status : String

private structure CachedVal where
  epoch : Epoch
  ver : Nat
  val : String

private def assocInsert {α : Type} (xs : List (String × α)) (k : String) (v : α) : List (String × α) :=
  (k, v) :: xs.filter (fun p => p.1 != k)

private def assocErase {α : Type} (xs : List (String × α)) (k : String) : List (String × α) :=
  xs.filter (fun p => p.1 != k)

private structure ReplayState where
  epoch : Epoch
  lastOpenedEpoch : Option Epoch
  db : List (String × (String × Nat))
  metaState : Option CacheMeta
  floors : List (String × Nat)
  tracked : List String
  values : List (String × CachedVal)

private def ReplayState.init : ReplayState :=
  let initEpoch : Epoch := { timeline := "1", seq := "0", gen := "gen0" }
  { epoch := initEpoch
    lastOpenedEpoch := some initEpoch
    db := []
    metaState := some { epoch := initEpoch, status := "READY" }
    floors := []
    tracked := []
    values := [] }

private def checkEpoch (m : Option CacheMeta) (e : Epoch) : Option String :=
  match m with
  | none => some "REJECT_WIPE_MISSING_META"
  | some cm =>
    if cm.status != "READY" then some "REJECT_NOT_READY"
    else if !Epoch.beq cm.epoch e then some "REJECT_EPOCH"
    else none

private def checkIntegrity (s : ReplayState) (k : String) : Option String :=
  if k ∈ s.tracked && (s.floors.lookup k).isNone then
    some "REJECT_FLOOR_METADATA_LOST"
  else
    none

private def modelGet (s : ReplayState) (e : Epoch) (k : String) : String × Option String :=
  match checkEpoch s.metaState e <|> checkIntegrity s k with
  | some err => (err, none)
  | none =>
    match s.values.lookup k with
    | none => ("MISS", none)
    | some entry =>
      let floor := (s.floors.lookup k).getD 0
      if !Epoch.beq entry.epoch e || entry.ver < floor then ("MISS", none)
      else ("HIT", some entry.val)

private def modelFill (s : ReplayState) (e : Epoch) (k : String) (ver : Nat) (val : String) :
    ReplayState × String :=
  match checkEpoch s.metaState e <|> checkIntegrity s k with
  | some err => (s, err)
  | none =>
    if (s.floors.lookup k).any (ver < ·) then (s, "REJECT_BELOW_FLOOR")
    else
      let notNewer :=
        match s.values.lookup k with
        | some old => Epoch.beq old.epoch e && ver ≤ old.ver
        | none => false
      if notNewer then (s, "REJECT_NOT_NEWER")
      else
        let (floors', tracked') :=
          if (s.floors.lookup k).isNone then (assocInsert s.floors k ver, insertKey k s.tracked)
          else (s.floors, s.tracked)
        ({ s with
           floors := floors'
           tracked := tracked'
           values := assocInsert s.values k { epoch := e, ver := ver, val := val } }, "INSTALLED")

private def modelAdvance (s : ReplayState) (e : Epoch) (k : String) (ver : Nat) :
    ReplayState × String :=
  match checkEpoch s.metaState e <|> checkIntegrity s k with
  | some err => (s, err)
  | none =>
    let newFloor := max ver ((s.floors.lookup k).getD 0)
    let newValues :=
      match s.values.lookup k with
      | some entry => if entry.ver < newFloor then assocErase s.values k else s.values
      | none => s.values
    ({ s with
       floors := assocInsert s.floors k newFloor
       tracked := insertKey k s.tracked
       values := newValues }, "ADVANCED")

private def modelFence (s : ReplayState) (e : Epoch) : ReplayState × String :=
  match checkEpoch s.metaState e with
  | some err => (s, err)
  | none =>
    match s.metaState with
    | none => (s, "REJECT_WIPE_MISSING_META")
    | some cm => ({ s with metaState := some { cm with status := "REBUILDING" } }, "FENCED")

private def epochToToken (e : Epoch) : Except String FenceToken :=
  match e.timeline.toNat?, e.seq.toNat? with
  | some t, some seq => .ok { timeline := t, seq := seq }
  | none, _ => .error ("Invalid timeline: " ++ e.timeline)
  | _, none => .error ("Invalid seq: " ++ e.seq)

private def reopenCommit (s : ReplayState) : ReplayState × String :=
  let newFloors := s.db.map (fun (k, (_, v)) => (k, v))
  ({ s with
     floors := newFloors
     tracked := newFloors.map (·.1)
     metaState := some { epoch := s.epoch, status := "READY" }
     lastOpenedEpoch := some s.epoch },
   "REOPENED")

private def checkReopenEpoch (prev cur : Epoch) : Except String (Option String) := do
  let oldTok ← epochToToken prev
  let newTok ← epochToToken cur
  if ¬ (oldTok < newTok) then return some "REJECT_NON_MONOTONIC"
  else if prev.gen == cur.gen then return some "REJECT_REUSED_GENERATION"
  else return none

private def checkOptionalEpochAndCommit (s : ReplayState) (prev? : Option Epoch) :
    Except String (ReplayState × String) :=
  match prev? with
  | none => .ok (reopenCommit s)
  | some prev =>
    match checkReopenEpoch prev s.epoch with
    | .error e => .error e
    | .ok (some dec) => .ok (s, dec)
    | .ok none => .ok (reopenCommit s)

private def modelReopen (s : ReplayState) : Except String (ReplayState × String) :=
  match s.metaState with
  | some cm =>
    if cm.status != "REBUILDING" then .ok (s, "REJECT_NOT_FENCED")
    else
      match checkReopenEpoch cm.epoch s.epoch with
      | .error e => .error e
      | .ok (some dec) => .ok (s, dec)
      | .ok none => checkOptionalEpochAndCommit s s.lastOpenedEpoch
  | none => checkOptionalEpochAndCommit s s.lastOpenedEpoch

private def parseEpochField : JVal → Except String Epoch
  | .arr [a, b, c] =>
    match a.asStr?, b.asStr?, c.asStr? with
    | some ts, some ss, some gs => .ok { timeline := ts, seq := ss, gen := gs }
    | _, _, _ => .error "epoch elements must be strings"
  | _ => .error "epoch must be a 3-element string array"

private def reqStr (step : JVal) (field : String) : Except String String :=
  match step.get? field >>= JVal.asStr? with
  | some s => .ok s
  | none => .error ("Missing string field: " ++ field)

private def reqNat (step : JVal) (field : String) : Except String Nat :=
  match step.get? field >>= JVal.asNat? with
  | some n => .ok n
  | none => .error ("Missing nat field: " ++ field)

private def execOp (s : ReplayState) (step : JVal) (op k : String) (e : Epoch) :
    Except String (ReplayState × String × Option String) :=
  if op == "write" then
    match reqStr step "value" with
    | .error err => .error err
    | .ok val =>
      let prevVer := match s.db.lookup k with | some (_, v) => v | none => 0
      .ok ({ s with db := assocInsert s.db k (val, prevVer + 1) }, "WROTE", some val)
  else if op == "fill" then
    match reqNat step "ver", reqStr step "value" with
    | .error err, _ => .error err
    | _, .error err => .error err
    | .ok ver, .ok val =>
      let (s', dec) := modelFill s e k ver val
      .ok (s', dec, none)
  else if op == "invalidate" then
    match reqNat step "ver" with
    | .error err => .error err
    | .ok ver =>
      let (s', dec) := modelAdvance s e k ver
      .ok (s', dec, none)
  else if op == "read" then
    let (dec, rv) := modelGet s e k
    .ok (s, dec, rv)
  else if op == "fence" then
    let (s', dec) := modelFence s e
    .ok (s', dec, none)
  else if op == "bump" then
    match reqNat step "timeline", reqStr step "gen", epochToToken s.epoch with
    | .error err, _, _ => .error err
    | _, .error err, _ => .error err
    | _, _, .error err => .error err
    | .ok t, .ok gen, .ok oldTok =>
      if t < oldTok.timeline then .error "timeline regressed"
      else
        let newSeq := if t == oldTok.timeline then oldTok.seq + 1 else 0
        .ok ({ s with epoch := { timeline := toString t, seq := toString newSeq, gen := gen } }, "BUMPED", none)
  else if op == "reopen" then
    match modelReopen s with
    | .error err => .error err
    | .ok (s', dec) => .ok (s', dec, none)
  else if op == "evict" then
    .ok ({ s with values := assocErase s.values k }, "EVICTED", none)
  else if op == "delete_floor" then
    .ok ({ s with floors := assocErase s.floors k }, "DELETED_FLOOR", none)
  else if op == "wipe" then
    .ok ({ s with metaState := none, values := [], floors := [], tracked := [] }, "WIPED", none)
  else
    .error ("unknown operation: " ++ op)

private def applyStep (s : ReplayState) (step : JVal) : Except String (ReplayState × String) :=
  match reqStr step "op" with
  | .error err => .error err
  | .ok op =>
    let k := (step.get? "key" >>= JVal.asStr?).getD "k"
    let eRes := match step.get? "epoch" with
      | some ev => parseEpochField ev
      | none => .ok s.epoch
    match eRes with
    | .error err => .error err
    | .ok e =>
      match execOp s step op k e with
      | .error err => .error err
      | .ok (s', decision, ret) =>
        let (_, readable) := modelGet s' s'.epoch k
        let floorStr := (s'.floors.lookup k).map toString
        let metaStatus := s'.metaState.map (·.status)
        let rowJson :=
          "{\"decision\":" ++ jsonStr decision ++
          ",\"return_val\":" ++ jsonOptStr ret ++
          ",\"readable_val\":" ++ jsonOptStr readable ++
          ",\"floor_ver\":" ++ jsonOptStr floorStr ++
          ",\"auth_timeline\":" ++ jsonStr s'.epoch.timeline ++
          ",\"auth_seq\":" ++ jsonStr s'.epoch.seq ++
          ",\"cache_gen\":" ++ jsonStr s'.epoch.gen ++
          ",\"meta_status\":" ++ jsonOptStr metaStatus ++ "}"
        .ok (s', rowJson)

private def runSteps (st : ReplayState) (acc : List String) : List JVal → Except String String
  | [] => .ok ("[" ++ String.intercalate "," acc.reverse ++ "]")
  | step :: rest =>
    match applyStep st step with
    | .error e => .error e
    | .ok (st', row) => runSteps st' (row :: acc) rest

private def runTrace (input : String) : Except String String :=
  match parseJson input with
  | .error e => .error e
  | .ok root =>
    match reqStr root "schema" with
    | .error e => .error e
    | .ok schema =>
      if schema != "ActionTrace/v1" then .error ("expected ActionTrace/v1, got " ++ schema)
      else
        match root.get? "steps" >>= JVal.asArr? with
        | some xs => runSteps ReplayState.init [] xs
        | none => .error "expected 'steps' array"

private partial def readLoop (stdin : IO.FS.Stream) (buf : ByteArray) : IO ByteArray := do
  let chunk ← stdin.read 4096
  if chunk.isEmpty then return buf
  else readLoop stdin (buf ++ chunk)

def main (args : List String) : IO UInt32 := do
  let inputResult ←
    match args with
    | [] | ["-"] =>
      let stdin ← IO.getStdin
      let buf ← readLoop stdin ByteArray.empty
      pure (match String.fromUTF8? buf with
        | some s => Except.ok s
        | none => Except.error "Stdin input is not valid UTF-8")
    | [path] =>
      try Except.ok <$> IO.FS.readFile path
      catch e => pure (Except.error ("Failed to read trace file: " ++ toString e))
    | _ => pure (Except.error "Usage: pg_valkey_replay_lean [trace.json | -]")
  match inputResult with
  | .error msg => IO.eprintln msg; return 1
  | .ok raw =>
    match runTrace raw with
    | .error err => IO.eprintln ("REPLAY_ERROR: " ++ err); return 1
    | .ok outJson => IO.println outJson; return 0
