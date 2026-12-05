/-
  PgValkeyInvalidation.Spec
  Frozen formal model for the PostgreSQL + Valkey/Redis fenced version-floor
  cache invalidation protocol (Pure Core Lean 4 v4.35.0, zero external deps).
-/
namespace PgValkeyInvalidation

abbrev Key := String
abbrev Val := String
abbrev Version := Nat
abbrev GenId := Nat

/-- Non-reissuable fencing token `(timeline, seq)` with lexicographic order. -/
structure FenceToken where
  timeline : Nat
  seq : Nat
  deriving DecidableEq, Inhabited

namespace FenceToken

def lt (a b : FenceToken) : Prop :=
  a.timeline < b.timeline ∨ (a.timeline = b.timeline ∧ a.seq < b.seq)

def le (a b : FenceToken) : Prop :=
  a = b ∨ lt a b

instance : LT FenceToken := ⟨lt⟩
instance : LE FenceToken := ⟨le⟩

instance (a b : FenceToken) : Decidable (a < b) :=
  inferInstanceAs (Decidable (a.timeline < b.timeline ∨ (a.timeline = b.timeline ∧ a.seq < b.seq)))

instance (a b : FenceToken) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a = b ∨ a < b))

theorem lt_def (a b : FenceToken) :
    (a < b) ↔ a.timeline < b.timeline ∨ (a.timeline = b.timeline ∧ a.seq < b.seq) :=
  Iff.rfl

theorem le_def (a b : FenceToken) :
    (a ≤ b) ↔ a = b ∨ a < b :=
  Iff.rfl

theorem lt_irrefl (a : FenceToken) : ¬ (a < a) := by
  intro h
  rcases h with h | ⟨_, h⟩ <;> omega

theorem lt_trans {a b c : FenceToken} (hab : a < b) (hbc : b < c) : a < c := by
  rcases hab with h1 | ⟨ht1, hs1⟩ <;> rcases hbc with h2 | ⟨ht2, hs2⟩
  · left; omega
  · left; omega
  · left; omega
  · right; exact ⟨ht1.trans ht2, Nat.lt_trans hs1 hs2⟩

theorem le_refl (a : FenceToken) : a ≤ a :=
  Or.inl rfl

theorem le_trans {a b c : FenceToken} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  rcases hab with rfl | hab
  · exact hbc
  · rcases hbc with rfl | hbc
    · exact Or.inr hab
    · exact Or.inr (lt_trans hab hbc)

theorem lt_of_lt_of_le {a b c : FenceToken} (hab : a < b) (hbc : b ≤ c) : a < c := by
  rcases hbc with rfl | hbc
  · exact hab
  · exact lt_trans hab hbc

theorem lt_of_le_of_lt {a b c : FenceToken} (hab : a ≤ b) (hbc : b < c) : a < c := by
  rcases hab with rfl | hab
  · exact hbc
  · exact lt_trans hab hbc

theorem ne_of_lt {a b : FenceToken} (hab : a < b) : a ≠ b := by
  intro h; subst h; exact lt_irrefl a hab

theorem not_le_of_lt {a b : FenceToken} (hab : a < b) : ¬ (b ≤ a) := by
  intro hba
  exact lt_irrefl a (lt_of_lt_of_le hab hba)

theorem le_antisymm {a b : FenceToken} (hab : a ≤ b) (hba : b ≤ a) : a = b := by
  rcases hab with rfl | hab
  · rfl
  · exact absurd hba (not_le_of_lt hab)

theorem lt_of_timeline_lt {a b : FenceToken} (h : a.timeline < b.timeline) : a < b :=
  Or.inl h

theorem lt_succ_seq (t s : Nat) : (⟨t, s⟩ : FenceToken) < ⟨t, s + 1⟩ :=
  Or.inr ⟨rfl, Nat.lt_succ_self s⟩

theorem lt_timeline_bump {t1 t2 : Nat} (h : t1 < t2) (s1 s2 : Nat) :
    (⟨t1, s1⟩ : FenceToken) < ⟨t2, s2⟩ :=
  Or.inl h

end FenceToken

/-- Cache metadata lifecycle state. -/
inductive MetaStatus where
  | READY
  | REBUILDING
  deriving DecidableEq, Inhabited

/-- Committed database row state for a key. -/
structure DbEntry where
  ver : Version
  val : Val
  deriving DecidableEq, Inhabited

/-- Per-key cache record storing floor metadata and optional installed entry. -/
structure CacheEntry where
  floorTok : Option FenceToken
  floorVer : Version
  installed : Option (FenceToken × Version × Val)
  deriving DecidableEq, Inhabited

def CacheEntry.empty : CacheEntry :=
  { floorTok := none, floorVer := 0, installed := none }

/-- Snapshot captured by a reader from PostgreSQL. -/
structure Snapshot where
  tok : FenceToken
  gen : GenId
  key : Key
  ver : Version
  val : Val
  deriving DecidableEq, Inhabited

-- ============================================================================
-- Naive Unfenced Cache-Aside Model (Demonstrates Stale Late-Fill Race)
-- ============================================================================

structure NaiveState where
  db : Key → DbEntry
  cache : Key → Option (Version × Val)
  pendingInvalidations : List (Key × Version)
  snapshots : List (Key × Version × Val)

inductive NaiveStep : NaiveState → NaiveState → Prop where
  | readerSnapshot (s : NaiveState) (k : Key) :
      NaiveStep s
        { s with snapshots := (k, (s.db k).ver, (s.db k).val) :: s.snapshots }
  | dbWrite (s : NaiveState) (k : Key) (newVer : Version) (newVal : Val)
      (h_gt : newVer > (s.db k).ver) :
      NaiveStep s
        { s with
          db := fun k' => if k' = k then { ver := newVer, val := newVal } else s.db k'
          pendingInvalidations := (k, newVer) :: s.pendingInvalidations }
  | invalidate (s : NaiveState) (k : Key) (v : Version)
      (h_mem : (k, v) ∈ s.pendingInvalidations) :
      NaiveStep s
        { s with
          cache := fun k' => if k' = k then none else s.cache k'
          pendingInvalidations := s.pendingInvalidations.filter (· ≠ (k, v)) }
  | naiveFill (s : NaiveState) (k : Key) (v : Version) (val : Val)
      (h_snap : (k, v, val) ∈ s.snapshots) :
      NaiveStep s
        { s with
          cache := fun k' => if k' = k then some (v, val) else s.cache k' }

inductive NaiveStepsN : Nat → NaiveState → NaiveState → Prop where
  | zero (s : NaiveState) : NaiveStepsN 0 s s
  | step {n : Nat} {s1 s2 s3 : NaiveState} :
      NaiveStep s1 s2 → NaiveStepsN n s2 s3 → NaiveStepsN (n + 1) s1 s3

-- ============================================================================
-- Fenced Version-Floor Protocol State & Safety Specification
-- ============================================================================

/-- Insert a key into a list while preserving membership uniqueness. -/
def insertKey (k : Key) (ks : List Key) : List Key :=
  if k ∈ ks then ks else k :: ks

theorem mem_insertKey (x k : Key) (ks : List Key) :
    x ∈ insertKey k ks ↔ x = k ∨ x ∈ ks := by
  unfold insertKey
  split
  · constructor
    · intro hx; exact Or.inr hx
    · intro hx; rcases hx with rfl | hx <;> assumption
  · simp [List.mem_cons]

/-- Union two key lists. -/
def unionKeys (xs ys : List Key) : List Key :=
  ys.foldl (fun acc y => insertKey y acc) xs

theorem mem_unionKeys_foldl (x : Key) (ys acc : List Key) :
    x ∈ ys.foldl (fun a y => insertKey y a) acc ↔ x ∈ acc ∨ x ∈ ys := by
  induction ys generalizing acc with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons, ih, mem_insertKey, List.mem_cons, or_left_comm, or_assoc]

theorem mem_unionKeys (x : Key) (xs ys : List Key) :
    x ∈ unionKeys xs ys ↔ x ∈ xs ∨ x ∈ ys :=
  mem_unionKeys_foldl x ys xs

/-- Full protocol state combining PostgreSQL authority, Redis/Valkey cache state,
    and ghost provenance/watermark tracking. -/
structure SystemState where
  pgAuthToken : FenceToken
  pgActiveGen : GenId
  cacheMeta : Option (FenceToken × GenId × MetaStatus)
  lastOpenedEpoch : Option (FenceToken × GenId)
  trackedKeys : List Key
  knownKeys : List Key
  pendingInvalidations : List (FenceToken × Key × Version)
  invalidationWatermark : FenceToken → Key → Version
  db : Key → DbEntry
  history : FenceToken → Key → Version → Option Val
  cache : Key → CacheEntry
  snapshots : List Snapshot

/-- Strictly readable cache value at key `k`: requires `cacheMeta = READY`
    and an installed entry carrying the active `curTok`. -/
def readableAt (s : SystemState) (k : Key) : Option (Version × Val) :=
  match s.cacheMeta with
  | some (curTok, _, .READY) =>
    match (s.cache k).installed with
    | some (itok, v, val) =>
      if itok = curTok then some (v, val) else none
    | none => none
  | _ => none

/-- Cache metadata is fenced (`none` or `REBUILDING`). -/
def CacheNotReady (m : Option (FenceToken × GenId × MetaStatus)) : Prop :=
  match m with
  | none => True
  | some (_, _, .REBUILDING) => True
  | some (_, _, .READY) => False

instance (m : Option (FenceToken × GenId × MetaStatus)) : Decidable (CacheNotReady m) := by
  cases m with
  | none => exact isTrue trivial
  | some p =>
    rcases p with ⟨t, g, st⟩
    cases st <;> simp [CacheNotReady] <;> infer_instance

def initToken : FenceToken := ⟨1, 1⟩

/-- Initial clean protocol state after initial startup open. -/
def SystemState.init : SystemState :=
  { pgAuthToken := initToken
    pgActiveGen := 1
    cacheMeta := some (initToken, 1, .READY)
    lastOpenedEpoch := some (initToken, 1)
    trackedKeys := []
    knownKeys := []
    pendingInvalidations := []
    invalidationWatermark := fun _ _ => 0
    db := fun _ => { ver := 0, val := "" }
    history := fun tok _ v => if tok = initToken ∧ v = 0 then some "" else none
    cache := fun _ => CacheEntry.empty
    snapshots := [] }

/-- Cold startup state before the very first `recoverCacheFromPg` reopen. -/
def SystemState.boot : SystemState :=
  { SystemState.init with
    cacheMeta := none
    lastOpenedEpoch := none }

/-- Inductive safety invariant for the fenced version-floor protocol. -/
structure CacheConsistent (s : SystemState) : Prop where
  meta_ready_eq : ∀ curTok curGen,
    s.cacheMeta = some (curTok, curGen, .READY) →
    curTok = s.pgAuthToken ∧ curGen = s.pgActiveGen
  meta_rebuilding_le : ∀ curTok curGen,
    s.cacheMeta = some (curTok, curGen, .REBUILDING) →
    curTok ≤ s.pgAuthToken ∧ curGen ≤ s.pgActiveGen
  opened_le : ∀ tok gen,
    s.lastOpenedEpoch = some (tok, gen) →
    tok ≤ s.pgAuthToken ∧ gen ≤ s.pgActiveGen
  meta_some_opened : ∀ curTok curGen st,
    s.cacheMeta = some (curTok, curGen, st) →
    s.lastOpenedEpoch = some (curTok, curGen)
  snap_sound : ∀ snap ∈ s.snapshots,
    snap.tok ≤ s.pgAuthToken ∧
    snap.gen ≤ s.pgActiveGen ∧
    s.history snap.tok snap.key snap.ver = some snap.val ∧
    (snap.tok = s.pgAuthToken → snap.ver ≤ (s.db snap.key).ver)
  history_tok_le : ∀ tok k v val,
    s.history tok k v = some val → tok ≤ s.pgAuthToken
  history_active_le : ∀ k v val,
    s.history s.pgAuthToken k v = some val → v ≤ (s.db k).ver
  history_active_current : ∀ k,
    s.history s.pgAuthToken k (s.db k).ver = some (s.db k).val
  pending_sound : ∀ tok k v,
    (tok, k, v) ∈ s.pendingInvalidations →
    tok ≤ s.pgAuthToken ∧ (tok = s.pgAuthToken → v ≤ (s.db k).ver)
  watermark_le_db : ∀ k,
    s.invalidationWatermark s.pgAuthToken k ≤ (s.db k).ver
  watermark_covered : ∀ k,
    s.invalidationWatermark s.pgAuthToken k = (s.db k).ver ∨
    (s.pgAuthToken, k, (s.db k).ver) ∈ s.pendingInvalidations
  known_keys_cover_db : ∀ k,
    0 < (s.db k).ver → k ∈ s.knownKeys
  tracked_keys_cover_wm : ∀ curTok curGen k,
    s.cacheMeta = some (curTok, curGen, .READY) →
    0 < s.invalidationWatermark curTok k →
    k ∈ s.trackedKeys
  floor_tok_ready : ∀ curTok curGen k ftok,
    s.cacheMeta = some (curTok, curGen, .READY) →
    (s.cache k).floorTok = some ftok →
    ftok = curTok ∧
    s.invalidationWatermark curTok k ≤ (s.cache k).floorVer ∧
    (s.cache k).floorVer ≤ (s.db k).ver
  floor_none_ver : ∀ k,
    (s.cache k).floorTok = none → (s.cache k).floorVer = 0
  installed_tok_le : ∀ k itok iv ival,
    (s.cache k).installed = some (itok, iv, ival) →
    itok ≤ s.pgAuthToken ∧ s.history itok k iv = some ival
  installed_ready_ge_wm : ∀ curTok curGen k iv ival,
    s.cacheMeta = some (curTok, curGen, .READY) →
    (s.cache k).installed = some (curTok, iv, ival) →
    s.invalidationWatermark curTok k ≤ iv

end PgValkeyInvalidation
