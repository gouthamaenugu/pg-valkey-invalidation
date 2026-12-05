/-
  PgValkeyInvalidation.Protocol
  Executable and relational transitions for the fenced version-floor protocol.
-/
import PgValkeyInvalidation.Spec

namespace PgValkeyInvalidation

/-- Protocol decision outcomes emitted by executable transitions. -/
inductive Decision where
  | OK
  | HIT
  | MISS
  | ACCEPT_FILL
  | FLOOR_DELETED
  | NO_META_REBUILDING
  | REJECT_REBUILDING
  | REJECT_STALE_TOKEN
  | REJECT_STALE_GEN
  | REJECT_BELOW_FLOOR
  | REJECT_STALE_VERSION
  | REJECT_ALREADY_CURRENT
  | REJECT_FLOOR_METADATA_LOST
  | REJECT_NOT_FENCED
  | REJECT_NON_MONOTONIC_TOKEN
  | REJECT_NON_MONOTONIC_VERSION
  | REJECT_REUSED_GENERATION
  deriving DecidableEq, Inhabited

def Decision.toString : Decision → String
  | .OK => "OK"
  | .HIT => "HIT"
  | .MISS => "MISS"
  | .ACCEPT_FILL => "ACCEPT_FILL"
  | .FLOOR_DELETED => "FLOOR_DELETED"
  | .NO_META_REBUILDING => "NO_META_REBUILDING"
  | .REJECT_REBUILDING => "REJECT_REBUILDING"
  | .REJECT_STALE_TOKEN => "REJECT_STALE_TOKEN"
  | .REJECT_STALE_GEN => "REJECT_STALE_GEN"
  | .REJECT_BELOW_FLOOR => "REJECT_BELOW_FLOOR"
  | .REJECT_STALE_VERSION => "REJECT_STALE_VERSION"
  | .REJECT_ALREADY_CURRENT => "REJECT_ALREADY_CURRENT"
  | .REJECT_FLOOR_METADATA_LOST => "REJECT_FLOOR_METADATA_LOST"
  | .REJECT_NOT_FENCED => "REJECT_NOT_FENCED"
  | .REJECT_NON_MONOTONIC_TOKEN => "REJECT_NON_MONOTONIC_TOKEN"
  | .REJECT_NON_MONOTONIC_VERSION => "REJECT_NON_MONOTONIC_VERSION"
  | .REJECT_REUSED_GENERATION => "REJECT_REUSED_GENERATION"

/-- Commit a new version to PostgreSQL and enqueue a cache invalidation obligation. -/
def applyDbWrite (s : SystemState) (k : Key) (newVer : Version) (newVal : Val) :
    SystemState × Decision × Option Val :=
  if newVer ≤ (s.db k).ver then
    (s, .REJECT_NON_MONOTONIC_VERSION, none)
  else
    let s' :=
      { s with
        knownKeys := insertKey k s.knownKeys
        pendingInvalidations := (s.pgAuthToken, k, newVer) :: s.pendingInvalidations
        db := fun k' =>
          if k' = k then { ver := newVer, val := newVal } else s.db k'
        history := fun tok' k' v' =>
          if tok' = s.pgAuthToken ∧ k' = k ∧ v' = newVer then some newVal
          else s.history tok' k' v' }
    (s', .OK, some newVal)

/-- Capture a PostgreSQL snapshot bound to `(pgAuthToken, pgActiveGen)` and record it. -/
def applyReaderSnapshot (s : SystemState) (k : Key) :
    SystemState × Decision × Option Val :=
  let entry := s.db k
  let snap : Snapshot :=
    { tok := s.pgAuthToken
      gen := s.pgActiveGen
      key := k
      ver := entry.ver
      val := entry.val }
  ({ s with snapshots := snap :: s.snapshots }, .OK, some entry.val)

/-- Advance the Redis/Valkey floor for key `k` on invalidation `(tok, k, v)`,
    evicting any current-token cached value strictly below `newFloor`. -/
def applyInvalidatorAdvanceFloor (s : SystemState) (tok : FenceToken) (k : Key) (v : Version) :
    SystemState × Decision × Option Val :=
  match s.cacheMeta with
  | none => (s, .NO_META_REBUILDING, none)
  | some (_, _, .REBUILDING) => (s, .REJECT_REBUILDING, none)
  | some (curTok, _, .READY) =>
    if tok ≠ curTok then
      (s, .REJECT_STALE_TOKEN, none)
    else
      let entry := s.cache k
      if k ∈ s.trackedKeys ∧ entry.floorTok ≠ some curTok then
        (s, .REJECT_FLOOR_METADATA_LOST, none)
      else
        let oldFloor := if entry.floorTok = some curTok then entry.floorVer else 0
        let newFloor := max oldFloor v
        let newInstalled :=
          match entry.installed with
          | some (itok, iv, ival) =>
            if itok = curTok ∧ iv < newFloor then none else some (itok, iv, ival)
          | none => none
        let s' :=
          { s with
            trackedKeys := insertKey k s.trackedKeys
            pendingInvalidations := s.pendingInvalidations.filter (· ≠ (tok, k, v))
            invalidationWatermark := fun t' k' =>
              if t' = tok ∧ k' = k then max (s.invalidationWatermark t' k') v
              else s.invalidationWatermark t' k'
            cache := fun k' =>
              if k' = k then
                { floorTok := some curTok, floorVer := newFloor, installed := newInstalled }
              else s.cache k' }
        (s', .OK, none)

def commitFill (s : SystemState) (curTok : FenceToken) (newFloor : Version)
    (snap : Snapshot) : SystemState × Decision × Option Val :=
  ({ s with
     trackedKeys := insertKey snap.key s.trackedKeys
     cache := fun k' =>
       if k' = snap.key then
         { floorTok := some curTok
           floorVer := newFloor
           installed := some (curTok, snap.ver, snap.val) }
       else s.cache k' },
   .ACCEPT_FILL,
   some snap.val)

/-- Conditionally fill the cache from a reader snapshot, enforcing metadata readiness,
    token equality, generation equality, tracked-key floor integrity, and version floor. -/
def applyConditionalFill (s : SystemState) (snap : Snapshot) :
    SystemState × Decision × Option Val :=
  match s.cacheMeta with
  | none => (s, .NO_META_REBUILDING, none)
  | some (_, _, .REBUILDING) => (s, .REJECT_REBUILDING, none)
  | some (curTok, curGen, .READY) =>
    if snap.tok ≠ curTok then
      (s, .REJECT_STALE_TOKEN, none)
    else if snap.gen ≠ curGen then
      (s, .REJECT_STALE_GEN, none)
    else
      let entry := s.cache snap.key
      if snap.key ∈ s.trackedKeys ∧ entry.floorTok ≠ some curTok then
        (s, .REJECT_FLOOR_METADATA_LOST, none)
      else
        let effFloor := if entry.floorTok = some curTok then entry.floorVer else 0
        let newFloor := if entry.floorTok = some curTok then entry.floorVer else snap.ver
        if snap.ver < effFloor then
          (s, .REJECT_BELOW_FLOOR, none)
        else
          match entry.installed with
          | some (itok, iv, _) =>
            if itok = curTok then
              if snap.ver < iv then
                (s, .REJECT_STALE_VERSION, none)
              else if snap.ver = iv then
                (s, .REJECT_ALREADY_CURRENT, none)
              else
                commitFill s curTok newFloor snap
            else
              commitFill s curTok newFloor snap
          | none =>
            commitFill s curTok newFloor snap

/-- Fenced cache read enforcing READY metadata, tracked-key floor presence,
    and active token matching on the installed entry. -/
def applySafeCacheRead (s : SystemState) (k : Key) :
    SystemState × Decision × Option Val :=
  match s.cacheMeta with
  | none => (s, .NO_META_REBUILDING, none)
  | some (_, _, .REBUILDING) => (s, .REJECT_REBUILDING, none)
  | some (curTok, _, .READY) =>
    let entry := s.cache k
    if k ∈ s.trackedKeys ∧ entry.floorTok ≠ some curTok then
      (s, .REJECT_FLOOR_METADATA_LOST, none)
    else
      match entry.installed with
      | some (itok, _, val) =>
        if itok = curTok then (s, .HIT, some val)
        else (s, .MISS, none)
      | none => (s, .MISS, none)

/-- Evict only the cached value while preserving its version floor metadata. -/
def applyEvictValueKeepFloor (s : SystemState) (k : Key) :
    SystemState × Decision × Option Val :=
  ({ s with
     cache := fun k' =>
       if k' = k then { s.cache k with installed := none } else s.cache k' },
   .OK,
   none)

/-- Fault action: selectively delete floor metadata for `k` while `cacheMeta` stays `READY`. -/
def applySelectiveFloorLoss (s : SystemState) (k : Key) :
    SystemState × Decision × Option Val :=
  ({ s with
     cache := fun k' =>
       if k' = k then { s.cache k with floorTok := none, floorVer := 0 } else s.cache k' },
   .FLOOR_DELETED,
   none)

/-- Fault action: wipe Redis/Valkey completely (`FLUSHALL`), clearing `cacheMeta`, `trackedKeys`,
    and all per-key cache entries while PostgreSQL state survives. -/
def applyCacheFullWipe (s : SystemState) :
    SystemState × Decision × Option Val :=
  ({ s with
     cacheMeta := none
     trackedKeys := []
     cache := fun _ => CacheEntry.empty },
   .OK,
   none)

/-- Fence the cache into `REBUILDING` BEFORE PostgreSQL authority advances on failover. -/
def applyFencePromotion (s : SystemState) :
    SystemState × Decision × Option Val :=
  let newMeta :=
    match s.cacheMeta with
    | none => none
    | some (t, g, _) => some (t, g, .REBUILDING)
  ({ s with cacheMeta := newMeta }, .OK, none)

/-- Advance PostgreSQL authority to a strictly greater `(timeline, seq)` token after fencing,
    seeding `invalidationWatermark` and `history` from the surviving DB cut before READY. -/
def applyOpenNewEpoch (s : SystemState) (newTok : FenceToken) :
    SystemState × Decision × Option Val :=
  match s.cacheMeta with
  | some (_, _, .READY) => (s, .REJECT_NOT_FENCED, none)
  | _ =>
    if ¬ (s.pgAuthToken < newTok) then
      (s, .REJECT_NON_MONOTONIC_TOKEN, none)
    else
      let s' :=
        { s with
          pgAuthToken := newTok
          pgActiveGen := s.pgActiveGen + 1
          invalidationWatermark := fun tok' k' =>
            if tok' = newTok then (s.db k').ver else s.invalidationWatermark tok' k'
          history := fun tok' k' v' =>
            if tok' = newTok then
              if v' = (s.db k').ver then some (s.db k').val else none
            else s.history tok' k' v' }
      (s', .OK, none)

/-- Commit cache floor recovery from the surviving PostgreSQL cut and restore `cacheMeta` to `READY`.
    Only keys present in the surviving DB cut (`s.knownKeys`) receive `floorTok`/`floorVer` entries;
    unseen keys keep `floorTok := none, floorVer := 0` (so a subsequent first fill records `snap.ver`).
    Residual old-token installed entries are kept physically untouched (and remain unreadable under `curTok`). -/
def commitRecoverCacheFromPg (s : SystemState) :
    SystemState × Decision × Option Val :=
  let s' :=
    { s with
      cacheMeta := some (s.pgAuthToken, s.pgActiveGen, .READY)
      lastOpenedEpoch := some (s.pgAuthToken, s.pgActiveGen)
      trackedKeys := s.knownKeys
      invalidationWatermark := fun tok' k' =>
        if tok' = s.pgAuthToken then
          max (s.invalidationWatermark tok' k') (s.db k').ver
        else s.invalidationWatermark tok' k'
      cache := fun k' =>
        let entry := s.cache k'
        let curVer := (s.db k').ver
        let newInstalled :=
          match entry.installed with
          | some (itok, iv, ival) =>
            if itok = s.pgAuthToken ∧ iv < curVer then none
            else some (itok, iv, ival)
          | none => none
        if k' ∈ s.knownKeys then
          { floorTok := some s.pgAuthToken
            floorVer := curVer
            installed := newInstalled }
        else
          { floorTok := none
            floorVer := 0
            installed := newInstalled } }
  (s', .OK, none)

/-- Rebuild cache floors from the surviving PostgreSQL cut and restore `cacheMeta` to `READY`,
    enforcing fencing (`cacheMeta ≠ READY`) and strict monotonic epoch progression against
    PostgreSQL's durable `lastOpenedEpoch` (surviving `FLUSHALL` wipe). -/
def applyRecoverCacheFromPg (s : SystemState) :
    SystemState × Decision × Option Val :=
  match s.cacheMeta with
  | some (_, _, .READY) => (s, .REJECT_NOT_FENCED, none)
  | _ =>
    match s.lastOpenedEpoch with
    | some (prevTok, prevGen) =>
      if ¬ (prevTok < s.pgAuthToken) then (s, .REJECT_NON_MONOTONIC_TOKEN, none)
      else if prevGen = s.pgActiveGen then (s, .REJECT_REUSED_GENERATION, none)
      else commitRecoverCacheFromPg s
    | none => commitRecoverCacheFromPg s

-- ============================================================================
-- Relational Protocol Step & Multi-Step Reachability
-- ============================================================================

/-- Relational transition relation defining all valid protocol steps. -/
inductive ProtocolStep : SystemState → SystemState → Prop where
  | dbWrite (s : SystemState) (k : Key) (newVer : Version) (newVal : Val) :
      ProtocolStep s (applyDbWrite s k newVer newVal).1
  | readerSnapshot (s : SystemState) (k : Key) :
      ProtocolStep s (applyReaderSnapshot s k).1
  | invalidatorAdvanceFloor (s : SystemState) (tok : FenceToken) (k : Key) (v : Version)
      (h_valid : (tok, k, v) ∈ s.pendingInvalidations ∨
                 (tok ≤ s.pgAuthToken ∧ v ≤ s.invalidationWatermark tok k)) :
      ProtocolStep s (applyInvalidatorAdvanceFloor s tok k v).1
  | conditionalFill (s : SystemState) (snap : Snapshot)
      (h_snap : snap ∈ s.snapshots) :
      ProtocolStep s (applyConditionalFill s snap).1
  | safeCacheRead (s : SystemState) (k : Key) :
      ProtocolStep s (applySafeCacheRead s k).1
  | evictValueKeepFloor (s : SystemState) (k : Key) :
      ProtocolStep s (applyEvictValueKeepFloor s k).1
  | selectiveFloorLoss (s : SystemState) (k : Key) :
      ProtocolStep s (applySelectiveFloorLoss s k).1
  | cacheFullWipe (s : SystemState) :
      ProtocolStep s (applyCacheFullWipe s).1
  | fencePromotion (s : SystemState) :
      ProtocolStep s (applyFencePromotion s).1
  | openNewEpoch (s : SystemState) (newTok : FenceToken) :
      ProtocolStep s (applyOpenNewEpoch s newTok).1
  | recoverCacheFromPg (s : SystemState) :
      ProtocolStep s (applyRecoverCacheFromPg s).1

inductive ProtocolSteps : SystemState → SystemState → Prop where
  | refl (s : SystemState) : ProtocolSteps s s
  | step {s1 s2 s3 : SystemState} :
      ProtocolStep s1 s2 → ProtocolSteps s2 s3 → ProtocolSteps s1 s3

theorem ProtocolSteps.trans {s1 s2 s3 : SystemState}
    (h12 : ProtocolSteps s1 s2) (h23 : ProtocolSteps s2 s3) : ProtocolSteps s1 s3 := by
  induction h12 with
  | refl => exact h23
  | step hstep _ ih => exact .step hstep (ih h23)

theorem ProtocolSteps.single {s1 s2 : SystemState} (h : ProtocolStep s1 s2) :
    ProtocolSteps s1 s2 :=
  .step h (.refl s2)

end PgValkeyInvalidation
