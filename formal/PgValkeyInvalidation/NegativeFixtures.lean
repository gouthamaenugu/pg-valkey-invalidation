/-
  PgValkeyInvalidation.NegativeFixtures
  Constructive counterexamples proving the necessity of each protocol guard:
  1. `negative_floor_loss_breaks_safety`
  2. `negative_token_reuse_breaks_safety`
  3. `negative_unfenced_promotion_breaks_safety`
-/
import PgValkeyInvalidation.Proofs

namespace PgValkeyInvalidation

-- ============================================================================
-- 1. Omitting the Tracked-Key Floor-Loss Guard Breaks Safety
-- ============================================================================

/-- Buggy fill that omits `k ∈ trackedKeys ∧ floorTok ≠ some curTok` fail-closed guard,
    treating a lost floor as `0`. -/
def buggyFillNoFloorGuard (s : SystemState) (snap : Snapshot) :
    SystemState × Decision × Option Val :=
  match s.cacheMeta with
  | none => (s, .NO_META_REBUILDING, none)
  | some (_, _, .REBUILDING) => (s, .REJECT_REBUILDING, none)
  | some (curTok, curGen, .READY) =>
    if snap.tok ≠ curTok then (s, .REJECT_STALE_TOKEN, none)
    else if snap.gen ≠ curGen then (s, .REJECT_STALE_GEN, none)
    else
      let entry := s.cache snap.key
      let effFloor := if entry.floorTok = some curTok then entry.floorVer else 0
      if snap.ver < effFloor then (s, .REJECT_BELOW_FLOOR, none)
      else commitFill s curTok effFloor snap

private def nfSnap1 : Snapshot :=
  { tok := initToken, gen := 1, key := "k", ver := 1, val := "v1" }

private def nf1_s1 := (applyDbWrite SystemState.init "k" 1 "v1").1
private def nf1_s2 := (applyReaderSnapshot nf1_s1 "k").1
private def nf1_s3 := (applyDbWrite nf1_s2 "k" 2 "v2").1
private def nf1_s4 := (applyInvalidatorAdvanceFloor nf1_s3 initToken "k" 2).1
private def nf1_lost := (applySelectiveFloorLoss nf1_s4 "k").1
private def nf1_bad := (buggyFillNoFloorGuard nf1_lost nfSnap1).1

private theorem nf1_s1_db : (nf1_s1.db "k").ver = 1 := by simp [nf1_s1, SystemState.init, applyDbWrite]
private theorem nf1_s1_tok : nf1_s1.pgAuthToken = initToken := by simp [nf1_s1, SystemState.init, applyDbWrite]
private theorem nf1_s1_meta : nf1_s1.cacheMeta = some (initToken, 1, .READY) := by
  simp [nf1_s1, SystemState.init, applyDbWrite]
private theorem nf1_s1_tk : nf1_s1.trackedKeys = [] := by simp [nf1_s1, SystemState.init, applyDbWrite]
private theorem nf1_s1_c : nf1_s1.cache "k" = CacheEntry.empty := by
  simp [nf1_s1, SystemState.init, applyDbWrite]

private theorem nf1_s2_db : (nf1_s2.db "k").ver = 1 := by simp [nf1_s2, applyReaderSnapshot, nf1_s1_db]
private theorem nf1_s2_tok : nf1_s2.pgAuthToken = initToken := by
  simp [nf1_s2, applyReaderSnapshot, nf1_s1_tok]
private theorem nf1_s2_meta : nf1_s2.cacheMeta = some (initToken, 1, .READY) := by
  simp [nf1_s2, applyReaderSnapshot, nf1_s1_meta]
private theorem nf1_s2_tk : nf1_s2.trackedKeys = [] := by simp [nf1_s2, applyReaderSnapshot, nf1_s1_tk]
private theorem nf1_s2_c : nf1_s2.cache "k" = CacheEntry.empty := by
  simp [nf1_s2, applyReaderSnapshot, nf1_s1_c]

private theorem nf1_s3_db : (nf1_s3.db "k").ver = 2 := by simp [nf1_s3, applyDbWrite, nf1_s2_db]
private theorem nf1_s3_tok : nf1_s3.pgAuthToken = initToken := by
  simp [nf1_s3, applyDbWrite, nf1_s2_db, nf1_s2_tok]
private theorem nf1_s3_meta : nf1_s3.cacheMeta = some (initToken, 1, .READY) := by
  simp [nf1_s3, applyDbWrite, nf1_s2_db, nf1_s2_meta]
private theorem nf1_s3_tk : nf1_s3.trackedKeys = [] := by
  simp [nf1_s3, applyDbWrite, nf1_s2_db, nf1_s2_tk]
private theorem nf1_s3_c : nf1_s3.cache "k" = CacheEntry.empty := by
  simp [nf1_s3, applyDbWrite, nf1_s2_db, nf1_s2_c]
private theorem nf1_s3_wm : nf1_s3.invalidationWatermark initToken "k" = 0 := by
  simp [nf1_s3, nf1_s2, nf1_s1, SystemState.init, applyDbWrite, applyReaderSnapshot]
private theorem nf1_hp3 : (initToken, "k", 2) ∈ nf1_s3.pendingInvalidations := by
  simp [nf1_s3, applyDbWrite, nf1_s2_db, nf1_s2_tok]

private theorem nf1_s4_meta : nf1_s4.cacheMeta = some (initToken, 1, .READY) := by
  simp [nf1_s4, applyInvalidatorAdvanceFloor, nf1_s3_meta, nf1_s3_tk]
private theorem nf1_s4_tk : nf1_s4.trackedKeys = ["k"] := by
  simp [nf1_s4, applyInvalidatorAdvanceFloor, nf1_s3_meta, nf1_s3_tk, insertKey]
private theorem nf1_s4_db : (nf1_s4.db "k").ver = 2 := by
  simp [nf1_s4, applyInvalidatorAdvanceFloor, nf1_s3_meta, nf1_s3_tk, nf1_s3_db]
private theorem nf1_s4_wm : nf1_s4.invalidationWatermark initToken "k" = 2 := by
  simp [nf1_s4, applyInvalidatorAdvanceFloor, nf1_s3_meta, nf1_s3_tk, nf1_s3_wm]
private theorem nf1_s4_inst : (nf1_s4.cache "k").installed = none := by
  simp [nf1_s4, applyInvalidatorAdvanceFloor, nf1_s3_meta, nf1_s3_tk, nf1_s3_c, CacheEntry.empty]

private theorem nf1_lost_meta : nf1_lost.cacheMeta = some (initToken, 1, .READY) := by
  simp [nf1_lost, applySelectiveFloorLoss, nf1_s4_meta]
private theorem nf1_lost_tk : nf1_lost.trackedKeys = ["k"] := by
  simp [nf1_lost, applySelectiveFloorLoss, nf1_s4_tk]
private theorem nf1_lost_c : nf1_lost.cache "k" = { floorTok := none, floorVer := 0, installed := none } := by
  simp [nf1_lost, applySelectiveFloorLoss, nf1_s4_inst]
private theorem nf1_lost_db : (nf1_lost.db "k").ver = 2 := by
  simp [nf1_lost, applySelectiveFloorLoss, nf1_s4_db]
private theorem nf1_lost_wm : nf1_lost.invalidationWatermark initToken "k" = 2 := by
  simp [nf1_lost, applySelectiveFloorLoss, nf1_s4_wm]

theorem negative_floor_loss_breaks_safety :
    ∃ s_lost s_bad : SystemState, ∃ snap1 : Snapshot,
      ProtocolSteps SystemState.init s_lost ∧
      CacheConsistent s_lost ∧
      (applyConditionalFill s_lost snap1).2.1 = .REJECT_FLOOR_METADATA_LOST ∧
      buggyFillNoFloorGuard s_lost snap1 = (s_bad, .ACCEPT_FILL, some "v1") ∧
      readableAt s_bad "k" = some (1, "v1") ∧
      (s_bad.db "k").ver = 2 ∧
      s_bad.invalidationWatermark initToken "k" = 2 ∧
      ¬ CacheConsistent s_bad := by
  have hreach : ProtocolSteps SystemState.init nf1_lost :=
    .step (.dbWrite _ "k" 1 "v1")
      (.step (.readerSnapshot _ "k")
        (.step (.dbWrite _ "k" 2 "v2")
          (.step (.invalidatorAdvanceFloor _ initToken "k" 2 (Or.inl nf1_hp3))
            (.step (.selectiveFloorLoss _ "k") (.refl nf1_lost)))))
  have h_pos : (applyConditionalFill nf1_lost nfSnap1).2.1 = .REJECT_FLOOR_METADATA_LOST := by
    simp [applyConditionalFill, nf1_lost_meta, nf1_lost_tk, nf1_lost_c, nfSnap1]
  have h_bug : buggyFillNoFloorGuard nf1_lost nfSnap1 = (nf1_bad, .ACCEPT_FILL, some "v1") := by
    simp [nf1_bad, buggyFillNoFloorGuard, nf1_lost_meta, nf1_lost_c, nfSnap1, commitFill]
  have h_meta : nf1_bad.cacheMeta = some (initToken, 1, .READY) := by
    simp [nf1_bad, buggyFillNoFloorGuard, nf1_lost_meta, nf1_lost_c, nfSnap1, commitFill]
  have h_inst : (nf1_bad.cache "k").installed = some (initToken, 1, "v1") := by
    simp [nf1_bad, buggyFillNoFloorGuard, nf1_lost_meta, nf1_lost_c, nfSnap1, commitFill]
  have h_read : readableAt nf1_bad "k" = some (1, "v1") := by
    simp [readableAt, h_meta, h_inst]
  have h_db : (nf1_bad.db "k").ver = 2 := by
    simp [nf1_bad, buggyFillNoFloorGuard, nf1_lost_meta, nf1_lost_c, nfSnap1, commitFill, nf1_lost_db]
  have h_wm : nf1_bad.invalidationWatermark initToken "k" = 2 := by
    simp [nf1_bad, buggyFillNoFloorGuard, nf1_lost_meta, nf1_lost_c, nfSnap1, commitFill, nf1_lost_wm]
  have h_nc : ¬ CacheConsistent nf1_bad := by
    intro hc_bad
    have hge : 2 ≤ 1 := by
      simpa [h_wm] using hc_bad.installed_ready_ge_wm initToken 1 "k" 1 "v1" h_meta h_inst
    exact absurd hge (by decide)
  exact ⟨nf1_lost, nf1_bad, nfSnap1, hreach, reachable_consistent hreach, h_pos,
    h_bug, h_read, h_db, h_wm, h_nc⟩

-- ============================================================================
-- 2. Reissuing a Token + Generation After Wipe/Failover Breaks Safety
-- ============================================================================

/-- Buggy reopening / standby promotion that reissues a previously used `(token, gen)`
    and resets cache floors to `0` instead of enforcing monotonic `(timeline, seq)` + `gen`. -/
def buggyReopenReuseTokenGen (s : SystemState) (reusedTok : FenceToken) (reusedGen : GenId) :
    SystemState :=
  { s with
    pgAuthToken := reusedTok
    pgActiveGen := reusedGen
    cacheMeta := some (reusedTok, reusedGen, .READY)
    trackedKeys := []
    cache := fun _ => CacheEntry.empty }

private def nf2_wiped := (applyCacheFullWipe nf1_s4).1
private def nf2_reused := buggyReopenReuseTokenGen nf2_wiped initToken 1
private def nf2_bad := (applyConditionalFill nf2_reused nfSnap1).1

private theorem nf2_snap : nfSnap1 ∈ nf2_wiped.snapshots := by
  have h2 : nfSnap1 ∈ nf1_s2.snapshots := by
    simp [nf1_s2, nf1_s1, SystemState.init, applyReaderSnapshot, applyDbWrite, nfSnap1]
  have h3 : nfSnap1 ∈ nf1_s3.snapshots := by
    simp [nf1_s3, applyDbWrite, nf1_s2_db, h2]
  have h4 : nfSnap1 ∈ nf1_s4.snapshots := by
    simp [nf1_s4, applyInvalidatorAdvanceFloor, nf1_s3_meta, nf1_s3_tk, h3]
  simp [nf2_wiped, applyCacheFullWipe, h4]

private theorem nf2_w_tok : nf2_wiped.pgAuthToken = initToken := by
  have h4_tok : nf1_s4.pgAuthToken = initToken := by
    simp [nf1_s4, applyInvalidatorAdvanceFloor, nf1_s3_meta, nf1_s3_tk, nf1_s3_tok]
  simp [nf2_wiped, applyCacheFullWipe, h4_tok]

theorem negative_token_reuse_breaks_safety :
    ∃ s_wiped s_reused s_bad : SystemState, ∃ snap1 : Snapshot,
      ProtocolSteps SystemState.init s_wiped ∧
      snap1 ∈ s_wiped.snapshots ∧
      (applyOpenNewEpoch s_wiped initToken).2.1 = .REJECT_NON_MONOTONIC_TOKEN ∧
      s_reused = buggyReopenReuseTokenGen s_wiped initToken 1 ∧
      applyConditionalFill s_reused snap1 = (s_bad, .ACCEPT_FILL, some "v1") ∧
      readableAt s_bad "k" = some (1, "v1") ∧
      (s_bad.db "k").ver = 2 ∧
      s_bad.invalidationWatermark initToken "k" = 2 ∧
      ¬ CacheConsistent s_bad := by
  have hreach : ProtocolSteps SystemState.init nf2_wiped :=
    .step (.dbWrite _ "k" 1 "v1")
      (.step (.readerSnapshot _ "k")
        (.step (.dbWrite _ "k" 2 "v2")
          (.step (.invalidatorAdvanceFloor _ initToken "k" 2 (Or.inl nf1_hp3))
            (.step (.cacheFullWipe _) (.refl nf2_wiped)))))
  have hw_meta : nf2_wiped.cacheMeta = none := by simp [nf2_wiped, applyCacheFullWipe]
  have hw_db : (nf2_wiped.db "k").ver = 2 := by simp [nf2_wiped, applyCacheFullWipe, nf1_s4_db]
  have hw_wm : nf2_wiped.invalidationWatermark initToken "k" = 2 := by
    simp [nf2_wiped, applyCacheFullWipe, nf1_s4_wm]
  have h_pos : (applyOpenNewEpoch nf2_wiped initToken).2.1 = .REJECT_NON_MONOTONIC_TOKEN := by
    simp [applyOpenNewEpoch, hw_meta, nf2_w_tok, FenceToken.lt_irrefl]
  have h_fill : applyConditionalFill nf2_reused nfSnap1 = (nf2_bad, .ACCEPT_FILL, some "v1") := by
    simp [nf2_bad, nf2_reused, buggyReopenReuseTokenGen, applyConditionalFill, CacheEntry.empty,
      nfSnap1, commitFill]
  have h_meta : nf2_bad.cacheMeta = some (initToken, 1, .READY) := by
    simp [nf2_bad, nf2_reused, buggyReopenReuseTokenGen, applyConditionalFill, CacheEntry.empty,
      nfSnap1, commitFill]
  have h_inst : (nf2_bad.cache "k").installed = some (initToken, 1, "v1") := by
    simp [nf2_bad, nf2_reused, buggyReopenReuseTokenGen, applyConditionalFill, CacheEntry.empty,
      nfSnap1, commitFill]
  have h_read : readableAt nf2_bad "k" = some (1, "v1") := by
    simp [readableAt, h_meta, h_inst]
  have h_db : (nf2_bad.db "k").ver = 2 := by
    simp [nf2_bad, nf2_reused, buggyReopenReuseTokenGen, applyConditionalFill, CacheEntry.empty,
      nfSnap1, commitFill, hw_db]
  have h_wm : nf2_bad.invalidationWatermark initToken "k" = 2 := by
    simp [nf2_bad, nf2_reused, buggyReopenReuseTokenGen, applyConditionalFill, CacheEntry.empty,
      nfSnap1, commitFill, hw_wm]
  have h_nc : ¬ CacheConsistent nf2_bad := by
    intro hc_bad
    have hge : 2 ≤ 1 := by
      simpa [h_wm] using hc_bad.installed_ready_ge_wm initToken 1 "k" 1 "v1" h_meta h_inst
    exact absurd hge (by decide)
  exact ⟨nf2_wiped, nf2_reused, nf2_bad, nfSnap1, hreach, nf2_snap, h_pos, rfl,
    h_fill, h_read, h_db, h_wm, h_nc⟩

-- ============================================================================
-- 3. Unfenced Promotion (Bumping PG Authority Before Fencing Cache) Breaks Safety
-- ============================================================================

/-- Buggy promotion that advances PostgreSQL authority to `newTok` while Redis
    `cacheMeta` remains `READY` under the obsolete `(oldTok, oldGen)`. -/
def buggyUnfencedPromotion (s : SystemState) (newTok : FenceToken) : SystemState :=
  { s with
    pgAuthToken := newTok
    pgActiveGen := s.pgActiveGen + 1
    invalidationWatermark := fun tok' k' =>
      if tok' = newTok then (s.db k').ver else s.invalidationWatermark tok' k'
    history := fun tok' k' v' =>
      if tok' = newTok then
        if v' = (s.db k').ver then some (s.db k').val else none
      else s.history tok' k' v' }

private def nf3_unfenced := buggyUnfencedPromotion nf1_s3 ⟨2, 1⟩
private def nf3_bad := (applyConditionalFill nf3_unfenced nfSnap1).1

theorem negative_unfenced_promotion_breaks_safety :
    ∃ s_pre s_unfenced s_bad : SystemState, ∃ snap1 : Snapshot,
      ProtocolSteps SystemState.init s_pre ∧
      (applyOpenNewEpoch s_pre ⟨2, 1⟩).2.1 = .REJECT_NOT_FENCED ∧
      s_unfenced = buggyUnfencedPromotion s_pre ⟨2, 1⟩ ∧
      applyConditionalFill s_unfenced snap1 = (s_bad, .ACCEPT_FILL, some "v1") ∧
      s_bad.pgAuthToken = ⟨2, 1⟩ ∧
      readableAt s_bad "k" = some (1, "v1") ∧
      (s_bad.db "k").ver = 2 ∧
      ¬ CacheConsistent s_bad := by
  have hreach : ProtocolSteps SystemState.init nf1_s3 :=
    .step (.dbWrite _ "k" 1 "v1")
      (.step (.readerSnapshot _ "k")
        (.step (.dbWrite _ "k" 2 "v2") (.refl nf1_s3)))
  have h_pos : (applyOpenNewEpoch nf1_s3 ⟨2, 1⟩).2.1 = .REJECT_NOT_FENCED := by
    simp [applyOpenNewEpoch, nf1_s3_meta]
  have hu_meta : nf3_unfenced.cacheMeta = some (initToken, 1, .READY) := by
    simp [nf3_unfenced, buggyUnfencedPromotion, nf1_s3_meta]
  have hu_tk : nf3_unfenced.trackedKeys = [] := by
    simp [nf3_unfenced, buggyUnfencedPromotion, nf1_s3_tk]
  have hu_c : nf3_unfenced.cache "k" = CacheEntry.empty := by
    simp [nf3_unfenced, buggyUnfencedPromotion, nf1_s3_c]
  have hu_tok : nf3_unfenced.pgAuthToken = ⟨2, 1⟩ := by
    simp [nf3_unfenced, buggyUnfencedPromotion]
  have hu_db : (nf3_unfenced.db "k").ver = 2 := by
    simp [nf3_unfenced, buggyUnfencedPromotion, nf1_s3_db]
  have h_fill : applyConditionalFill nf3_unfenced nfSnap1 = (nf3_bad, .ACCEPT_FILL, some "v1") := by
    simp [nf3_bad, applyConditionalFill, hu_meta, hu_tk, hu_c, CacheEntry.empty, nfSnap1, commitFill]
  have h_tok : nf3_bad.pgAuthToken = ⟨2, 1⟩ := by
    simp [nf3_bad, applyConditionalFill, hu_meta, hu_tk, hu_c, CacheEntry.empty, nfSnap1, commitFill, hu_tok]
  have h_meta : nf3_bad.cacheMeta = some (initToken, 1, .READY) := by
    simp [nf3_bad, applyConditionalFill, hu_meta, hu_tk, hu_c, CacheEntry.empty, nfSnap1, commitFill]
  have h_inst : (nf3_bad.cache "k").installed = some (initToken, 1, "v1") := by
    simp [nf3_bad, applyConditionalFill, hu_meta, hu_tk, hu_c, CacheEntry.empty, nfSnap1, commitFill]
  have h_read : readableAt nf3_bad "k" = some (1, "v1") := by
    simp [readableAt, h_meta, h_inst]
  have h_db : (nf3_bad.db "k").ver = 2 := by
    simp [nf3_bad, applyConditionalFill, hu_meta, hu_tk, hu_c, CacheEntry.empty, nfSnap1, commitFill, hu_db]
  have h_nc : ¬ CacheConsistent nf3_bad := by
    intro hc_bad
    have htok_eq := (hc_bad.meta_ready_eq initToken 1 h_meta).1
    rw [h_tok] at htok_eq
    have hne : initToken ≠ ⟨2, 1⟩ := by decide
    exact hne htok_eq
  exact ⟨nf1_s3, nf3_unfenced, nf3_bad, nfSnap1, hreach, h_pos, rfl, h_fill,
    h_tok, h_read, h_db, h_nc⟩

-- ============================================================================
-- 4. Unbumped WIPE -> REOPEN Without Durable lastOpenedEpoch Guard Breaks Safety
-- ============================================================================

/-- Buggy recovery that skips PostgreSQL's durable `lastOpenedEpoch` check whenever
    `cacheMeta = none` (after Redis `FLUSHALL` wipe), reopening the pre-wipe `(tok, gen)`
    without advancing `(timeline, seq)` or `gen` and allowing pre-wipe fills to install. -/
def buggyReopenNoLastEpochCheck (s : SystemState) : SystemState :=
  match s.cacheMeta with
  | none =>
    { s with
      cacheMeta := some (s.pgAuthToken, s.pgActiveGen, .READY)
      trackedKeys := []
      cache := fun _ => CacheEntry.empty }
  | some _ => (applyRecoverCacheFromPg s).1

private def nf4_reopened := buggyReopenNoLastEpochCheck nf2_wiped
private def nf4_bad := (applyConditionalFill nf4_reopened nfSnap1).1

private theorem nf2_w_gen : nf2_wiped.pgActiveGen = 1 := by
  have h1 : nf1_s1.pgActiveGen = 1 := by simp [nf1_s1, SystemState.init, applyDbWrite]
  have h2 : nf1_s2.pgActiveGen = 1 := by simp [nf1_s2, applyReaderSnapshot, h1]
  have h3 : nf1_s3.pgActiveGen = 1 := by simp [nf1_s3, applyDbWrite, nf1_s2_db, h2]
  have h4 : nf1_s4.pgActiveGen = 1 := by simp [nf1_s4, applyInvalidatorAdvanceFloor, nf1_s3_meta, nf1_s3_tk, h3]
  simp [nf2_wiped, applyCacheFullWipe, h4]

private theorem nf2_w_opened : nf2_wiped.lastOpenedEpoch = some (initToken, 1) := by
  have h1 : nf1_s1.lastOpenedEpoch = some (initToken, 1) := by
    simp [nf1_s1, SystemState.init, applyDbWrite]
  have h2 : nf1_s2.lastOpenedEpoch = some (initToken, 1) := by
    simp [nf1_s2, applyReaderSnapshot, h1]
  have h3 : nf1_s3.lastOpenedEpoch = some (initToken, 1) := by
    simp [nf1_s3, applyDbWrite, nf1_s2_db, h2]
  have h4 : nf1_s4.lastOpenedEpoch = some (initToken, 1) := by
    simp [nf1_s4, applyInvalidatorAdvanceFloor, nf1_s3_meta, nf1_s3_tk, h3]
  simp [nf2_wiped, applyCacheFullWipe, h4]

theorem negative_unbumped_wipe_reopen_breaks_safety :
    ∃ s_wiped s_reopened s_bad : SystemState, ∃ snap1 : Snapshot,
      ProtocolSteps SystemState.init s_wiped ∧
      s_wiped.cacheMeta = none ∧
      s_wiped.lastOpenedEpoch = some (initToken, 1) ∧
      snap1 ∈ s_wiped.snapshots ∧
      (applyRecoverCacheFromPg s_wiped).2.1 = .REJECT_NON_MONOTONIC_TOKEN ∧
      (applyConditionalFill (applyRecoverCacheFromPg s_wiped).1 snap1).2.1 = .NO_META_REBUILDING ∧
      s_reopened = buggyReopenNoLastEpochCheck s_wiped ∧
      applyConditionalFill s_reopened snap1 = (s_bad, .ACCEPT_FILL, some "v1") ∧
      readableAt s_bad "k" = some (1, "v1") ∧
      (s_bad.db "k").ver = 2 ∧
      s_bad.invalidationWatermark initToken "k" = 2 ∧
      ¬ CacheConsistent s_bad := by
  have hreach : ProtocolSteps SystemState.init nf2_wiped :=
    .step (.dbWrite _ "k" 1 "v1")
      (.step (.readerSnapshot _ "k")
        (.step (.dbWrite _ "k" 2 "v2")
          (.step (.invalidatorAdvanceFloor _ initToken "k" 2 (Or.inl nf1_hp3))
            (.step (.cacheFullWipe _) (.refl nf2_wiped)))))
  have hw_meta : nf2_wiped.cacheMeta = none := by simp [nf2_wiped, applyCacheFullWipe]
  have hw_db : (nf2_wiped.db "k").ver = 2 := by simp [nf2_wiped, applyCacheFullWipe, nf1_s4_db]
  have hw_wm : nf2_wiped.invalidationWatermark initToken "k" = 2 := by
    simp [nf2_wiped, applyCacheFullWipe, nf1_s4_wm]
  have h_pos_reopen : (applyRecoverCacheFromPg nf2_wiped).2.1 = .REJECT_NON_MONOTONIC_TOKEN := by
    simp [applyRecoverCacheFromPg, hw_meta, nf2_w_opened, nf2_w_tok, FenceToken.lt_irrefl]
  have h_pos_rec_meta : (applyRecoverCacheFromPg nf2_wiped).1.cacheMeta = none := by
    simp [applyRecoverCacheFromPg, hw_meta, nf2_w_opened, nf2_w_tok, FenceToken.lt_irrefl]
  have h_pos_fill :
      (applyConditionalFill (applyRecoverCacheFromPg nf2_wiped).1 nfSnap1).2.1 = .NO_META_REBUILDING := by
    simp [applyConditionalFill, h_pos_rec_meta]
  have h_re_meta : nf4_reopened.cacheMeta = some (initToken, 1, .READY) := by
    simp [nf4_reopened, buggyReopenNoLastEpochCheck, hw_meta, nf2_w_tok, nf2_w_gen]
  have h_re_tk : nf4_reopened.trackedKeys = [] := by
    simp [nf4_reopened, buggyReopenNoLastEpochCheck, hw_meta]
  have h_re_c : nf4_reopened.cache "k" = CacheEntry.empty := by
    simp [nf4_reopened, buggyReopenNoLastEpochCheck, hw_meta]
  have h_fill : applyConditionalFill nf4_reopened nfSnap1 = (nf4_bad, .ACCEPT_FILL, some "v1") := by
    simp [nf4_bad, applyConditionalFill, h_re_meta, h_re_tk, h_re_c, CacheEntry.empty, nfSnap1, commitFill]
  have h_meta : nf4_bad.cacheMeta = some (initToken, 1, .READY) := by
    simp [nf4_bad, applyConditionalFill, h_re_meta, h_re_tk, h_re_c, CacheEntry.empty, nfSnap1, commitFill]
  have h_inst : (nf4_bad.cache "k").installed = some (initToken, 1, "v1") := by
    simp [nf4_bad, applyConditionalFill, h_re_meta, h_re_tk, h_re_c, CacheEntry.empty, nfSnap1, commitFill]
  have h_read : readableAt nf4_bad "k" = some (1, "v1") := by
    simp [readableAt, h_meta, h_inst]
  have h_re_db : (nf4_reopened.db "k").ver = 2 := by
    simp [nf4_reopened, buggyReopenNoLastEpochCheck, hw_meta, hw_db]
  have h_re_wm : nf4_reopened.invalidationWatermark initToken "k" = 2 := by
    simp [nf4_reopened, buggyReopenNoLastEpochCheck, hw_meta, hw_wm]
  have h_db : (nf4_bad.db "k").ver = 2 := by
    simp [nf4_bad, applyConditionalFill, h_re_meta, h_re_tk, h_re_c, CacheEntry.empty, nfSnap1,
      commitFill, h_re_db]
  have h_wm : nf4_bad.invalidationWatermark initToken "k" = 2 := by
    simp [nf4_bad, applyConditionalFill, h_re_meta, h_re_tk, h_re_c, CacheEntry.empty, nfSnap1,
      commitFill, h_re_wm]
  have h_nc : ¬ CacheConsistent nf4_bad := by
    intro hc_bad
    have hge : 2 ≤ 1 := by
      simpa [h_wm] using hc_bad.installed_ready_ge_wm initToken 1 "k" 1 "v1" h_meta h_inst
    exact absurd hge (by decide)
  exact ⟨nf2_wiped, nf4_reopened, nf4_bad, nfSnap1, hreach, hw_meta, nf2_w_opened, nf2_snap,
    h_pos_reopen, h_pos_fill, rfl, h_fill, h_read, h_db, h_wm, h_nc⟩

end PgValkeyInvalidation
