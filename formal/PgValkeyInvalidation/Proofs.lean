/-
  PgValkeyInvalidation.Proofs
  Formal safety, liveness, quiescence, eviction, and recovery proofs for the
  fenced version-floor cache invalidation protocol, plus the naive race proof.
-/
import PgValkeyInvalidation.Protocol

namespace PgValkeyInvalidation

-- ============================================================================
-- 1. Naive Unfenced Cache-Aside Failure (4-Step Stale Late-Fill Witness)
-- ============================================================================

private def naiveInit : NaiveState :=
  { db := fun k => if k = "k" then { ver := 1, val := "v1" } else { ver := 0, val := "" }
    cache := fun _ => none
    pendingInvalidations := []
    snapshots := [] }

theorem naive_allows_stale_late_fill :
    ∃ s0 s4 : NaiveState,
      NaiveStepsN 4 s0 s4 ∧
      s4.pendingInvalidations = [] ∧
      ∃ k v val, s4.cache k = some (v, val) ∧ v < (s4.db k).ver ∧ val ≠ (s4.db k).val := by
  let s1 : NaiveState :=
    { naiveInit with snapshots := ("k", 1, "v1") :: naiveInit.snapshots }
  let s2 : NaiveState :=
    { s1 with
      db := fun k' => if k' = "k" then { ver := 2, val := "v2" } else s1.db k'
      pendingInvalidations := ("k", 2) :: s1.pendingInvalidations }
  let s3 : NaiveState :=
    { s2 with
      cache := fun k' => if k' = "k" then none else s2.cache k'
      pendingInvalidations := s2.pendingInvalidations.filter (· ≠ ("k", 2)) }
  let s4 : NaiveState :=
    { s3 with
      cache := fun k' => if k' = "k" then some (1, "v1") else s3.cache k' }
  have h1 : NaiveStep naiveInit s1 := NaiveStep.readerSnapshot naiveInit "k"
  have h2 : NaiveStep s1 s2 := NaiveStep.dbWrite s1 "k" 2 "v2" (by decide)
  have h3 : NaiveStep s2 s3 := NaiveStep.invalidate s2 "k" 2 (by simp [s2])
  have h4 : NaiveStep s3 s4 := NaiveStep.naiveFill s3 "k" 1 "v1" (by simp [s3, s2, s1])
  refine ⟨naiveInit, s4, ?_, ?_, "k", 1, "v1", ?_, ?_, ?_⟩
  · exact .step h1 (.step h2 (.step h3 (.step h4 (.zero s4))))
  · simp [s4, s3, s2, s1, naiveInit]
  · simp [s4]
  · simp [s4, s3, s2]
  · simp [s4, s3, s2]

-- ============================================================================
-- 2. Initial State Consistency & Per-Transition Inductive Preservation
-- ============================================================================

theorem init_consistent : CacheConsistent SystemState.init := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro curTok curGen h
    simp [SystemState.init] at h
    exact ⟨h.1.symm, h.2.symm⟩
  · intro curTok curGen h
    simp [SystemState.init] at h
  · intro tok gen h
    simp [SystemState.init] at h
    exact ⟨h.1 ▸ FenceToken.le_refl _, h.2 ▸ Nat.le_refl _⟩
  · intro curTok curGen st h
    simp [SystemState.init] at h
    rcases h with ⟨rfl, rfl, _⟩
    rfl
  · intro snap h
    simp [SystemState.init] at h
  · intro tok k v val h
    simp [SystemState.init] at h
    rw [h.1.1]
    exact FenceToken.le_refl _
  · intro k v val h
    simp [SystemState.init] at h
    rw [h.1]
    exact Nat.zero_le _
  · intro k
    simp [SystemState.init]
  · intro tok k v h
    simp [SystemState.init] at h
  · intro k
    simp [SystemState.init]
  · intro k
    left
    simp [SystemState.init]
  · intro k h
    simp [SystemState.init] at h
  · intro curTok curGen k _ h
    simp [SystemState.init] at h
  · intro curTok curGen k ftok _ h
    simp [SystemState.init, CacheEntry.empty] at h
  · intro k _
    simp [SystemState.init, CacheEntry.empty]
  · intro k itok iv ival h
    simp [SystemState.init, CacheEntry.empty] at h
  · intro curTok curGen k iv ival _ h
    simp [SystemState.init, CacheEntry.empty] at h

theorem boot_consistent : CacheConsistent SystemState.boot := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ h; simp [SystemState.boot] at h
  · intro _ _ h; simp [SystemState.boot] at h
  · intro _ _ h; simp [SystemState.boot] at h
  · intro _ _ _ h; simp [SystemState.boot] at h
  · exact init_consistent.snap_sound
  · exact init_consistent.history_tok_le
  · exact init_consistent.history_active_le
  · exact init_consistent.history_active_current
  · exact init_consistent.pending_sound
  · exact init_consistent.watermark_le_db
  · exact init_consistent.watermark_covered
  · exact init_consistent.known_keys_cover_db
  · intro _ _ _ h; simp [SystemState.boot] at h
  · intro _ _ _ _ h; simp [SystemState.boot] at h
  · exact init_consistent.floor_none_ver
  · exact init_consistent.installed_tok_le
  · intro _ _ _ _ _ h; simp [SystemState.boot] at h

theorem dbWrite_preserves {s : SystemState} (hc : CacheConsistent s)
    (k : Key) (newVer : Version) (newVal : Val) :
    CacheConsistent (applyDbWrite s k newVer newVal).1 := by
  by_cases h_le : newVer ≤ (s.db k).ver
  · simp [applyDbWrite, h_le, hc]
  · have h_gt : (s.db k).ver < newVer := Nat.lt_of_not_le h_le
    simp only [applyDbWrite, h_le, ↓reduceIte]
    refine ⟨hc.meta_ready_eq, hc.meta_rebuilding_le, hc.opened_le, hc.meta_some_opened,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hc.tracked_keys_cover_wm, ?_, hc.floor_none_ver, ?_, hc.installed_ready_ge_wm⟩
    · intro snap hmem
      rcases hc.snap_sound snap hmem with ⟨htok, hgen, hhist, hdb⟩
      refine ⟨htok, hgen, ?_, ?_⟩
      · by_cases heq : snap.tok = s.pgAuthToken ∧ snap.key = k ∧ snap.ver = newVer
        · have hle : snap.ver ≤ (s.db snap.key).ver := hdb heq.1
          rw [heq.2.1, heq.2.2] at hle
          exact absurd hle (Nat.not_le_of_lt h_gt)
        · simp [heq, hhist]
      · intro ht
        by_cases hk : snap.key = k
        · subst hk; simp; exact Nat.le_trans (hdb ht) (Nat.le_of_lt h_gt)
        · simp [hk, hdb ht]
    · intro tok k' v val hhist
      by_cases heq : tok = s.pgAuthToken ∧ k' = k ∧ v = newVer
      · rw [heq.1]; exact FenceToken.le_refl _
      · simp [heq] at hhist; exact hc.history_tok_le tok k' v val hhist
    · intro k' v val hhist
      by_cases hkv : k' = k ∧ v = newVer
      · rcases hkv with ⟨rfl, rfl⟩; simp
      · have hne : ¬ (s.pgAuthToken = s.pgAuthToken ∧ k' = k ∧ v = newVer) := fun h => hkv h.2
        simp [hkv] at hhist
        by_cases hk : k' = k
        · subst hk; simp; exact Nat.le_trans (hc.history_active_le k' v val hhist) (Nat.le_of_lt h_gt)
        · simp [hk]; exact hc.history_active_le k' v val hhist
    · intro k'
      by_cases hk : k' = k
      · subst hk; simp
      · simp [hk, hc.history_active_current k']
    · intro tok k' v hmem
      simp only [List.mem_cons] at hmem
      rcases hmem with heq | hmem
      · rcases heq with ⟨rfl, rfl, rfl⟩
        exact ⟨FenceToken.le_refl _, fun _ => by simp⟩
      · rcases hc.pending_sound tok k' v hmem with ⟨htok, hdb⟩
        refine ⟨htok, fun ht => ?_⟩
        by_cases hk : k' = k
        · subst hk; simp; exact Nat.le_trans (hdb ht) (Nat.le_of_lt h_gt)
        · simp [hk, hdb ht]
    · intro k'
      by_cases hk : k' = k
      · subst hk; simp; exact Nat.le_trans (hc.watermark_le_db k') (Nat.le_of_lt h_gt)
      · simp [hk, hc.watermark_le_db k']
    · intro k'
      simp only [List.mem_cons]
      by_cases hk : k' = k
      · subst hk; right; left; simp
      · simp only [hk, ↓reduceIte]
        rcases hc.watermark_covered k' with h_eq | h_mem
        · left; exact h_eq
        · right; right; exact h_mem
    · intro k' hk'
      simp only [mem_insertKey]
      by_cases hk : k' = k
      · left; exact hk
      · simp [hk] at hk'; right; exact hc.known_keys_cover_db k' hk'
    · intro curTok curGen k' ftok hmeta hft
      rcases hc.floor_tok_ready curTok curGen k' ftok hmeta hft with ⟨h1, h2, h3⟩
      refine ⟨h1, h2, ?_⟩
      by_cases hk : k' = k
      · subst hk; simp; exact Nat.le_trans h3 (Nat.le_of_lt h_gt)
      · simp [hk, h3]
    · intro k' itok iv ival hinst
      rcases hc.installed_tok_le k' itok iv ival hinst with ⟨htok, hhist⟩
      refine ⟨htok, ?_⟩
      by_cases heq : itok = s.pgAuthToken ∧ k' = k ∧ iv = newVer
      · rcases heq with ⟨ht, hk, hv⟩
        subst ht hk
        have hle := hc.history_active_le k' iv ival hhist
        exact absurd hv (Nat.ne_of_lt (Nat.lt_of_le_of_lt hle h_gt))
      · simp [heq, hhist]

theorem readerSnapshot_preserves {s : SystemState} (hc : CacheConsistent s) (k : Key) :
    CacheConsistent (applyReaderSnapshot s k).1 := by
  unfold applyReaderSnapshot
  refine ⟨hc.meta_ready_eq, hc.meta_rebuilding_le, hc.opened_le, hc.meta_some_opened,
    ?_, hc.history_tok_le, hc.history_active_le,
    hc.history_active_current, hc.pending_sound, hc.watermark_le_db, hc.watermark_covered,
    hc.known_keys_cover_db, hc.tracked_keys_cover_wm, hc.floor_tok_ready, hc.floor_none_ver,
    hc.installed_tok_le, hc.installed_ready_ge_wm⟩
  intro snap hmem
  simp only [List.mem_cons] at hmem
  rcases hmem with rfl | hmem
  · exact ⟨FenceToken.le_refl _, Nat.le_refl _, hc.history_active_current k, fun _ => Nat.le_refl _⟩
  · exact hc.snap_sound snap hmem

theorem invalidatorAdvanceFloor_preserves {s : SystemState} (hc : CacheConsistent s)
    (tok : FenceToken) (k : Key) (v : Version)
    (h_valid : (tok, k, v) ∈ s.pendingInvalidations ∨
               (tok ≤ s.pgAuthToken ∧ v ≤ s.invalidationWatermark tok k)) :
    CacheConsistent (applyInvalidatorAdvanceFloor s tok k v).1 := by
  unfold applyInvalidatorAdvanceFloor
  rcases hmeta : s.cacheMeta with _ | ⟨curTok, curGen, st⟩
  · exact hc
  · cases st
    · simp only
      by_cases htok : tok = curTok
      · simp only [htok, ne_eq, not_true_eq_false, ↓reduceIte]
        subst htok
        by_cases hlost : k ∈ s.trackedKeys ∧ (s.cache k).floorTok ≠ some tok
        · simp [hlost, hc]
        · simp only [hlost, ↓reduceIte]
          rcases hc.meta_ready_eq tok curGen hmeta with ⟨h_tok_eq, _⟩
          have hv_le_db : v ≤ (s.db k).ver := by
            rcases h_valid with hmem | ⟨_, hwm⟩
            · exact (hc.pending_sound tok k v hmem).2 h_tok_eq
            · rw [h_tok_eq] at hwm
              exact Nat.le_trans hwm (hc.watermark_le_db k)
          have h_oldFloor_bounds :
              s.invalidationWatermark tok k ≤
                (if (s.cache k).floorTok = some tok then (s.cache k).floorVer else 0) ∧
              (if (s.cache k).floorTok = some tok then (s.cache k).floorVer else 0) ≤
                (s.db k).ver := by
            by_cases hft : (s.cache k).floorTok = some tok
            · rcases hc.floor_tok_ready tok curGen k tok hmeta hft with ⟨_, hwm, hdb⟩
              simp [hft, hwm, hdb]
            · simp only [hft, ↓reduceIte]
              have hk_not : k ∉ s.trackedKeys := fun hk_in => hlost ⟨hk_in, hft⟩
              have hwm0 : s.invalidationWatermark tok k = 0 := by
                cases Nat.eq_zero_or_pos (s.invalidationWatermark tok k) with
                | inl hz => exact hz
                | inr hpos => exact absurd (hc.tracked_keys_cover_wm tok curGen k hmeta hpos) hk_not
              exact ⟨hwm0 ▸ Nat.le_refl 0, Nat.zero_le _⟩
          refine ⟨fun ct cg hm => hc.meta_ready_eq ct cg (hmeta.trans hm),
            (fun _ _ hm => by cases hm),
            fun t' g' h => hc.opened_le t' g' h,
            fun ct cg st' hm => hc.meta_some_opened ct cg st' (hmeta.trans hm),
            fun snap hm => hc.snap_sound snap hm,
            fun t k' v val h => hc.history_tok_le t k' v val h,
            fun k' v val h => hc.history_active_le k' v val h,
            fun k' => hc.history_active_current k',
            ?_, ?_, ?_, fun k' hk' => hc.known_keys_cover_db k' hk', ?_, ?_, ?_, ?_, ?_⟩
          · intro t' k' v' hmem
            simp only [List.mem_filter] at hmem
            exact hc.pending_sound t' k' v' hmem.1
          · intro k'
            by_cases hk : k' = k
            · rcases hk with rfl
              simp only [h_tok_eq]
              exact Nat.max_le.mpr ⟨hc.watermark_le_db k', hv_le_db⟩
            · simp [hk, hc.watermark_le_db k']
          · intro k'
            by_cases hk : k' = k
            · rcases hk with rfl
              rcases hc.watermark_covered k' with hwm | hmem
              · left
                simp [h_tok_eq]
                rw [hwm]
                exact Nat.max_eq_left hv_le_db
              · by_cases hv_eq : v = (s.db k').ver
                · left
                  simp only [h_tok_eq, hv_eq]
                  exact Nat.max_eq_right (hc.watermark_le_db k')
                · right
                  simp only [List.mem_filter, decide_eq_true_eq]
                  refine ⟨hmem, ?_⟩
                  intro h_pair
                  exact hv_eq (congrArg (fun p : FenceToken × Key × Version => p.2.2) h_pair).symm
            · rcases hc.watermark_covered k' with hwm | hmem
              · left; simp [hk, hwm]
              · right
                simp only [List.mem_filter, decide_eq_true_eq]
                refine ⟨hmem, ?_⟩
                intro h_pair
                exact hk (congrArg (fun p : FenceToken × Key × Version => p.2.1) h_pair)
          · intro cTok cGen k' hm hpos
            have hinj := Option.some.inj hm
            have h_ct : cTok = tok := (congrArg Prod.fst hinj).symm
            have h_cg : cGen = curGen := (congrArg (fun x => x.2.1) hinj).symm
            rcases h_ct.symm with rfl
            rcases h_cg.symm with rfl
            simp only [mem_insertKey]
            by_cases hk : k' = k
            · left; exact hk
            · simp [hk] at hpos; right; exact hc.tracked_keys_cover_wm tok curGen k' hmeta hpos
          · intro cTok cGen k' ftok hm hft
            have hinj := Option.some.inj hm
            have h_ct : cTok = tok := (congrArg Prod.fst hinj).symm
            have h_cg : cGen = curGen := (congrArg (fun x => x.2.1) hinj).symm
            rcases h_ct.symm with rfl
            rcases h_cg.symm with rfl
            by_cases hk : k' = k
            · rcases hk with rfl
              simp only [↓reduceIte] at hft ⊢
              refine ⟨(Option.some.inj hft).symm, ?_, ?_⟩
              · exact Nat.max_le.mpr ⟨Nat.le_trans h_oldFloor_bounds.1 (Nat.le_max_left _ _), Nat.le_max_right _ _⟩
              · exact Nat.max_le.mpr ⟨h_oldFloor_bounds.2, hv_le_db⟩
            · simp only [hk, ↓reduceIte] at hft ⊢
              rcases hc.floor_tok_ready tok curGen k' ftok hmeta hft with ⟨h1, h2, h3⟩
              exact ⟨h1, by simp [h2], h3⟩
          · intro k' hnone
            by_cases hk : k' = k
            · rcases hk with rfl; simp at hnone
            · simp only [hk, ↓reduceIte] at hnone ⊢
              exact hc.floor_none_ver k' hnone
          · intro k' itok iv ival hinst
            by_cases hk : k' = k
            · rcases hk with rfl
              simp only [↓reduceIte] at hinst
              cases h_old : (s.cache k').installed with
              | none => simp [h_old] at hinst
              | some p =>
                rcases p with ⟨otok, ov, oval⟩
                simp only [h_old] at hinst
                by_cases hevict : otok = tok ∧ ov < max (if (s.cache k').floorTok = some tok then (s.cache k').floorVer else 0) v
                · simp [hevict] at hinst
                · simp only [hevict, ↓reduceIte] at hinst
                  have hinj := Option.some.inj hinst
                  have h1 : otok = itok := congrArg Prod.fst hinj
                  have h2 : ov = iv := congrArg (fun x => x.2.1) hinj
                  have h3 : oval = ival := congrArg (fun x => x.2.2) hinj
                  rcases h1 with rfl; rcases h2 with rfl; rcases h3 with rfl
                  exact hc.installed_tok_le k' otok ov oval h_old
            · simp only [hk, ↓reduceIte] at hinst
              exact hc.installed_tok_le k' itok iv ival hinst
          · intro cTok cGen k' iv ival hm hinst
            have hinj := Option.some.inj hm
            have h_ct : cTok = tok := (congrArg Prod.fst hinj).symm
            have h_cg : cGen = curGen := (congrArg (fun x => x.2.1) hinj).symm
            rcases h_ct.symm with rfl
            rcases h_cg.symm with rfl
            by_cases hk : k' = k
            · rcases hk with rfl
              simp only [↓reduceIte] at hinst ⊢
              cases h_old : (s.cache k').installed with
              | none => simp [h_old] at hinst
              | some p =>
                rcases p with ⟨otok, ov, oval⟩
                simp only [h_old] at hinst
                by_cases hevict : otok = tok ∧ ov < max (if (s.cache k').floorTok = some tok then (s.cache k').floorVer else 0) v
                · simp [hevict] at hinst
                · simp only [hevict, ↓reduceIte] at hinst
                  have hinj := Option.some.inj hinst
                  have h1 : otok = tok := congrArg Prod.fst hinj
                  have h2 : ov = iv := congrArg (fun x => x.2.1) hinj
                  rcases h1.symm with rfl; rcases h2.symm with rfl
                  have hnotlt : ¬ (iv < max (if (s.cache k').floorTok = some tok then (s.cache k').floorVer else 0) v) :=
                    fun hlt => hevict ⟨rfl, hlt⟩
                  have hge_floor : max (if (s.cache k').floorTok = some tok then (s.cache k').floorVer else 0) v ≤ iv :=
                    Nat.ge_of_not_lt hnotlt
                  have hwm_le : max (s.invalidationWatermark tok k') v ≤
                      max (if (s.cache k').floorTok = some tok then (s.cache k').floorVer else 0) v :=
                    Nat.max_le.mpr ⟨Nat.le_trans h_oldFloor_bounds.1 (Nat.le_max_left _ _), Nat.le_max_right _ _⟩
                  exact Nat.le_trans hwm_le hge_floor
            · simp only [hk, ↓reduceIte] at hinst ⊢
              simp only [and_false]
              exact hc.installed_ready_ge_wm tok curGen k' iv ival hmeta hinst
      · simp [htok, hc]
    · exact hc

theorem conditionalFill_preserves {s : SystemState} (hc : CacheConsistent s)
    (snap : Snapshot) (h_snap : snap ∈ s.snapshots) :
    CacheConsistent (applyConditionalFill s snap).1 := by
  unfold applyConditionalFill
  rcases hmeta : s.cacheMeta with _ | ⟨curTok, curGen, st⟩
  · exact hc
  · cases st
    · simp only
      by_cases htok : snap.tok = curTok
      · simp only [htok, ne_eq, not_true_eq_false, ↓reduceIte]
        by_cases hgen : snap.gen = curGen
        · simp only [hgen, not_true_eq_false, ↓reduceIte]
          by_cases hlost : snap.key ∈ s.trackedKeys ∧ (s.cache snap.key).floorTok ≠ some curTok
          · simp [hlost, hc]
          · simp only [hlost, ↓reduceIte]
            by_cases hbelow : snap.ver < (if (s.cache snap.key).floorTok = some curTok then (s.cache snap.key).floorVer else 0)
            · simp [hbelow, hc]
            · simp only [hbelow, ↓reduceIte]
              have h_ss := hc.snap_sound snap h_snap
              have htok_eq : curTok = s.pgAuthToken := (hc.meta_ready_eq curTok curGen hmeta).1
              have h_wm_le_eff :
                  s.invalidationWatermark curTok snap.key ≤
                  (if (s.cache snap.key).floorTok = some curTok then (s.cache snap.key).floorVer else 0) := by
                by_cases hft : (s.cache snap.key).floorTok = some curTok
                · simp [hft, (hc.floor_tok_ready curTok curGen snap.key curTok hmeta hft).2.1]
                · simp only [hft, ↓reduceIte]
                  have hnot : snap.key ∉ s.trackedKeys := fun hin => hlost ⟨hin, hft⟩
                  cases Nat.eq_zero_or_pos (s.invalidationWatermark curTok snap.key) with
                  | inl hz => exact hz ▸ Nat.le_refl 0
                  | inr hpos => exact absurd (hc.tracked_keys_cover_wm curTok curGen snap.key hmeta hpos) hnot
              have h_ge_wm : s.invalidationWatermark curTok snap.key ≤ snap.ver :=
                Nat.le_trans h_wm_le_eff (Nat.ge_of_not_lt hbelow)
              have h_newFloor_bounds :
                  s.invalidationWatermark curTok snap.key ≤
                    (if (s.cache snap.key).floorTok = some curTok then (s.cache snap.key).floorVer else snap.ver) ∧
                  (if (s.cache snap.key).floorTok = some curTok then (s.cache snap.key).floorVer else snap.ver) ≤
                    (s.db snap.key).ver := by
                by_cases hft : (s.cache snap.key).floorTok = some curTok
                · rcases hc.floor_tok_ready curTok curGen snap.key curTok hmeta hft with ⟨_, h1, h2⟩
                  simp [hft, h1, h2]
                · simp only [hft, ↓reduceIte]
                  exact ⟨h_ge_wm, h_ss.2.2.2 (htok.trans htok_eq)⟩
              have h_commit :
                  CacheConsistent (commitFill s curTok
                    (if (s.cache snap.key).floorTok = some curTok then (s.cache snap.key).floorVer else snap.ver)
                    snap).1 := by
                unfold commitFill
                refine ⟨hc.meta_ready_eq, hc.meta_rebuilding_le, hc.opened_le, hc.meta_some_opened,
                  hc.snap_sound, hc.history_tok_le, hc.history_active_le, hc.history_active_current,
                  hc.pending_sound, hc.watermark_le_db, hc.watermark_covered, hc.known_keys_cover_db,
                  ?_, ?_, ?_, ?_, ?_⟩
                · intro cTok cGen k' hm hpos
                  simp only [mem_insertKey]
                  right; exact hc.tracked_keys_cover_wm cTok cGen k' hm hpos
                · intro cTok cGen k' ftok hm hft
                  dsimp [commitFill] at hm hft
                  have hm' : s.cacheMeta = some (cTok, cGen, .READY) := hm
                  rw [hmeta] at hm
                  have hinj := Option.some.inj hm
                  have h_ct : cTok = curTok := (congrArg Prod.fst hinj).symm
                  have h_cg : cGen = curGen := (congrArg (fun x => x.2.1) hinj).symm
                  rcases h_ct.symm with rfl
                  rcases h_cg.symm with rfl
                  by_cases hk : k' = snap.key
                  · rcases hk with rfl; simp only [↓reduceIte] at hft ⊢
                    exact ⟨(Option.some.inj hft).symm, h_newFloor_bounds.1, h_newFloor_bounds.2⟩
                  · simp only [hk, ↓reduceIte] at hft ⊢
                    exact hc.floor_tok_ready curTok curGen k' ftok hmeta hft
                · intro k' hnone
                  dsimp [commitFill] at hnone ⊢
                  by_cases hk : k' = snap.key
                  · rcases hk with rfl; simp at hnone
                  · simp only [hk, ↓reduceIte] at hnone ⊢
                    exact hc.floor_none_ver k' hnone
                · intro k' itok iv ival hinst
                  dsimp [commitFill] at hinst
                  by_cases hk : k' = snap.key
                  · rcases hk with rfl
                    simp only [↓reduceIte] at hinst
                    have hinj := Option.some.inj hinst
                    have h1 : curTok = itok := congrArg Prod.fst hinj
                    have h2 : snap.ver = iv := congrArg (fun x => x.2.1) hinj
                    have h3 : snap.val = ival := congrArg (fun x => x.2.2) hinj
                    rcases h1.symm with rfl; rcases h2.symm with rfl; rcases h3.symm with rfl
                    exact ⟨htok ▸ h_ss.1, htok ▸ h_ss.2.2.1⟩
                  · simp only [hk, ↓reduceIte] at hinst
                    exact hc.installed_tok_le k' itok iv ival hinst
                · intro cTok cGen k' iv ival hm hinst
                  dsimp [commitFill] at hm hinst
                  rw [hmeta] at hm
                  have hinj := Option.some.inj hm
                  have h_ct : cTok = curTok := (congrArg Prod.fst hinj).symm
                  have h_cg : cGen = curGen := (congrArg (fun x => x.2.1) hinj).symm
                  rcases h_ct.symm with rfl
                  rcases h_cg.symm with rfl
                  by_cases hk : k' = snap.key
                  · rcases hk with rfl
                    simp only [↓reduceIte] at hinst
                    have h2 : snap.ver = iv := congrArg (fun x => x.2.1) (Option.some.inj hinst)
                    rcases h2.symm with rfl; exact h_ge_wm
                  · simp only [hk, ↓reduceIte] at hinst
                    exact hc.installed_ready_ge_wm curTok curGen k' iv ival hmeta hinst
              cases hinst : (s.cache snap.key).installed with
              | none => exact h_commit
              | some p =>
                rcases p with ⟨itok, iv, ival⟩
                simp only
                by_cases hitok : itok = curTok
                · simp only [hitok, ↓reduceIte]
                  by_cases hlt : snap.ver < iv
                  · simp [hlt, hc]
                  · simp only [hlt, ↓reduceIte]
                    by_cases heq : snap.ver = iv
                    · simp [heq, hc]
                    · simp [heq, h_commit]
                · simp [hitok, h_commit]
        · simp [hgen, hc]
      · simp [htok, hc]
    · exact hc

theorem safeCacheRead_preserves {s : SystemState} (hc : CacheConsistent s) (k : Key) :
    CacheConsistent (applySafeCacheRead s k).1 := by
  unfold applySafeCacheRead
  rcases s.cacheMeta with _ | ⟨curTok, _, st⟩
  · exact hc
  · cases st
    · simp only
      by_cases hlost : k ∈ s.trackedKeys ∧ (s.cache k).floorTok ≠ some curTok
      · simp [hlost, hc]
      · simp only [hlost, ↓reduceIte]
        cases (s.cache k).installed with
        | none => exact hc
        | some p =>
          by_cases hitok : p.1 = curTok
          · simp [hitok, hc]
          · simp [hitok, hc]
    · exact hc

theorem evictValueKeepFloor_preserves {s : SystemState} (hc : CacheConsistent s) (k : Key) :
    CacheConsistent (applyEvictValueKeepFloor s k).1 := by
  unfold applyEvictValueKeepFloor
  dsimp
  refine ⟨hc.meta_ready_eq, hc.meta_rebuilding_le, hc.opened_le, hc.meta_some_opened,
    hc.snap_sound, hc.history_tok_le,
    hc.history_active_le, hc.history_active_current, hc.pending_sound, hc.watermark_le_db,
    hc.watermark_covered, hc.known_keys_cover_db, hc.tracked_keys_cover_wm, ?_, ?_, ?_, ?_⟩
  · intro curTok curGen k' ftok hm hft
    dsimp at hft hm ⊢
    by_cases hk : k' = k
    · rcases hk with rfl; simp only [↓reduceIte] at hft ⊢; exact hc.floor_tok_ready curTok curGen k' ftok hm hft
    · simp only [hk, ↓reduceIte] at hft ⊢; exact hc.floor_tok_ready curTok curGen k' ftok hm hft
  · intro k' hnone
    dsimp at hnone ⊢
    by_cases hk : k' = k
    · rcases hk with rfl; simp only [↓reduceIte] at hnone ⊢; exact hc.floor_none_ver k' hnone
    · simp only [hk, ↓reduceIte] at hnone ⊢; exact hc.floor_none_ver k' hnone
  · intro k' itok iv ival hinst
    dsimp at hinst ⊢
    by_cases hk : k' = k
    · rcases hk with rfl; simp at hinst
    · simp only [hk, ↓reduceIte] at hinst; exact hc.installed_tok_le k' itok iv ival hinst
  · intro curTok curGen k' iv ival hm hinst
    dsimp at hinst hm ⊢
    by_cases hk : k' = k
    · rcases hk with rfl; simp at hinst
    · simp only [hk, ↓reduceIte] at hinst; exact hc.installed_ready_ge_wm curTok curGen k' iv ival hm hinst

theorem selectiveFloorLoss_preserves {s : SystemState} (hc : CacheConsistent s) (k : Key) :
    CacheConsistent (applySelectiveFloorLoss s k).1 := by
  unfold applySelectiveFloorLoss
  dsimp
  refine ⟨hc.meta_ready_eq, hc.meta_rebuilding_le, hc.opened_le, hc.meta_some_opened,
    hc.snap_sound, hc.history_tok_le,
    hc.history_active_le, hc.history_active_current, hc.pending_sound, hc.watermark_le_db,
    hc.watermark_covered, hc.known_keys_cover_db, hc.tracked_keys_cover_wm, ?_, ?_, ?_, ?_⟩
  · intro curTok curGen k' ftok hm hft
    dsimp at hft hm ⊢
    by_cases hk : k' = k
    · rcases hk with rfl; simp at hft
    · simp only [hk, ↓reduceIte] at hft ⊢; exact hc.floor_tok_ready curTok curGen k' ftok hm hft
  · intro k' hnone
    dsimp at hnone ⊢
    by_cases hk : k' = k
    · rcases hk with rfl; simp
    · simp only [hk, ↓reduceIte] at hnone ⊢; exact hc.floor_none_ver k' hnone
  · intro k' itok iv ival hinst
    dsimp at hinst ⊢
    by_cases hk : k' = k
    · rcases hk with rfl; simp only [↓reduceIte] at hinst; exact hc.installed_tok_le k' itok iv ival hinst
    · simp only [hk, ↓reduceIte] at hinst; exact hc.installed_tok_le k' itok iv ival hinst
  · intro curTok curGen k' iv ival hm hinst
    dsimp at hinst hm ⊢
    by_cases hk : k' = k
    · rcases hk with rfl; simp only [↓reduceIte] at hinst; exact hc.installed_ready_ge_wm curTok curGen k' iv ival hm hinst
    · simp only [hk, ↓reduceIte] at hinst; exact hc.installed_ready_ge_wm curTok curGen k' iv ival hm hinst

theorem cacheFullWipe_preserves {s : SystemState} (hc : CacheConsistent s) :
    CacheConsistent (applyCacheFullWipe s).1 := by
  unfold applyCacheFullWipe
  refine ⟨?_, ?_, hc.opened_le, ?_, hc.snap_sound, hc.history_tok_le, hc.history_active_le,
    hc.history_active_current, hc.pending_sound, hc.watermark_le_db, hc.watermark_covered,
    hc.known_keys_cover_db, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ h; simp at h
  · intro _ _ h; simp at h
  · intro _ _ _ h; simp at h
  · intro _ _ _ h; simp at h
  · intro _ _ _ _ h; simp at h
  · intro _ _; simp [CacheEntry.empty]
  · intro _ _ _ _ h; simp [CacheEntry.empty] at h
  · intro _ _ _ _ _ h; simp at h

theorem fencePromotion_preserves {s : SystemState} (hc : CacheConsistent s) :
    CacheConsistent (applyFencePromotion s).1 := by
  unfold applyFencePromotion
  refine ⟨?_, ?_, hc.opened_le, ?_, hc.snap_sound, hc.history_tok_le, hc.history_active_le,
    hc.history_active_current, hc.pending_sound, hc.watermark_le_db, hc.watermark_covered,
    hc.known_keys_cover_db, ?_, ?_, hc.floor_none_ver, hc.installed_tok_le, ?_⟩
  · intro _ _ hm
    rcases h : s.cacheMeta with _ | ⟨t, g, st⟩ <;> simp [h] at hm
  · intro curTok curGen hm
    rcases h : s.cacheMeta with _ | ⟨t, g, st⟩
    · simp [h] at hm
    · simp only [h] at hm
      have hinj := Option.some.inj hm
      have ht : t = curTok := congrArg Prod.fst hinj
      have hg : g = curGen := congrArg (fun x => x.2.1) hinj
      subst ht hg
      cases st
      · exact ⟨by rw [(hc.meta_ready_eq t g h).1]; exact FenceToken.le_refl _,
               by rw [(hc.meta_ready_eq t g h).2]; exact Nat.le_refl _⟩
      · exact hc.meta_rebuilding_le t g h
  · intro curTok curGen st hm
    rcases h : s.cacheMeta with _ | ⟨t, g, st0⟩
    · simp [h] at hm
    · simp only [h] at hm
      have hinj := Option.some.inj hm
      have ht : t = curTok := congrArg Prod.fst hinj
      have hg : g = curGen := congrArg (fun x => x.2.1) hinj
      subst ht hg
      exact hc.meta_some_opened t g st0 h
  · intro _ _ _ hm; rcases h : s.cacheMeta with _ | ⟨_, _, _⟩ <;> simp [h] at hm
  · intro _ _ _ _ hm; rcases h : s.cacheMeta with _ | ⟨_, _, _⟩ <;> simp [h] at hm
  · intro _ _ _ _ _ hm; rcases h : s.cacheMeta with _ | ⟨_, _, _⟩ <;> simp [h] at hm

private theorem openNewEpoch_core_preserves {s : SystemState} (hc : CacheConsistent s)
    (newTok : FenceToken) (hnotready : CacheNotReady s.cacheMeta) (hlt : s.pgAuthToken < newTok) :
    let s' : SystemState :=
      { s with
        pgAuthToken := newTok
        pgActiveGen := s.pgActiveGen + 1
        invalidationWatermark := fun tok' k' =>
          if tok' = newTok then (s.db k').ver else s.invalidationWatermark tok' k'
        history := fun tok' k' v' =>
          if tok' = newTok then
            if v' = (s.db k').ver then some (s.db k').val else none
          else s.history tok' k' v' }
    CacheConsistent s' := by
  have hle : s.pgAuthToken ≤ newTok := Or.inr hlt
  refine ⟨?_, ?_, ?_, hc.meta_some_opened, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hc.known_keys_cover_db, ?_, ?_, hc.floor_none_ver, ?_, ?_⟩
  · intro curTok curGen hm
    rcases h : s.cacheMeta with _ | ⟨_, _, st⟩
    · simp [h] at hm
    · cases st
      · simp [CacheNotReady, h] at hnotready
      · simp [h] at hm
  · intro curTok curGen hm
    rcases h : s.cacheMeta with _ | ⟨t, g, st⟩
    · simp [h] at hm
    · cases st
      · simp [CacheNotReady, h] at hnotready
      · simp only [h] at hm
        have hinj := Option.some.inj hm
        have ht : t = curTok := congrArg Prod.fst hinj
        have hg : g = curGen := congrArg (fun x => x.2.1) hinj
        subst ht hg
        rcases hc.meta_rebuilding_le t g h with ⟨htok, hgen⟩
        exact ⟨FenceToken.le_trans htok hle, Nat.le_trans hgen (Nat.le_succ _)⟩
  · intro tok gen hopen
    rcases hc.opened_le tok gen hopen with ⟨htok, hgen⟩
    exact ⟨FenceToken.le_trans htok hle, Nat.le_trans hgen (Nat.le_succ _)⟩
  · intro snap hmem
    rcases hc.snap_sound snap hmem with ⟨htok, hgen, hhist, _⟩
    have htok_lt : snap.tok < newTok := FenceToken.lt_of_le_of_lt htok hlt
    have hne : snap.tok ≠ newTok := FenceToken.ne_of_lt htok_lt
    exact ⟨Or.inr htok_lt, Nat.le_trans hgen (Nat.le_succ _), by simp [hne, hhist],
      fun heq => absurd heq hne⟩
  · intro tok k v val hhist
    by_cases ht : tok = newTok
    · subst ht; exact FenceToken.le_refl _
    · simp [ht] at hhist
      exact FenceToken.le_trans (hc.history_tok_le tok k v val hhist) hle
  · intro k v val hhist
    by_cases hv : v = (s.db k).ver
    · subst hv; exact Nat.le_refl _
    · simp [hv] at hhist
  · intro k; simp
  · intro tok k v hmem
    rcases hc.pending_sound tok k v hmem with ⟨htok, _⟩
    have htok_lt : tok < newTok := FenceToken.lt_of_le_of_lt htok hlt
    exact ⟨Or.inr htok_lt, fun heq => absurd heq (FenceToken.ne_of_lt htok_lt)⟩
  · intro k; simp
  · intro k; left; simp
  · intro _ _ _ hm
    rcases h : s.cacheMeta with _ | ⟨_, _, st⟩
    · simp [h] at hm
    · cases st
      · simp [CacheNotReady, h] at hnotready
      · simp [h] at hm
  · intro _ _ _ _ hm
    rcases h : s.cacheMeta with _ | ⟨_, _, st⟩
    · simp [h] at hm
    · cases st
      · simp [CacheNotReady, h] at hnotready
      · simp [h] at hm
  · intro k itok iv ival hinst
    rcases hc.installed_tok_le k itok iv ival hinst with ⟨htok, hhist⟩
    have htok_lt : itok < newTok := FenceToken.lt_of_le_of_lt htok hlt
    exact ⟨Or.inr htok_lt, by simp [FenceToken.ne_of_lt htok_lt, hhist]⟩
  · intro _ _ _ _ _ hm
    rcases h : s.cacheMeta with _ | ⟨_, _, st⟩
    · simp [h] at hm
    · cases st
      · simp [CacheNotReady, h] at hnotready
      · simp [h] at hm

theorem openNewEpoch_preserves {s : SystemState} (hc : CacheConsistent s)
    (newTok : FenceToken) :
    CacheConsistent (applyOpenNewEpoch s newTok).1 := by
  unfold applyOpenNewEpoch
  rcases hmeta : s.cacheMeta with _ | ⟨curTok, curGen, st⟩
  · by_cases hlt : s.pgAuthToken < newTok
    · simp only [hlt, not_true_eq_false, ↓reduceIte]
      have hres := openNewEpoch_core_preserves hc newTok (by rw [hmeta]; trivial) hlt
      dsimp only at hres
      rwa [hmeta] at hres
    · simp [hlt, hc]
  · cases st
    · exact hc
    · by_cases hlt : s.pgAuthToken < newTok
      · simp only [hlt, not_true_eq_false, ↓reduceIte]
        have hres := openNewEpoch_core_preserves hc newTok (by rw [hmeta]; trivial) hlt
        dsimp only at hres
        rwa [hmeta] at hres
      · simp [hlt, hc]

private theorem commitRecoverCacheFromPg_preserves {s : SystemState} (hc : CacheConsistent s) :
    CacheConsistent (commitRecoverCacheFromPg s).1 := by
  unfold commitRecoverCacheFromPg
  refine ⟨?_, ?_, ?_, ?_, hc.snap_sound, hc.history_tok_le, hc.history_active_le,
    hc.history_active_current, hc.pending_sound, ?_, ?_, hc.known_keys_cover_db, ?_, ?_, ?_, ?_, ?_⟩
  · intro curTok curGen hm
    have hinj := Option.some.inj hm
    exact ⟨(congrArg Prod.fst hinj).symm, (congrArg (fun x => x.2.1) hinj).symm⟩
  · intro _ _ hm; simp at hm
  · intro tok gen hm
    have hinj := Option.some.inj hm
    have ht : s.pgAuthToken = tok := congrArg Prod.fst hinj
    have hg : s.pgActiveGen = gen := congrArg Prod.snd hinj
    rw [← ht, ← hg]
    exact ⟨FenceToken.le_refl _, Nat.le_refl _⟩
  · intro curTok curGen st hm
    have hinj := Option.some.inj hm
    have ht : s.pgAuthToken = curTok := congrArg Prod.fst hinj
    have hg : s.pgActiveGen = curGen := congrArg (fun x => x.2.1) hinj
    dsimp
    rw [ht, hg]
  · intro k
    simp only [↓reduceIte]
    exact Nat.max_le.mpr ⟨hc.watermark_le_db k, Nat.le_refl _⟩
  · intro k
    left
    simp only [↓reduceIte]
    exact Nat.max_eq_right (hc.watermark_le_db k)
  · intro curTok curGen k hm hpos
    have h_ct : curTok = s.pgAuthToken := (congrArg Prod.fst (Option.some.inj hm)).symm
    subst h_ct
    simp only [↓reduceIte] at hpos
    rw [Nat.max_eq_right (hc.watermark_le_db k)] at hpos
    exact hc.known_keys_cover_db k hpos
  · intro curTok curGen k ftok hm hft
    have h_ct : curTok = s.pgAuthToken := (congrArg Prod.fst (Option.some.inj hm)).symm
    subst h_ct
    dsimp at hft ⊢
    by_cases hk : k ∈ s.knownKeys
    · simp only [hk, ↓reduceIte] at hft ⊢
      rw [Nat.max_eq_right (hc.watermark_le_db k)]
      exact ⟨(Option.some.inj hft).symm, Nat.le_refl _, Nat.le_refl _⟩
    · simp [hk] at hft
  · intro k hnone
    dsimp at hnone ⊢
    by_cases hk : k ∈ s.knownKeys
    · simp [hk] at hnone
    · simp [hk]
  · intro k itok iv ival hinst
    dsimp at hinst
    have hinst' :
        (match (s.cache k).installed with
         | some (itok, iv, ival) =>
           if itok = s.pgAuthToken ∧ iv < (s.db k).ver then none else some (itok, iv, ival)
         | none => none) = some (itok, iv, ival) := by
      by_cases hk : k ∈ s.knownKeys
      · simp only [hk, ↓reduceIte] at hinst; exact hinst
      · simp only [hk, ↓reduceIte] at hinst; exact hinst
    cases h_old : (s.cache k).installed with
    | none => simp [h_old] at hinst'
    | some p =>
      rcases p with ⟨otok, ov, oval⟩
      simp only [h_old] at hinst'
      by_cases hevict : otok = s.pgAuthToken ∧ ov < (s.db k).ver
      · simp [hevict] at hinst'
      · simp only [hevict, ↓reduceIte] at hinst'
        have hinj := Option.some.inj hinst'
        have h1 : otok = itok := congrArg Prod.fst hinj
        have h2 : ov = iv := congrArg (fun x => x.2.1) hinj
        have h3 : oval = ival := congrArg (fun x => x.2.2) hinj
        rcases h1 with rfl; rcases h2 with rfl; rcases h3 with rfl
        exact hc.installed_tok_le k otok ov oval h_old
  · intro curTok curGen k iv ival hm hinst
    have h_ct : curTok = s.pgAuthToken := (congrArg Prod.fst (Option.some.inj hm)).symm
    subst h_ct
    simp only [↓reduceIte] at hinst ⊢
    rw [Nat.max_eq_right (hc.watermark_le_db k)]
    have hinst' :
        (match (s.cache k).installed with
         | some (itok, iv, ival) =>
           if itok = s.pgAuthToken ∧ iv < (s.db k).ver then none else some (itok, iv, ival)
         | none => none) = some (s.pgAuthToken, iv, ival) := by
      by_cases hk : k ∈ s.knownKeys
      · simp only [hk, ↓reduceIte] at hinst; exact hinst
      · simp only [hk, ↓reduceIte] at hinst; exact hinst
    cases h_old : (s.cache k).installed with
    | none => simp [h_old] at hinst'
    | some p =>
      rcases p with ⟨otok, ov, oval⟩
      simp only [h_old] at hinst'
      by_cases hevict : otok = s.pgAuthToken ∧ ov < (s.db k).ver
      · simp [hevict] at hinst'
      · simp only [hevict, ↓reduceIte] at hinst'
        have hinj := Option.some.inj hinst'
        have h1 : otok = s.pgAuthToken := congrArg Prod.fst hinj
        have h2 : ov = iv := congrArg (fun x => x.2.1) hinj
        subst h1 h2
        exact Nat.ge_of_not_lt (fun hlt => hevict ⟨rfl, hlt⟩)

theorem recoverCacheFromPg_preserves {s : SystemState} (hc : CacheConsistent s) :
    CacheConsistent (applyRecoverCacheFromPg s).1 := by
  have hbranch :
      CacheConsistent
        (match s.lastOpenedEpoch with
         | some (prevTok, prevGen) =>
           if ¬ (prevTok < s.pgAuthToken) then (s, Decision.REJECT_NON_MONOTONIC_TOKEN, (none : Option Val))
           else if prevGen = s.pgActiveGen then (s, Decision.REJECT_REUSED_GENERATION, (none : Option Val))
           else commitRecoverCacheFromPg s
         | none => commitRecoverCacheFromPg s).1 := by
    cases hopen : s.lastOpenedEpoch with
    | none => exact commitRecoverCacheFromPg_preserves hc
    | some p =>
      rcases p with ⟨prevTok, prevGen⟩
      simp only
      by_cases htok : prevTok < s.pgAuthToken
      · simp only [htok, not_true_eq_false, ↓reduceIte]
        by_cases hgen : prevGen = s.pgActiveGen
        · simp [hgen, hc]
        · simp only [hgen, ↓reduceIte]
          exact commitRecoverCacheFromPg_preserves hc
      · simp [htok, hc]
  unfold applyRecoverCacheFromPg
  rcases hmeta : s.cacheMeta with _ | ⟨_, _, st⟩
  · exact hbranch
  · cases st
    · exact hc
    · exact hbranch

theorem protocol_step_preserves_safety {s s' : SystemState}
    (hc : CacheConsistent s) (hstep : ProtocolStep s s') :
    CacheConsistent s' := by
  cases hstep with
  | dbWrite k newVer newVal => exact dbWrite_preserves hc k newVer newVal
  | readerSnapshot k => exact readerSnapshot_preserves hc k
  | invalidatorAdvanceFloor tok k v h_valid =>
    exact invalidatorAdvanceFloor_preserves hc tok k v h_valid
  | conditionalFill snap h_snap => exact conditionalFill_preserves hc snap h_snap
  | safeCacheRead k => exact safeCacheRead_preserves hc k
  | evictValueKeepFloor k => exact evictValueKeepFloor_preserves hc k
  | selectiveFloorLoss k => exact selectiveFloorLoss_preserves hc k
  | cacheFullWipe => exact cacheFullWipe_preserves hc
  | fencePromotion => exact fencePromotion_preserves hc
  | openNewEpoch newTok => exact openNewEpoch_preserves hc newTok
  | recoverCacheFromPg => exact recoverCacheFromPg_preserves hc

theorem protocol_preserves_safety {s s' : SystemState}
    (hc : CacheConsistent s) (hsteps : ProtocolSteps s s') :
    CacheConsistent s' := by
  induction hsteps with
  | refl => exact hc
  | step hstep _ ih => exact ih (protocol_step_preserves_safety hc hstep)

theorem reachable_consistent {s : SystemState}
    (hreach : ProtocolSteps SystemState.init s) :
    CacheConsistent s :=
  protocol_preserves_safety init_consistent hreach

-- ============================================================================
-- 3. Stale Late Fill Impossibility (General + Wipe & Promotion Witnesses)
-- ============================================================================

theorem readable_respects_watermark_and_auth {s : SystemState}
    (hc : CacheConsistent s) {k : Key} {v : Version} {val : Val}
    (hread : readableAt s k = some (v, val)) :
    (∃ curTok curGen, s.cacheMeta = some (curTok, curGen, .READY) ∧
      curTok = s.pgAuthToken ∧ curGen = s.pgActiveGen) ∧
    s.invalidationWatermark s.pgAuthToken k ≤ v ∧
    v ≤ (s.db k).ver ∧
    s.history s.pgAuthToken k v = some val := by
  unfold readableAt at hread
  rcases hmeta : s.cacheMeta with _ | ⟨curTok, curGen, st⟩
  · simp [hmeta] at hread
  · cases st
    · simp only [hmeta] at hread
      cases hinst : (s.cache k).installed with
      | none => simp [hinst] at hread
      | some p =>
        rcases p with ⟨itok, iv, ival⟩
        simp only [hinst] at hread
        by_cases heq : itok = curTok
        · simp only [heq, ↓reduceIte] at hread
          rcases heq with rfl
          have hinj := Option.some.inj hread
          have hv : iv = v := congrArg Prod.fst hinj
          have hval : ival = val := congrArg Prod.snd hinj
          rcases hv with rfl; rcases hval with rfl
          rcases hc.meta_ready_eq itok curGen hmeta with ⟨ht_eq, hg_eq⟩
          have hwm := hc.installed_ready_ge_wm itok curGen k iv ival hmeta hinst
          have hhist := (hc.installed_tok_le k itok iv ival hinst).2
          rw [ht_eq] at hwm hhist
          exact ⟨⟨itok, curGen, rfl, ht_eq, hg_eq⟩, hwm,
            hc.history_active_le k iv ival hhist, hhist⟩
        · simp [heq] at hread
    · simp [hmeta] at hread

/-- Any stale snapshot (older authority token, older generation, or version strictly
    below `invalidationWatermark`) is strictly rejected by `applyConditionalFill`,
    leaving state unchanged and preserving watermark safety on all readable entries. -/
theorem stale_late_fill_impossible {s : SystemState} (hc : CacheConsistent s)
    (snap : Snapshot)
    (h_stale : snap.tok < s.pgAuthToken ∨
               snap.gen < s.pgActiveGen ∨
               (snap.tok = s.pgAuthToken ∧ snap.ver < s.invalidationWatermark s.pgAuthToken snap.key)) :
    let res := applyConditionalFill s snap
    res.2.1 ≠ .ACCEPT_FILL ∧
    res.2.2 = none ∧
    res.1 = s ∧
    (∀ k v val, readableAt res.1 k = some (v, val) →
      res.1.invalidationWatermark res.1.pgAuthToken k ≤ v ∧
      res.1.history res.1.pgAuthToken k v = some val) := by
  have h_reject : (applyConditionalFill s snap).2.1 ≠ .ACCEPT_FILL ∧
      (applyConditionalFill s snap).2.2 = none ∧
      (applyConditionalFill s snap).1 = s := by
    unfold applyConditionalFill
    rcases hmeta : s.cacheMeta with _ | ⟨curTok, curGen, st⟩
    · simp
    · cases st
      · simp only
        rcases hc.meta_ready_eq curTok curGen hmeta with ⟨htok_eq, hgen_eq⟩
        by_cases h_st : snap.tok = curTok
        · simp only [h_st, ne_eq, not_true_eq_false, ↓reduceIte]
          by_cases h_sg : snap.gen = curGen
          · simp only [h_sg, not_true_eq_false, ↓reduceIte]
            rcases h_stale with hlt_tok | hlt_gen | ⟨_, hlt_wm⟩
            · exact absurd (h_st.symm ▸ htok_eq ▸ hlt_tok) (FenceToken.lt_irrefl _)
            · have hlt_gen' : curGen < s.pgActiveGen := h_sg ▸ hlt_gen
              exact absurd hgen_eq (Nat.ne_of_lt hlt_gen')
            · by_cases hlost : snap.key ∈ s.trackedKeys ∧ (s.cache snap.key).floorTok ≠ some curTok
              · simp [hlost]
              · simp only [hlost, ↓reduceIte]
                have h_wm_le_eff :
                    s.invalidationWatermark curTok snap.key ≤
                    (if (s.cache snap.key).floorTok = some curTok then (s.cache snap.key).floorVer else 0) := by
                  by_cases hft : (s.cache snap.key).floorTok = some curTok
                  · simp [hft, (hc.floor_tok_ready curTok curGen snap.key curTok hmeta hft).2.1]
                  · simp only [hft, ↓reduceIte]
                    have hnot : snap.key ∉ s.trackedKeys := fun hin => hlost ⟨hin, hft⟩
                    cases Nat.eq_zero_or_pos (s.invalidationWatermark curTok snap.key) with
                    | inl hz => exact hz ▸ Nat.le_refl 0
                    | inr hpos =>
                      exact absurd (hc.tracked_keys_cover_wm curTok curGen snap.key hmeta hpos) hnot
                have h_below :
                    snap.ver < (if (s.cache snap.key).floorTok = some curTok then (s.cache snap.key).floorVer else 0) :=
                  Nat.lt_of_lt_of_le (htok_eq ▸ hlt_wm) h_wm_le_eff
                simp [h_below]
          · simp [h_sg]
        · simp [h_st]
      · simp
  refine ⟨h_reject.1, h_reject.2.1, h_reject.2.2, ?_⟩
  rw [h_reject.2.2]
  intro k v val hread
  rcases readable_respects_watermark_and_auth hc hread with ⟨_, hwm, _, hhist⟩
  exact ⟨hwm, hhist⟩

/-- Any residual physical entry from an older authority token (`itok < s.pgAuthToken`)
    remains strictly unreadable under `readableAt`, even if not purged during recovery. -/
theorem residual_old_token_unreadable {s : SystemState} (hc : CacheConsistent s)
    {k : Key} {itok : FenceToken} {iv : Version} {ival : Val}
    (hinst : (s.cache k).installed = some (itok, iv, ival))
    (hlt : itok < s.pgAuthToken) :
    readableAt s k = none := by
  unfold readableAt
  rcases hmeta : s.cacheMeta with _ | ⟨curTok, curGen, st⟩
  · rfl
  · cases st
    · simp only [hinst]
      have h_eq : curTok = s.pgAuthToken := (hc.meta_ready_eq curTok curGen hmeta).1
      have hne : itok ≠ curTok := by rw [h_eq]; exact FenceToken.ne_of_lt hlt
      simp [hne]
    · rfl

private def wSnap1 : Snapshot := { tok := initToken, gen := 1, key := "k", ver := 1, val := "v1" }
private def w_s1 := (applyDbWrite SystemState.init "k" 1 "v1").1
private def w_s2 := (applyReaderSnapshot w_s1 "k").1
private def w_s3 := (applyDbWrite w_s2 "k" 2 "v2").1
private def w_s4 := (applyCacheFullWipe w_s3).1
private def w_s4b := (applyOpenNewEpoch w_s4 ⟨1, 2⟩).1
private def w_s5 := (applyRecoverCacheFromPg w_s4b).1

private theorem w_s1_db : (w_s1.db "k").ver = 1 := by simp [w_s1, SystemState.init, applyDbWrite]
private theorem w_s1_gen : w_s1.pgActiveGen = 1 := by simp [w_s1, SystemState.init, applyDbWrite]
private theorem w_s1_tok : w_s1.pgAuthToken = initToken := by simp [w_s1, SystemState.init, applyDbWrite]
private theorem w_s2_db : (w_s2.db "k").ver = 1 := by simp [w_s2, applyReaderSnapshot, w_s1_db]
private theorem w_s2_gen : w_s2.pgActiveGen = 1 := by simp [w_s2, applyReaderSnapshot, w_s1_gen]
private theorem w_s2_tok : w_s2.pgAuthToken = initToken := by simp [w_s2, applyReaderSnapshot, w_s1_tok]
private theorem w_s2_snap : wSnap1 ∈ w_s2.snapshots := by
  simp [w_s2, w_s1, SystemState.init, applyDbWrite, applyReaderSnapshot, wSnap1]
private theorem w_s3_db : (w_s3.db "k").ver = 2 := by simp [w_s3, applyDbWrite, w_s2_db]
private theorem w_s3_gen : w_s3.pgActiveGen = 1 := by simp [w_s3, applyDbWrite, w_s2_db, w_s2_gen]
private theorem w_s3_tok : w_s3.pgAuthToken = initToken := by simp [w_s3, applyDbWrite, w_s2_db, w_s2_tok]
private theorem w_lt : initToken < ⟨1, 2⟩ := FenceToken.lt_succ_seq 1 1
private theorem w_s4_meta : w_s4.cacheMeta = none := by simp [w_s4, applyCacheFullWipe]
private theorem w_s4_tok : w_s4.pgAuthToken = initToken := by simp [w_s4, applyCacheFullWipe, w_s3_tok]
private theorem w_s4_gen : w_s4.pgActiveGen = 1 := by simp [w_s4, applyCacheFullWipe, w_s3_gen]
private theorem w_s4_opened : w_s4.lastOpenedEpoch = some (initToken, 1) := by
  simp [w_s4, applyCacheFullWipe, w_s3, w_s2, w_s1, applyDbWrite, applyReaderSnapshot, SystemState.init]

/-- Concrete trace witness: stale fill from before `FLUSHALL` wipe + bumped PG recovery
    (`openNewEpoch` then `recoverCacheFromPg`) is rejected after recovery via strictly advanced
    `pgAuthToken` & `pgActiveGen` and seeded floor. -/
theorem stale_fill_blocked_after_wipe_recovery :
    ∃ s_rec s_after : SystemState, ∃ snap : Snapshot, ∃ dec : Decision, ∃ rval : Option Val,
      ProtocolSteps SystemState.init s_rec ∧
      snap ∈ s_rec.snapshots ∧
      snap.ver = 1 ∧
      (s_rec.db "k").ver = 2 ∧
      s_rec.invalidationWatermark s_rec.pgAuthToken "k" = 2 ∧
      applyConditionalFill s_rec snap = (s_after, dec, rval) ∧
      dec = .REJECT_STALE_TOKEN ∧
      s_after = s_rec ∧
      readableAt s_after "k" = none := by
  have hreach : ProtocolSteps SystemState.init w_s5 :=
    .step (.dbWrite _ "k" 1 "v1")
      (.step (.readerSnapshot _ "k")
        (.step (.dbWrite _ "k" 2 "v2")
          (.step (.cacheFullWipe _)
            (.step (.openNewEpoch _ ⟨1, 2⟩)
              (.step (.recoverCacheFromPg _) (.refl w_s5))))))
  have h4b_meta : w_s4b.cacheMeta = none := by
    simp [w_s4b, applyOpenNewEpoch, w_s4_meta, w_s4_tok, w_lt]
  have h4b_tok : w_s4b.pgAuthToken = ⟨1, 2⟩ := by
    simp [w_s4b, applyOpenNewEpoch, w_s4_meta, w_s4_tok, w_lt]
  have h4b_gen : w_s4b.pgActiveGen = 2 := by
    simp [w_s4b, applyOpenNewEpoch, w_s4_meta, w_s4_tok, w_lt, w_s4_gen]
  have h4b_opened : w_s4b.lastOpenedEpoch = some (initToken, 1) := by
    simp [w_s4b, applyOpenNewEpoch, w_s4_meta, w_s4_tok, w_lt, w_s4_opened]
  have h4b_db : (w_s4b.db "k").ver = 2 := by
    simp only [w_s4b, applyOpenNewEpoch, w_s4_meta, w_s4_tok, w_lt, ↓reduceIte, not_true_eq_false]
    simp [w_s4, applyCacheFullWipe, w_s3_db]
  have h4b_snap : wSnap1 ∈ w_s4b.snapshots := by
    simp only [w_s4b, applyOpenNewEpoch, w_s4_meta, w_s4_tok, w_lt, ↓reduceIte, not_true_eq_false]
    simpa [w_s4, applyCacheFullWipe, w_s3, applyDbWrite, w_s2_db] using w_s2_snap
  have hne_gen : (1 : GenId) ≠ 2 := by decide
  have h_snap_s5 : wSnap1 ∈ w_s5.snapshots := by
    simpa [w_s5, applyRecoverCacheFromPg, commitRecoverCacheFromPg, h4b_meta, h4b_opened,
      h4b_tok, h4b_gen, w_lt, hne_gen] using h4b_snap
  have h_s5_db : (w_s5.db "k").ver = 2 := by
    simp [w_s5, applyRecoverCacheFromPg, commitRecoverCacheFromPg, h4b_meta, h4b_opened,
      h4b_tok, h4b_gen, w_lt, hne_gen, h4b_db]
  have h_s5_meta : w_s5.cacheMeta = some (⟨1, 2⟩, 2, .READY) := by
    simp [w_s5, applyRecoverCacheFromPg, commitRecoverCacheFromPg, h4b_meta, h4b_opened,
      h4b_tok, h4b_gen, w_lt, hne_gen]
  have h_s5_tok : w_s5.pgAuthToken = ⟨1, 2⟩ := by
    simp [w_s5, applyRecoverCacheFromPg, commitRecoverCacheFromPg, h4b_meta, h4b_opened,
      h4b_tok, h4b_gen, w_lt, hne_gen]
  have h_wm : w_s5.invalidationWatermark w_s5.pgAuthToken "k" = 2 := by
    have hc4b := reachable_consistent (.step (.dbWrite _ "k" 1 "v1")
      (.step (.readerSnapshot _ "k") (.step (.dbWrite _ "k" 2 "v2")
        (.step (.cacheFullWipe _) (.step (.openNewEpoch _ ⟨1, 2⟩) (.refl w_s4b))))))
    have h4b_wm : w_s4b.invalidationWatermark ⟨1, 2⟩ "k" ≤ 2 := by
      have := hc4b.watermark_le_db "k"; rw [h4b_tok, h4b_db] at this; exact this
    rw [h_s5_tok]
    simp [w_s5, applyRecoverCacheFromPg, commitRecoverCacheFromPg, h4b_meta, h4b_opened,
      h4b_tok, h4b_gen, h4b_db, w_lt, hne_gen, Nat.max_eq_right h4b_wm]
  have h_fill : applyConditionalFill w_s5 wSnap1 = (w_s5, .REJECT_STALE_TOKEN, none) := by
    simp [applyConditionalFill, h_s5_meta, wSnap1, initToken]
  have h_read : readableAt w_s5 "k" = none := by
    have h4b_c : (w_s4b.cache "k").installed = none := by
      simp only [w_s4b, applyOpenNewEpoch, w_s4_meta, w_s4_tok, w_lt, ↓reduceIte, not_true_eq_false]
      simp [w_s4, applyCacheFullWipe, CacheEntry.empty]
    have hinst : (w_s5.cache "k").installed = none := by
      simp only [w_s5, applyRecoverCacheFromPg, commitRecoverCacheFromPg, h4b_meta, h4b_opened,
        h4b_tok, h4b_gen, w_lt, hne_gen, ↓reduceIte, not_true_eq_false]
      by_cases hk : "k" ∈ w_s4b.knownKeys <;> simp [hk, h4b_c]
    simp [readableAt, h_s5_meta, hinst]
  exact ⟨w_s5, w_s5, wSnap1, .REJECT_STALE_TOKEN, none, hreach, h_snap_s5, rfl, h_s5_db, h_wm, h_fill, rfl, rfl, h_read⟩

private def fp_s3 := (applyConditionalFill w_s2 wSnap1).1
private def fp_s4 := (applyDbWrite fp_s3 "k" 2 "v2").1
private def fp_s5 := (applyFencePromotion fp_s4).1
private def fp_s6 := (applyOpenNewEpoch fp_s5 ⟨2, 1⟩).1
private def fp_s7 := (applyRecoverCacheFromPg fp_s6).1

private theorem fp_s2_meta : w_s2.cacheMeta = some (initToken, 1, .READY) := by
  simp [w_s2, w_s1, SystemState.init, applyReaderSnapshot, applyDbWrite]
private theorem fp_s2_tk : w_s2.trackedKeys = [] := by
  simp [w_s2, w_s1, SystemState.init, applyReaderSnapshot, applyDbWrite]
private theorem fp_s2_c : w_s2.cache "k" = CacheEntry.empty := by
  simp [w_s2, w_s1, SystemState.init, applyReaderSnapshot, applyDbWrite]
private theorem fp_s3_inst : (fp_s3.cache "k").installed = some (initToken, 1, "v1") := by
  simp [fp_s3, applyConditionalFill, fp_s2_meta, fp_s2_tk, fp_s2_c, CacheEntry.empty, commitFill, wSnap1]
private theorem fp_s3_meta : fp_s3.cacheMeta = some (initToken, 1, .READY) := by
  simp [fp_s3, applyConditionalFill, fp_s2_meta, fp_s2_tk, fp_s2_c, CacheEntry.empty, commitFill, wSnap1]
private theorem fp_s3_db : (fp_s3.db "k").ver = 1 := by
  simp [fp_s3, applyConditionalFill, fp_s2_meta, fp_s2_tk, fp_s2_c, CacheEntry.empty, commitFill, wSnap1, w_s2_db]
private theorem fp_s3_tok : fp_s3.pgAuthToken = initToken := by
  simp [fp_s3, applyConditionalFill, fp_s2_meta, fp_s2_tk, fp_s2_c, CacheEntry.empty, commitFill, wSnap1, w_s2_tok]
private theorem fp_s3_gen : fp_s3.pgActiveGen = 1 := by
  simp [fp_s3, applyConditionalFill, fp_s2_meta, fp_s2_tk, fp_s2_c, CacheEntry.empty, commitFill, wSnap1, w_s2_gen]
private theorem fp_s4_meta : fp_s4.cacheMeta = some (initToken, 1, .READY) := by
  simp [fp_s4, applyDbWrite, fp_s3_db, fp_s3_meta]
private theorem fp_s4_tok : fp_s4.pgAuthToken = initToken := by simp [fp_s4, applyDbWrite, fp_s3_db, fp_s3_tok]
private theorem fp_s4_gen : fp_s4.pgActiveGen = 1 := by simp [fp_s4, applyDbWrite, fp_s3_db, fp_s3_gen]
private theorem fp_s4_inst : (fp_s4.cache "k").installed = some (initToken, 1, "v1") := by
  simp [fp_s4, applyDbWrite, fp_s3_db, fp_s3_inst]
private theorem fp_s5_meta : fp_s5.cacheMeta = some (initToken, 1, .REBUILDING) := by
  simp [fp_s5, applyFencePromotion, fp_s4_meta]
private theorem fp_s5_tok : fp_s5.pgAuthToken = initToken := by simp [fp_s5, applyFencePromotion, fp_s4_tok]
private theorem fp_s5_gen : fp_s5.pgActiveGen = 1 := by simp [fp_s5, applyFencePromotion, fp_s4_gen]
private theorem fp_s5_inst : (fp_s5.cache "k").installed = some (initToken, 1, "v1") := by
  simp [fp_s5, applyFencePromotion, fp_s4_inst]
private theorem fp_lt : initToken < ⟨2, 1⟩ := FenceToken.lt_timeline_bump (by decide) 1 1
private theorem fp_s5_opened : fp_s5.lastOpenedEpoch = some (initToken, 1) := by
  have h1 : w_s1.lastOpenedEpoch = some (initToken, 1) := by
    simp [w_s1, SystemState.init, applyDbWrite]
  have h2 : w_s2.lastOpenedEpoch = some (initToken, 1) := by
    simp [w_s2, applyReaderSnapshot, h1]
  have h3 : fp_s3.lastOpenedEpoch = some (initToken, 1) := by
    simp [fp_s3, applyConditionalFill, fp_s2_meta, fp_s2_tk, fp_s2_c, CacheEntry.empty,
      wSnap1, commitFill, h2]
  have h4 : fp_s4.lastOpenedEpoch = some (initToken, 1) := by
    simp [fp_s4, applyDbWrite, fp_s3_db, h3]
  simp [fp_s5, applyFencePromotion, h4]
private theorem fp_s6_meta : fp_s6.cacheMeta = some (initToken, 1, .REBUILDING) := by
  simp [fp_s6, applyOpenNewEpoch, fp_s5_meta, fp_s5_tok, fp_lt]
private theorem fp_s6_opened : fp_s6.lastOpenedEpoch = some (initToken, 1) := by
  simp [fp_s6, applyOpenNewEpoch, fp_s5_meta, fp_s5_tok, fp_lt, fp_s5_opened]
private theorem fp_s6_tok : fp_s6.pgAuthToken = ⟨2, 1⟩ := by
  simp [fp_s6, applyOpenNewEpoch, fp_s5_meta, fp_s5_tok, fp_lt]
private theorem fp_s6_gen : fp_s6.pgActiveGen = 2 := by
  simp [fp_s6, applyOpenNewEpoch, fp_s5_meta, fp_s5_tok, fp_lt, fp_s5_gen]
private theorem fp_s6_inst : (fp_s6.cache "k").installed = some (initToken, 1, "v1") := by
  simp [fp_s6, applyOpenNewEpoch, fp_s5_meta, fp_s5_tok, fp_lt, fp_s5_inst]

/-- Concrete trace witness: `fencePromotion` -> `openNewEpoch` -> `recoverCacheFromPg`
    with an old-token physical residual entry STILL populated in `(s.cache "k").installed`.
    The residual entry is unreadable and the paused old-token fill is rejected. -/
theorem stale_fill_blocked_after_fence_promotion_with_residual :
    ∃ s_rec s_after : SystemState, ∃ snap : Snapshot, ∃ dec : Decision, ∃ rval : Option Val,
      ProtocolSteps SystemState.init s_rec ∧
      (s_rec.cache "k").installed = some (⟨1, 1⟩, 1, "v1") ∧
      readableAt s_rec "k" = none ∧
      applyConditionalFill s_rec snap = (s_after, dec, rval) ∧
      dec = .REJECT_STALE_TOKEN ∧
      s_after = s_rec ∧
      readableAt s_after "k" = none := by
  have hreach : ProtocolSteps SystemState.init fp_s7 :=
    .step (.dbWrite _ "k" 1 "v1")
      (.step (.readerSnapshot _ "k")
        (.step (.conditionalFill _ wSnap1 w_s2_snap)
          (.step (.dbWrite _ "k" 2 "v2")
            (.step (.fencePromotion _)
              (.step (.openNewEpoch _ ⟨2, 1⟩)
                (.step (.recoverCacheFromPg _) (.refl fp_s7)))))))
  have hne_gen : (1 : GenId) ≠ 2 := by decide
  have h_s7_meta : fp_s7.cacheMeta = some (⟨2, 1⟩, 2, .READY) := by
    simp [fp_s7, applyRecoverCacheFromPg, commitRecoverCacheFromPg, fp_s6_meta, fp_s6_opened,
      fp_s6_tok, fp_s6_gen, fp_lt, hne_gen]
  have h_s7_inst : (fp_s7.cache "k").installed = some (⟨1, 1⟩, 1, "v1") := by
    simp only [fp_s7, applyRecoverCacheFromPg, commitRecoverCacheFromPg, fp_s6_meta, fp_s6_opened,
      fp_s6_tok, fp_s6_gen, fp_lt, hne_gen, ↓reduceIte, not_true_eq_false]
    by_cases hk : "k" ∈ fp_s6.knownKeys <;> simp [hk, fp_s6_inst, initToken]
  have h_read : readableAt fp_s7 "k" = none := by simp [readableAt, h_s7_meta, h_s7_inst]
  have h_fill : applyConditionalFill fp_s7 wSnap1 = (fp_s7, .REJECT_STALE_TOKEN, none) := by
    simp [applyConditionalFill, h_s7_meta, wSnap1, initToken]
  exact ⟨fp_s7, fp_s7, wSnap1, .REJECT_STALE_TOKEN, none, hreach, h_s7_inst, h_read, h_fill, rfl, rfl, h_read⟩

-- ============================================================================
-- 4. Quiescent Drain Matches DB (Including Inherited Nonzero Version ver = 2)
-- ============================================================================

theorem quiescent_drain_matches_db {s : SystemState} (hc : CacheConsistent s) (k : Key)
    (h_quiescent : ∀ v, (s.pgAuthToken, k, v) ∉ s.pendingInvalidations) :
    s.invalidationWatermark s.pgAuthToken k = (s.db k).ver ∧
    (∀ curTok curGen, s.cacheMeta = some (curTok, curGen, .READY) →
      ∀ v val, readableAt s k = some (v, val) →
        v = (s.db k).ver ∧ val = (s.db k).val) := by
  have h_wm : s.invalidationWatermark s.pgAuthToken k = (s.db k).ver := by
    rcases hc.watermark_covered k with h_eq | h_mem
    · exact h_eq
    · exact absurd h_mem (h_quiescent (s.db k).ver)
  refine ⟨h_wm, ?_⟩
  intro curTok curGen hm v val hread
  rcases readable_respects_watermark_and_auth hc hread with ⟨_, hge, hle, hhist⟩
  rw [h_wm] at hge
  have hv : v = (s.db k).ver := Nat.le_antisymm hle hge
  subst hv
  have hcur := hc.history_active_current k
  rw [hhist] at hcur
  exact ⟨rfl, Option.some.inj hcur⟩

private def v2OldSnap : Snapshot := { tok := initToken, gen := 1, key := "k", ver := 2, val := "v2" }
private def v2NewSnap : Snapshot := { tok := ⟨2, 1⟩, gen := 2, key := "k", ver := 2, val := "v2" }
private def v2_s1 := (applyDbWrite SystemState.init "k" 1 "v1").1
private def v2_s2 := (applyInvalidatorAdvanceFloor v2_s1 initToken "k" 1).1
private def v2_s3 := (applyDbWrite v2_s2 "k" 2 "v2").1
private def v2_s4 := (applyInvalidatorAdvanceFloor v2_s3 initToken "k" 2).1
private def v2_s5 := (applyReaderSnapshot v2_s4 "k").1
private def v2_s6 := (applyConditionalFill v2_s5 v2OldSnap).1
private def v2_s7 := (applyFencePromotion v2_s6).1
private def v2_open := (applyOpenNewEpoch v2_s7 ⟨2, 1⟩).1
private def v2_rec := (applyRecoverCacheFromPg v2_open).1
private def v2_s9 := (applyReaderSnapshot v2_rec "k").1
private def v2_final := (applyConditionalFill v2_s9 v2NewSnap).1

private theorem v2_hp1 : (initToken, "k", 1) ∈ v2_s1.pendingInvalidations := by
  simp [v2_s1, SystemState.init, applyDbWrite]
private theorem v2_s1_meta : v2_s1.cacheMeta = some (initToken, 1, .READY) := by
  simp [v2_s1, SystemState.init, applyDbWrite]
private theorem v2_s1_db : v2_s1.db "k" = { ver := 1, val := "v1" } := by
  simp [v2_s1, SystemState.init, applyDbWrite]
private theorem v2_s1_tok : v2_s1.pgAuthToken = initToken := by simp [v2_s1, SystemState.init, applyDbWrite]
private theorem v2_s1_gen : v2_s1.pgActiveGen = 1 := by simp [v2_s1, SystemState.init, applyDbWrite]
private theorem v2_s1_tk : v2_s1.trackedKeys = [] := by simp [v2_s1, SystemState.init, applyDbWrite]
private theorem v2_s1_c : v2_s1.cache "k" = CacheEntry.empty := by simp [v2_s1, SystemState.init, applyDbWrite]

private theorem v2_s2_meta : v2_s2.cacheMeta = some (initToken, 1, .READY) := by
  simp [v2_s2, applyInvalidatorAdvanceFloor, v2_s1_meta, v2_s1_tk]
private theorem v2_s2_db : v2_s2.db "k" = { ver := 1, val := "v1" } := by
  simp [v2_s2, applyInvalidatorAdvanceFloor, v2_s1_meta, v2_s1_tk, v2_s1_db]
private theorem v2_s2_tok : v2_s2.pgAuthToken = initToken := by
  simp [v2_s2, applyInvalidatorAdvanceFloor, v2_s1_meta, v2_s1_tk, v2_s1_tok]
private theorem v2_s2_gen : v2_s2.pgActiveGen = 1 := by
  simp [v2_s2, applyInvalidatorAdvanceFloor, v2_s1_meta, v2_s1_tk, v2_s1_gen]
private theorem v2_s2_pend : v2_s2.pendingInvalidations = [] := by
  simp [v2_s2, applyInvalidatorAdvanceFloor, v2_s1, SystemState.init, applyDbWrite]
private theorem v2_s2_c : v2_s2.cache "k" = { floorTok := some initToken, floorVer := 1, installed := none } := by
  simp [v2_s2, applyInvalidatorAdvanceFloor, v2_s1_meta, v2_s1_tk, v2_s1_c, CacheEntry.empty]
private theorem v2_s2_tk : v2_s2.trackedKeys = ["k"] := by
  simp [v2_s2, applyInvalidatorAdvanceFloor, v2_s1_meta, v2_s1_tk, insertKey]

private theorem v2_s3_db : v2_s3.db "k" = { ver := 2, val := "v2" } := by simp [v2_s3, applyDbWrite, v2_s2_db]
private theorem v2_s3_meta : v2_s3.cacheMeta = some (initToken, 1, .READY) := by
  simp [v2_s3, applyDbWrite, v2_s2_db, v2_s2_meta]
private theorem v2_s3_tok : v2_s3.pgAuthToken = initToken := by simp [v2_s3, applyDbWrite, v2_s2_db, v2_s2_tok]
private theorem v2_s3_gen : v2_s3.pgActiveGen = 1 := by simp [v2_s3, applyDbWrite, v2_s2_db, v2_s2_gen]
private theorem v2_s3_c : v2_s3.cache "k" = { floorTok := some initToken, floorVer := 1, installed := none } := by
  simp [v2_s3, applyDbWrite, v2_s2_db, v2_s2_c]
private theorem v2_s3_tk : v2_s3.trackedKeys = ["k"] := by simp [v2_s3, applyDbWrite, v2_s2_db, v2_s2_tk]
private theorem v2_hp3 : (initToken, "k", 2) ∈ v2_s3.pendingInvalidations := by
  simp [v2_s3, applyDbWrite, v2_s2_db, v2_s2_tok]
private theorem v2_s3_pend : v2_s3.pendingInvalidations = [(initToken, "k", 2)] := by
  simp [v2_s3, applyDbWrite, v2_s2_db, v2_s2_tok, v2_s2_pend]

private theorem v2_s4_meta : v2_s4.cacheMeta = some (initToken, 1, .READY) := by
  simp [v2_s4, applyInvalidatorAdvanceFloor, v2_s3_meta, v2_s3_tk, v2_s3_c]
private theorem v2_s4_db : v2_s4.db "k" = { ver := 2, val := "v2" } := by
  simp [v2_s4, applyInvalidatorAdvanceFloor, v2_s3_meta, v2_s3_tk, v2_s3_c, v2_s3_db]
private theorem v2_s4_tok : v2_s4.pgAuthToken = initToken := by
  simp [v2_s4, applyInvalidatorAdvanceFloor, v2_s3_meta, v2_s3_tk, v2_s3_c, v2_s3_tok]
private theorem v2_s4_gen : v2_s4.pgActiveGen = 1 := by
  simp [v2_s4, applyInvalidatorAdvanceFloor, v2_s3_meta, v2_s3_tk, v2_s3_c, v2_s3_gen]
private theorem v2_s4_pend : v2_s4.pendingInvalidations = [] := by
  simp [v2_s4, applyInvalidatorAdvanceFloor, v2_s3_meta, v2_s3_tk, v2_s3_c, v2_s3_pend]
private theorem v2_s4_c : v2_s4.cache "k" = { floorTok := some initToken, floorVer := 2, installed := none } := by
  simp [v2_s4, applyInvalidatorAdvanceFloor, v2_s3_meta, v2_s3_tk, v2_s3_c]
private theorem v2_s4_tk : v2_s4.trackedKeys = ["k"] := by
  simp [v2_s4, applyInvalidatorAdvanceFloor, v2_s3_meta, v2_s3_tk, v2_s3_c, insertKey]

private theorem v2_hs5 : v2OldSnap ∈ v2_s5.snapshots := by
  simp [v2_s5, applyReaderSnapshot, v2_s4_tok, v2_s4_gen, v2_s4_db, v2OldSnap]
private theorem v2_s5_meta : v2_s5.cacheMeta = some (initToken, 1, .READY) := by
  simp [v2_s5, applyReaderSnapshot, v2_s4_meta]
private theorem v2_s5_db : v2_s5.db "k" = { ver := 2, val := "v2" } := by
  simp [v2_s5, applyReaderSnapshot, v2_s4_db]
private theorem v2_s5_tok : v2_s5.pgAuthToken = initToken := by
  simp [v2_s5, applyReaderSnapshot, v2_s4_tok]
private theorem v2_s5_gen : v2_s5.pgActiveGen = 1 := by
  simp [v2_s5, applyReaderSnapshot, v2_s4_gen]
private theorem v2_s5_pend : v2_s5.pendingInvalidations = [] := by
  simp [v2_s5, applyReaderSnapshot, v2_s4_pend]
private theorem v2_s5_c : v2_s5.cache "k" = { floorTok := some initToken, floorVer := 2, installed := none } := by
  simp [v2_s5, applyReaderSnapshot, v2_s4_c]
private theorem v2_s5_tk : v2_s5.trackedKeys = ["k"] := by simp [v2_s5, applyReaderSnapshot, v2_s4_tk]

private theorem v2_s6_meta : v2_s6.cacheMeta = some (initToken, 1, .READY) := by
  simp [v2_s6, applyConditionalFill, v2_s5_meta, v2_s5_tk, v2_s5_c, v2OldSnap, commitFill]
private theorem v2_s6_db : v2_s6.db "k" = { ver := 2, val := "v2" } := by
  simp [v2_s6, applyConditionalFill, v2_s5_meta, v2_s5_tk, v2_s5_c, v2OldSnap, commitFill, v2_s5_db]
private theorem v2_s6_tok : v2_s6.pgAuthToken = initToken := by
  simp [v2_s6, applyConditionalFill, v2_s5_meta, v2_s5_tk, v2_s5_c, v2OldSnap, commitFill, v2_s5_tok]
private theorem v2_s6_gen : v2_s6.pgActiveGen = 1 := by
  simp [v2_s6, applyConditionalFill, v2_s5_meta, v2_s5_tk, v2_s5_c, v2OldSnap, commitFill, v2_s5_gen]
private theorem v2_s6_pend : v2_s6.pendingInvalidations = [] := by
  simp [v2_s6, applyConditionalFill, v2_s5_meta, v2_s5_tk, v2_s5_c, v2OldSnap, commitFill, v2_s5_pend]
private theorem v2_s6_inst : (v2_s6.cache "k").installed = some (initToken, 2, "v2") := by
  simp [v2_s6, applyConditionalFill, v2_s5_meta, v2_s5_tk, v2_s5_c, v2OldSnap, commitFill]

private theorem v2_s7_meta : v2_s7.cacheMeta = some (initToken, 1, .REBUILDING) := by
  simp [v2_s7, applyFencePromotion, v2_s6_meta]
private theorem v2_s7_db : v2_s7.db "k" = { ver := 2, val := "v2" } := by
  simp [v2_s7, applyFencePromotion, v2_s6_db]
private theorem v2_s7_tok : v2_s7.pgAuthToken = initToken := by simp [v2_s7, applyFencePromotion, v2_s6_tok]
private theorem v2_s7_gen : v2_s7.pgActiveGen = 1 := by simp [v2_s7, applyFencePromotion, v2_s6_gen]
private theorem v2_s7_pend : v2_s7.pendingInvalidations = [] := by
  simp [v2_s7, applyFencePromotion, v2_s6_pend]
private theorem v2_s7_inst : (v2_s7.cache "k").installed = some (initToken, 2, "v2") := by
  simp [v2_s7, applyFencePromotion, v2_s6_inst]
private theorem v2_s7_opened : v2_s7.lastOpenedEpoch = some (initToken, 1) := by
  have h1 : v2_s1.lastOpenedEpoch = some (initToken, 1) := by
    simp [v2_s1, SystemState.init, applyDbWrite]
  have h2 : v2_s2.lastOpenedEpoch = some (initToken, 1) := by
    simp [v2_s2, applyInvalidatorAdvanceFloor, v2_s1_meta, v2_s1_tk, h1]
  have h3 : v2_s3.lastOpenedEpoch = some (initToken, 1) := by
    simp [v2_s3, applyDbWrite, v2_s2_db, h2]
  have h4 : v2_s4.lastOpenedEpoch = some (initToken, 1) := by
    simp [v2_s4, applyInvalidatorAdvanceFloor, v2_s3_meta, v2_s3_tk, v2_s3_c, h3]
  have h5 : v2_s5.lastOpenedEpoch = some (initToken, 1) := by
    simp [v2_s5, applyReaderSnapshot, h4]
  have h6 : v2_s6.lastOpenedEpoch = some (initToken, 1) := by
    simp [v2_s6, applyConditionalFill, v2_s5_meta, v2_s5_tk, v2_s5_c, v2OldSnap, commitFill, h5]
  simp [v2_s7, applyFencePromotion, h6]

private theorem v2_open_meta : v2_open.cacheMeta = some (initToken, 1, .REBUILDING) := by
  simp [v2_open, applyOpenNewEpoch, v2_s7_meta, v2_s7_tok, fp_lt]
private theorem v2_open_opened : v2_open.lastOpenedEpoch = some (initToken, 1) := by
  simp [v2_open, applyOpenNewEpoch, v2_s7_meta, v2_s7_tok, fp_lt, v2_s7_opened]
private theorem v2_open_tok : v2_open.pgAuthToken = ⟨2, 1⟩ := by
  simp [v2_open, applyOpenNewEpoch, v2_s7_meta, v2_s7_tok, fp_lt]
private theorem v2_open_gen : v2_open.pgActiveGen = 2 := by
  simp [v2_open, applyOpenNewEpoch, v2_s7_meta, v2_s7_tok, fp_lt, v2_s7_gen]
private theorem v2_open_db : v2_open.db "k" = { ver := 2, val := "v2" } := by
  simp [v2_open, applyOpenNewEpoch, v2_s7_meta, v2_s7_tok, fp_lt, v2_s7_db]
private theorem v2_open_pend : v2_open.pendingInvalidations = [] := by
  simp [v2_open, applyOpenNewEpoch, v2_s7_meta, v2_s7_tok, fp_lt, v2_s7_pend]
private theorem v2_open_inst : (v2_open.cache "k").installed = some (initToken, 2, "v2") := by
  simp [v2_open, applyOpenNewEpoch, v2_s7_meta, v2_s7_tok, fp_lt, v2_s7_inst]

private theorem v2_open_kk : "k" ∈ v2_open.knownKeys := by
  have h1 : "k" ∈ v2_s1.knownKeys := by simp [v2_s1, SystemState.init, applyDbWrite, insertKey]
  have h2 : "k" ∈ v2_s2.knownKeys := by
    simp [v2_s2, applyInvalidatorAdvanceFloor, v2_s1_meta, v2_s1_tk, h1]
  have h3 : "k" ∈ v2_s3.knownKeys := by
    simp [v2_s3, applyDbWrite, v2_s2_db, mem_insertKey]
  have h4 : "k" ∈ v2_s4.knownKeys := by
    simp [v2_s4, applyInvalidatorAdvanceFloor, v2_s3_meta, v2_s3_tk, v2_s3_c, h3]
  have h5 : "k" ∈ v2_s5.knownKeys := by simp [v2_s5, applyReaderSnapshot, h4]
  have h6 : "k" ∈ v2_s6.knownKeys := by
    simp [v2_s6, applyConditionalFill, v2_s5_meta, v2_s5_tk, v2_s5_c, v2OldSnap, commitFill, h5]
  have h7 : "k" ∈ v2_s7.knownKeys := by simp [v2_s7, applyFencePromotion, h6]
  simp [v2_open, applyOpenNewEpoch, v2_s7_meta, v2_s7_tok, fp_lt, h7]

private theorem v2_rec_ne_gen : (1 : GenId) ≠ 2 := by decide
private theorem v2_rec_tok : v2_rec.pgAuthToken = ⟨2, 1⟩ := by
  simp [v2_rec, applyRecoverCacheFromPg, commitRecoverCacheFromPg, v2_open_meta, v2_open_opened,
    v2_open_tok, v2_open_gen, fp_lt, v2_rec_ne_gen]
private theorem v2_rec_gen : v2_rec.pgActiveGen = 2 := by
  simp [v2_rec, applyRecoverCacheFromPg, commitRecoverCacheFromPg, v2_open_meta, v2_open_opened,
    v2_open_tok, v2_open_gen, fp_lt, v2_rec_ne_gen]
private theorem v2_rec_meta : v2_rec.cacheMeta = some (⟨2, 1⟩, 2, .READY) := by
  simp [v2_rec, applyRecoverCacheFromPg, commitRecoverCacheFromPg, v2_open_meta, v2_open_opened,
    v2_open_tok, v2_open_gen, fp_lt, v2_rec_ne_gen]
private theorem v2_rec_db : v2_rec.db "k" = { ver := 2, val := "v2" } := by
  simp [v2_rec, applyRecoverCacheFromPg, commitRecoverCacheFromPg, v2_open_meta, v2_open_opened,
    v2_open_tok, v2_open_gen, fp_lt, v2_rec_ne_gen, v2_open_db]
private theorem v2_rec_inst : (v2_rec.cache "k").installed = some (⟨1, 1⟩, 2, "v2") := by
  simp only [v2_rec, applyRecoverCacheFromPg, commitRecoverCacheFromPg, v2_open_meta, v2_open_opened,
    v2_open_tok, v2_open_gen, fp_lt, v2_rec_ne_gen, ↓reduceIte, not_true_eq_false]
  simp [v2_open_kk, v2_open_inst, initToken]
private theorem v2_rec_c :
    v2_rec.cache "k" = { floorTok := some ⟨2, 1⟩, floorVer := 2, installed := some (⟨1, 1⟩, 2, "v2") } := by
  simp only [v2_rec, applyRecoverCacheFromPg, commitRecoverCacheFromPg, v2_open_meta, v2_open_opened,
    v2_open_tok, v2_open_gen, fp_lt, v2_rec_ne_gen, ↓reduceIte, not_true_eq_false]
  simp [v2_open_kk, v2_open_db, v2_open_inst, initToken]

/-- Round 3 S2-01 Resolution Proof:
    Coordinated promotion with key `"k"` already at `ver = 2` on the surviving DB,
    with ZERO post-promotion writes under the new epoch token `⟨2, 1⟩`. -/
theorem quiescent_drain_inherited_v2_no_post_writes :
    ∃ s_open s_rec s_final : SystemState,
      ProtocolSteps SystemState.init s_open ∧
      ProtocolSteps s_open s_rec ∧
      ProtocolSteps s_rec s_final ∧
      s_open.pgAuthToken = ⟨2, 1⟩ ∧
      (s_open.db "k").ver = 2 ∧
      (s_open.db "k").val = "v2" ∧
      (∀ v, (s_open.pgAuthToken, "k", v) ∉ s_open.pendingInvalidations) ∧
      s_open.invalidationWatermark ⟨2, 1⟩ "k" = 2 ∧
      (s_rec.cache "k").installed = some (⟨1, 1⟩, 2, "v2") ∧
      readableAt s_rec "k" = none ∧
      (applyInvalidatorAdvanceFloor s_rec ⟨1, 1⟩ "k" 2).2.1 = .REJECT_STALE_TOKEN ∧
      (applyConditionalFill s_rec { tok := ⟨1, 1⟩, gen := 1, key := "k", ver := 2, val := "v2" }).2.1 = .REJECT_STALE_TOKEN ∧
      readableAt s_final "k" = some (2, "v2") ∧
      (s_final.db "k").ver = 2 ∧
      (s_final.db "k").val = "v2" := by
  have hreach_open : ProtocolSteps SystemState.init v2_open :=
    .step (.dbWrite _ "k" 1 "v1")
      (.step (.invalidatorAdvanceFloor _ initToken "k" 1 (Or.inl v2_hp1))
        (.step (.dbWrite _ "k" 2 "v2")
          (.step (.invalidatorAdvanceFloor _ initToken "k" 2 (Or.inl v2_hp3))
            (.step (.readerSnapshot _ "k")
              (.step (.conditionalFill _ v2OldSnap v2_hs5)
                (.step (.fencePromotion _)
                  (.step (.openNewEpoch _ ⟨2, 1⟩) (.refl v2_open))))))))
  have hreach_rec : ProtocolSteps v2_open v2_rec :=
    ProtocolSteps.single (.recoverCacheFromPg v2_open)
  have h_open_nopend : ∀ v, (v2_open.pgAuthToken, "k", v) ∉ v2_open.pendingInvalidations := by
    intro v; simp [v2_open_pend]
  have h_open_wm : v2_open.invalidationWatermark ⟨2, 1⟩ "k" = 2 := by
    have hq := (quiescent_drain_matches_db (reachable_consistent hreach_open) "k" h_open_nopend).1
    rw [v2_open_tok, v2_open_db] at hq
    exact hq
  have h_rec_read : readableAt v2_rec "k" = none := by
    simp [readableAt, v2_rec_meta, v2_rec_inst]
  have h_old_inv : (applyInvalidatorAdvanceFloor v2_rec ⟨1, 1⟩ "k" 2).2.1 = .REJECT_STALE_TOKEN := by
    simp [applyInvalidatorAdvanceFloor, v2_rec_meta]
  have h_old_fill :
      (applyConditionalFill v2_rec { tok := ⟨1, 1⟩, gen := 1, key := "k", ver := 2, val := "v2" }).2.1 =
      .REJECT_STALE_TOKEN := by
    simp [applyConditionalFill, v2_rec_meta]
  have hs9 : v2NewSnap ∈ v2_s9.snapshots := by
    simp [v2_s9, applyReaderSnapshot, v2_rec_tok, v2_rec_gen, v2_rec_db, v2NewSnap]
  have hreach_final : ProtocolSteps v2_rec v2_final :=
    .step (.readerSnapshot _ "k") (.step (.conditionalFill _ v2NewSnap hs9) (.refl v2_final))
  have hs9_meta : v2_s9.cacheMeta = some (⟨2, 1⟩, 2, .READY) := by
    simp [v2_s9, applyReaderSnapshot, v2_rec_meta]
  have hs9_c : v2_s9.cache "k" = { floorTok := some ⟨2, 1⟩, floorVer := 2, installed := some (⟨1, 1⟩, 2, "v2") } := by
    simp [v2_s9, applyReaderSnapshot, v2_rec_c]
  have hs9_db : v2_s9.db "k" = { ver := 2, val := "v2" } := by
    simp [v2_s9, applyReaderSnapshot, v2_rec_db]
  have h_final_read : readableAt v2_final "k" = some (2, "v2") := by
    by_cases h_tk : "k" ∈ v2_s9.trackedKeys <;>
      simp [readableAt, v2_final, applyConditionalFill, hs9_meta, hs9_c, h_tk, v2NewSnap, commitFill]
  have h_final_db : v2_final.db "k" = { ver := 2, val := "v2" } := by
    by_cases h_tk : "k" ∈ v2_s9.trackedKeys <;>
      simp [v2_final, applyConditionalFill, hs9_meta, hs9_c, h_tk, v2NewSnap, commitFill, hs9_db]
  exact ⟨v2_open, v2_rec, v2_final, hreach_open, hreach_rec, hreach_final,
    v2_open_tok, by simp [v2_open_db], by simp [v2_open_db], h_open_nopend, h_open_wm,
    v2_rec_inst, h_rec_read, h_old_inv, h_old_fill, h_final_read,
    by simp [h_final_db], by simp [h_final_db]⟩

-- ============================================================================
-- 5. Liveness (Fresh Fill Reachability) & Eviction Preservation
-- ============================================================================

private def ffSnap : Snapshot := { tok := initToken, gen := 1, key := "k", ver := 1, val := "v1" }
private def ff_s3 := (applyReaderSnapshot v2_s2 "k").1
private def ff_s4 := (applyConditionalFill ff_s3 ffSnap).1

theorem fresh_fill_reachable :
    ∃ s : SystemState, ∃ k : Key, ∃ v : Version, ∃ val : Val,
      ProtocolSteps SystemState.init s ∧
      CacheConsistent s ∧
      0 < v ∧
      (s.cache k).floorVer = v ∧
      readableAt s k = some (v, val) ∧
      v = (s.db k).ver ∧
      val = (s.db k).val := by
  have hs3 : ffSnap ∈ ff_s3.snapshots := by
    simp [ff_s3, applyReaderSnapshot, v2_s2_tok, v2_s2_gen, v2_s2_db, ffSnap]
  have hs3_meta : ff_s3.cacheMeta = some (initToken, 1, .READY) := by
    simp [ff_s3, applyReaderSnapshot, v2_s2_meta]
  have hs3_tk : ff_s3.trackedKeys = ["k"] := by simp [ff_s3, applyReaderSnapshot, v2_s2_tk]
  have hs3_c : ff_s3.cache "k" = { floorTok := some initToken, floorVer := 1, installed := none } := by
    simp [ff_s3, applyReaderSnapshot, v2_s2_c]
  have hs3_db : ff_s3.db "k" = { ver := 1, val := "v1" } := by
    simp [ff_s3, applyReaderSnapshot, v2_s2_db]
  have hreach : ProtocolSteps SystemState.init ff_s4 :=
    .step (.dbWrite _ "k" 1 "v1")
      (.step (.invalidatorAdvanceFloor _ initToken "k" 1 (Or.inl v2_hp1))
        (.step (.readerSnapshot _ "k")
          (.step (.conditionalFill _ ffSnap hs3) (.refl ff_s4))))
  refine ⟨ff_s4, "k", 1, "v1", hreach, reachable_consistent hreach, Nat.zero_lt_one, ?_, ?_, ?_, ?_⟩
  · simp [ff_s4, applyConditionalFill, hs3_meta, hs3_tk, hs3_c, ffSnap, commitFill]
  · simp [readableAt, ff_s4, applyConditionalFill, hs3_meta, hs3_tk, hs3_c, ffSnap, commitFill]
  · simp [ff_s4, applyConditionalFill, hs3_meta, hs3_tk, hs3_c, ffSnap, commitFill, hs3_db]
  · simp [ff_s4, applyConditionalFill, hs3_meta, hs3_tk, hs3_c, ffSnap, commitFill, hs3_db]

theorem eviction_preserves_floor_and_safety {s : SystemState}
    (hc : CacheConsistent s) (k : Key) :
    let s' := (applyEvictValueKeepFloor s k).1
    ProtocolStep s s' ∧
    CacheConsistent s' ∧
    (s'.cache k).installed = none ∧
    readableAt s' k = none ∧
    (s'.cache k).floorTok = (s.cache k).floorTok ∧
    (s'.cache k).floorVer = (s.cache k).floorVer ∧
    s'.invalidationWatermark = s.invalidationWatermark ∧
    (∀ snap : Snapshot,
      snap.ver < s'.invalidationWatermark s'.pgAuthToken snap.key →
      snap.tok = s'.pgAuthToken →
      (applyConditionalFill s' snap).2.1 ≠ .ACCEPT_FILL ∧
      (applyConditionalFill s' snap).1 = s') := by
  let s' := (applyEvictValueKeepFloor s k).1
  have hstep : ProtocolStep s s' := .evictValueKeepFloor s k
  have hc' : CacheConsistent s' := evictValueKeepFloor_preserves hc k
  refine ⟨hstep, hc', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [applyEvictValueKeepFloor]
  · unfold readableAt
    dsimp only [s', applyEvictValueKeepFloor]
    rcases s.cacheMeta with _ | ⟨curTok, curGen, st⟩
    · rfl
    · cases st
      · simp
      · rfl
  · simp [applyEvictValueKeepFloor]
  · simp [applyEvictValueKeepFloor]
  · simp [applyEvictValueKeepFloor]
  · intro snap hlt htok
    have hres := stale_late_fill_impossible hc' snap (Or.inr (Or.inr ⟨htok, hlt⟩))
    exact ⟨hres.1, hres.2.2.1⟩

/-- Regression check: first `applyConditionalFill` on an untracked key with no prior floor
    sets `floorTok = some curTok` and `floorVer = snap.ver` (matching Lua `CONDITIONAL_FILL`
    and `pg_valkey_replay_lean`), while also setting `trackedKeys` and `readableAt`. -/
theorem first_fill_sets_floor_to_snap_ver :
    ∃ s1 s2 s3 : SystemState, ∃ snap : Snapshot,
      ProtocolSteps SystemState.init s3 ∧
      s1 = (applyDbWrite SystemState.init "k" 1 "v1").1 ∧
      s2 = (applyReaderSnapshot s1 "k").1 ∧
      "k" ∉ s2.trackedKeys ∧
      (s2.cache "k").floorTok = none ∧
      applyConditionalFill s2 snap = (s3, .ACCEPT_FILL, some "v1") ∧
      "k" ∈ s3.trackedKeys ∧
      (s3.cache "k").floorTok = some initToken ∧
      (s3.cache "k").floorVer = snap.ver ∧
      (s3.cache "k").floorVer = 1 ∧
      readableAt s3 "k" = some (1, "v1") := by
  have hreach : ProtocolSteps SystemState.init fp_s3 :=
    .step (.dbWrite _ "k" 1 "v1")
      (.step (.readerSnapshot _ "k")
        (.step (.conditionalFill _ wSnap1 w_s2_snap) (.refl fp_s3)))
  have hnot_tk : "k" ∉ w_s2.trackedKeys := by simp [fp_s2_tk]
  have hft_none : (w_s2.cache "k").floorTok = none := by simp [fp_s2_c, CacheEntry.empty]
  have hfill : applyConditionalFill w_s2 wSnap1 = (fp_s3, .ACCEPT_FILL, some "v1") := by
    simp [fp_s3, applyConditionalFill, fp_s2_meta, fp_s2_tk, fp_s2_c, CacheEntry.empty, wSnap1, commitFill]
  have htk3 : "k" ∈ fp_s3.trackedKeys := by
    simp [fp_s3, applyConditionalFill, fp_s2_meta, fp_s2_tk, fp_s2_c, CacheEntry.empty, wSnap1, commitFill, insertKey]
  have hft3 : (fp_s3.cache "k").floorTok = some initToken := by
    simp [fp_s3, applyConditionalFill, fp_s2_meta, fp_s2_tk, fp_s2_c, CacheEntry.empty, wSnap1, commitFill]
  have hfv3 : (fp_s3.cache "k").floorVer = 1 := by
    simp [fp_s3, applyConditionalFill, fp_s2_meta, fp_s2_tk, fp_s2_c, CacheEntry.empty, wSnap1, commitFill]
  have hread3 : readableAt fp_s3 "k" = some (1, "v1") := by
    simp [readableAt, fp_s3_meta, fp_s3_inst]
  exact ⟨w_s1, w_s2, fp_s3, wSnap1, hreach, rfl, rfl, hnot_tk, hft_none, hfill, htk3, hft3,
    hfv3, hfv3, hread3⟩

private def prSnap : Snapshot := { tok := ⟨2, 1⟩, gen := 2, key := "unseen", ver := 1, val := "v1" }
private def pr_s1 := (applyFencePromotion SystemState.init).1
private def pr_s2 := (applyOpenNewEpoch pr_s1 ⟨2, 1⟩).1
private def pr_s3 := (applyRecoverCacheFromPg pr_s2).1
private def pr_s4 := (applyDbWrite pr_s3 "unseen" 1 "v1").1
private def pr_s5 := (applyReaderSnapshot pr_s4 "unseen").1
private def pr_s6 := (applyConditionalFill pr_s5 prSnap).1

private theorem pr_s1_meta : pr_s1.cacheMeta = some (initToken, 1, .REBUILDING) := by
  simp [pr_s1, applyFencePromotion, SystemState.init]
private theorem pr_s1_tok : pr_s1.pgAuthToken = initToken := by
  simp [pr_s1, applyFencePromotion, SystemState.init]
private theorem pr_s1_gen : pr_s1.pgActiveGen = 1 := by
  simp [pr_s1, applyFencePromotion, SystemState.init]
private theorem pr_s1_opened : pr_s1.lastOpenedEpoch = some (initToken, 1) := by
  simp [pr_s1, applyFencePromotion, SystemState.init]
private theorem pr_s1_kk : pr_s1.knownKeys = [] := by
  simp [pr_s1, applyFencePromotion, SystemState.init]
private theorem pr_s1_c : pr_s1.cache "unseen" = CacheEntry.empty := by
  simp [pr_s1, applyFencePromotion, SystemState.init]

private theorem pr_s2_meta : pr_s2.cacheMeta = some (initToken, 1, .REBUILDING) := by
  simp [pr_s2, applyOpenNewEpoch, pr_s1_meta, pr_s1_tok, fp_lt]
private theorem pr_s2_opened : pr_s2.lastOpenedEpoch = some (initToken, 1) := by
  simp [pr_s2, applyOpenNewEpoch, pr_s1_meta, pr_s1_tok, fp_lt, pr_s1_opened]
private theorem pr_s2_tok : pr_s2.pgAuthToken = ⟨2, 1⟩ := by
  simp [pr_s2, applyOpenNewEpoch, pr_s1_meta, pr_s1_tok, fp_lt]
private theorem pr_s2_gen : pr_s2.pgActiveGen = 2 := by
  simp [pr_s2, applyOpenNewEpoch, pr_s1_meta, pr_s1_tok, fp_lt, pr_s1_gen]
private theorem pr_s2_kk : pr_s2.knownKeys = [] := by
  simp [pr_s2, applyOpenNewEpoch, pr_s1_meta, pr_s1_tok, fp_lt, pr_s1_kk]
private theorem pr_s2_c : pr_s2.cache "unseen" = CacheEntry.empty := by
  simp [pr_s2, applyOpenNewEpoch, pr_s1_meta, pr_s1_tok, fp_lt, pr_s1_c]

private theorem pr_ne_gen : (1 : GenId) ≠ 2 := by decide
private theorem pr_s3_meta : pr_s3.cacheMeta = some (⟨2, 1⟩, 2, .READY) := by
  simp [pr_s3, applyRecoverCacheFromPg, commitRecoverCacheFromPg, pr_s2_meta, pr_s2_opened,
    pr_s2_tok, pr_s2_gen, fp_lt, pr_ne_gen]
private theorem pr_s3_tok : pr_s3.pgAuthToken = ⟨2, 1⟩ := by
  simp [pr_s3, applyRecoverCacheFromPg, commitRecoverCacheFromPg, pr_s2_meta, pr_s2_opened,
    pr_s2_tok, pr_s2_gen, fp_lt, pr_ne_gen]
private theorem pr_s3_gen : pr_s3.pgActiveGen = 2 := by
  simp [pr_s3, applyRecoverCacheFromPg, commitRecoverCacheFromPg, pr_s2_meta, pr_s2_opened,
    pr_s2_tok, pr_s2_gen, fp_lt, pr_ne_gen]
private theorem pr_s3_tk : pr_s3.trackedKeys = [] := by
  simp [pr_s3, applyRecoverCacheFromPg, commitRecoverCacheFromPg, pr_s2_meta, pr_s2_opened,
    pr_s2_tok, pr_s2_gen, fp_lt, pr_ne_gen, pr_s2_kk]
private theorem pr_s3_c : pr_s3.cache "unseen" = CacheEntry.empty := by
  simp only [pr_s3, applyRecoverCacheFromPg, commitRecoverCacheFromPg, pr_s2_meta, pr_s2_opened,
    pr_s2_tok, pr_s2_gen, fp_lt, pr_ne_gen, ↓reduceIte, not_true_eq_false]
  simp [pr_s2_kk, pr_s2_c, CacheEntry.empty]
private theorem pr_s3_db : (pr_s3.db "unseen").ver = 0 := by
  have h1 : (pr_s1.db "unseen").ver = 0 := by simp [pr_s1, applyFencePromotion, SystemState.init]
  have h2 : (pr_s2.db "unseen").ver = 0 := by
    simp [pr_s2, applyOpenNewEpoch, pr_s1_meta, pr_s1_tok, fp_lt, h1]
  simp [pr_s3, applyRecoverCacheFromPg, commitRecoverCacheFromPg, pr_s2_meta, pr_s2_opened,
    pr_s2_tok, pr_s2_gen, fp_lt, pr_ne_gen, h2]

private theorem pr_s4_meta : pr_s4.cacheMeta = some (⟨2, 1⟩, 2, .READY) := by
  simp [pr_s4, applyDbWrite, pr_s3_db, pr_s3_meta]
private theorem pr_s4_tok : pr_s4.pgAuthToken = ⟨2, 1⟩ := by
  simp [pr_s4, applyDbWrite, pr_s3_db, pr_s3_tok]
private theorem pr_s4_gen : pr_s4.pgActiveGen = 2 := by
  simp [pr_s4, applyDbWrite, pr_s3_db, pr_s3_gen]
private theorem pr_s4_tk : pr_s4.trackedKeys = [] := by
  simp [pr_s4, applyDbWrite, pr_s3_db, pr_s3_tk]
private theorem pr_s4_c : pr_s4.cache "unseen" = CacheEntry.empty := by
  simp [pr_s4, applyDbWrite, pr_s3_db, pr_s3_c]
private theorem pr_s4_db : pr_s4.db "unseen" = { ver := 1, val := "v1" } := by
  simp [pr_s4, applyDbWrite, pr_s3_db]

private theorem pr_s5_meta : pr_s5.cacheMeta = some (⟨2, 1⟩, 2, .READY) := by
  simp [pr_s5, applyReaderSnapshot, pr_s4_meta]
private theorem pr_s5_tk : pr_s5.trackedKeys = [] := by
  simp [pr_s5, applyReaderSnapshot, pr_s4_tk]
private theorem pr_s5_c : pr_s5.cache "unseen" = CacheEntry.empty := by
  simp [pr_s5, applyReaderSnapshot, pr_s4_c]
private theorem pr_s5_snap : prSnap ∈ pr_s5.snapshots := by
  simp [pr_s5, applyReaderSnapshot, pr_s4_tok, pr_s4_gen, pr_s4_db, prSnap]

/-- Regression witness (`REV-ALL-R2`): fencing an empty cache, bumping `(⟨2, 1⟩, 2)`,
    reopening (`recoverCacheFromPg`), and then writing and filling a previously unseen key `"unseen"`
    must leave `"unseen"` untracked with `floorTok = none` after reopen and set `floorTok = some ⟨2, 1⟩`
    and `floorVer = 1` on its first `applyConditionalFill` (matching `Main.lean` and `lua_scripts.py`). -/
theorem post_reopen_first_fill_sets_floor :
    ∃ s_reopen s_snap s_filled : SystemState, ∃ snap : Snapshot,
      ProtocolSteps SystemState.init s_reopen ∧
      ProtocolSteps s_reopen s_filled ∧
      "unseen" ∉ s_reopen.trackedKeys ∧
      (s_reopen.cache "unseen").floorTok = none ∧
      (s_reopen.cache "unseen").floorVer = 0 ∧
      snap ∈ s_snap.snapshots ∧
      applyConditionalFill s_snap snap = (s_filled, .ACCEPT_FILL, some "v1") ∧
      "unseen" ∈ s_filled.trackedKeys ∧
      (s_filled.cache "unseen").floorTok = some ⟨2, 1⟩ ∧
      (s_filled.cache "unseen").floorVer = 1 ∧
      readableAt s_filled "unseen" = some (1, "v1") := by
  have hreach_reopen : ProtocolSteps SystemState.init pr_s3 :=
    .step (.fencePromotion _)
      (.step (.openNewEpoch _ ⟨2, 1⟩)
        (.step (.recoverCacheFromPg _) (.refl pr_s3)))
  have hreach_filled : ProtocolSteps pr_s3 pr_s6 :=
    .step (.dbWrite _ "unseen" 1 "v1")
      (.step (.readerSnapshot _ "unseen")
        (.step (.conditionalFill _ prSnap pr_s5_snap) (.refl pr_s6)))
  have h_untracked : "unseen" ∉ pr_s3.trackedKeys := by simp [pr_s3_tk]
  have h_ft_none : (pr_s3.cache "unseen").floorTok = none := by simp [pr_s3_c, CacheEntry.empty]
  have h_fv_zero : (pr_s3.cache "unseen").floorVer = 0 := by simp [pr_s3_c, CacheEntry.empty]
  have h_fill : applyConditionalFill pr_s5 prSnap = (pr_s6, .ACCEPT_FILL, some "v1") := by
    simp [pr_s6, applyConditionalFill, pr_s5_meta, pr_s5_tk, pr_s5_c, CacheEntry.empty,
      prSnap, commitFill]
  have h_tk6 : "unseen" ∈ pr_s6.trackedKeys := by
    simp [pr_s6, applyConditionalFill, pr_s5_meta, pr_s5_tk, pr_s5_c, CacheEntry.empty,
      prSnap, commitFill, insertKey]
  have h_ft6 : (pr_s6.cache "unseen").floorTok = some ⟨2, 1⟩ := by
    simp [pr_s6, applyConditionalFill, pr_s5_meta, pr_s5_tk, pr_s5_c, CacheEntry.empty,
      prSnap, commitFill]
  have h_fv6 : (pr_s6.cache "unseen").floorVer = 1 := by
    simp [pr_s6, applyConditionalFill, pr_s5_meta, pr_s5_tk, pr_s5_c, CacheEntry.empty,
      prSnap, commitFill]
  have h_meta6 : pr_s6.cacheMeta = some (⟨2, 1⟩, 2, .READY) := by
    simp [pr_s6, applyConditionalFill, pr_s5_meta, pr_s5_tk, pr_s5_c, CacheEntry.empty,
      prSnap, commitFill]
  have h_inst6 : (pr_s6.cache "unseen").installed = some (⟨2, 1⟩, 1, "v1") := by
    simp [pr_s6, applyConditionalFill, pr_s5_meta, pr_s5_tk, pr_s5_c, CacheEntry.empty,
      prSnap, commitFill]
  have h_read6 : readableAt pr_s6 "unseen" = some (1, "v1") := by
    simp [readableAt, h_meta6, h_inst6]
  exact ⟨pr_s3, pr_s5, pr_s6, prSnap, hreach_reopen, hreach_filled, h_untracked, h_ft_none,
    h_fv_zero, pr_s5_snap, h_fill, h_tk6, h_ft6, h_fv6, h_read6⟩

end PgValkeyInvalidation
