/-
  PgValkeyInvalidation.AxiomCheck
  Prints `#print axioms` for every theorem and fails elaboration (`exit ≠ 0`)
  if any theorem is missing, uses `sorryAx`, or uses any axiom outside
  `{propext, Quot.sound, Classical.choice}`.
-/
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import PgValkeyInvalidation.Proofs
import PgValkeyInvalidation.NegativeFixtures

namespace PgValkeyInvalidation.AxiomCheck

open Lean Lean.Elab.Command

private def allowedAxioms : Array Name :=
  #[``propext, ``Quot.sound, ``Classical.choice]

private def checkedTheorems : List Name :=
  [ ``PgValkeyInvalidation.naive_allows_stale_late_fill
  , ``PgValkeyInvalidation.init_consistent
  , ``PgValkeyInvalidation.boot_consistent
  , ``PgValkeyInvalidation.protocol_step_preserves_safety
  , ``PgValkeyInvalidation.protocol_preserves_safety
  , ``PgValkeyInvalidation.reachable_consistent
  , ``PgValkeyInvalidation.readable_respects_watermark_and_auth
  , ``PgValkeyInvalidation.residual_old_token_unreadable
  , ``PgValkeyInvalidation.stale_late_fill_impossible
  , ``PgValkeyInvalidation.stale_fill_blocked_after_wipe_recovery
  , ``PgValkeyInvalidation.stale_fill_blocked_after_fence_promotion_with_residual
  , ``PgValkeyInvalidation.quiescent_drain_matches_db
  , ``PgValkeyInvalidation.quiescent_drain_inherited_v2_no_post_writes
  , ``PgValkeyInvalidation.fresh_fill_reachable
  , ``PgValkeyInvalidation.eviction_preserves_floor_and_safety
  , ``PgValkeyInvalidation.first_fill_sets_floor_to_snap_ver
  , ``PgValkeyInvalidation.post_reopen_first_fill_sets_floor
  , ``PgValkeyInvalidation.negative_floor_loss_breaks_safety
  , ``PgValkeyInvalidation.negative_token_reuse_breaks_safety
  , ``PgValkeyInvalidation.negative_unfenced_promotion_breaks_safety
  , ``PgValkeyInvalidation.negative_unbumped_wipe_reopen_breaks_safety
  ]

private def projectModules : Array Name :=
  #[ `PgValkeyInvalidation.Spec
   , `PgValkeyInvalidation.Protocol
   , `PgValkeyInvalidation.Proofs
   , `PgValkeyInvalidation.NegativeFixtures
   ]

private def checkDeclAxioms (decl : Name) : CommandElabM Unit := do
  let env ← getEnv
  if !env.contains decl then
    throwError s!"Missing required declaration: {decl}"
  let axioms ← collectAxioms decl
  for ax in axioms do
    if ax == ``sorryAx then
      throwError s!"Declaration {decl} depends on sorryAx!"
    if !allowedAxioms.contains ax then
      throwError s!"Declaration {decl} uses disallowed axiom {ax}!"

#eval show CommandElabM Unit from do
  let env ← getEnv
  for thm in checkedTheorems do
    checkDeclAxioms thm
  let mut checkedModDecls : Nat := 0
  for modName in projectModules do
    let some idx := env.getModuleIdx? modName
      | throwError s!"Missing project module: {modName}"
    let some data := env.header.moduleData[idx.toNat]?
      | throwError s!"Missing module data for {modName}"
    for cname in data.constNames do
      if env.contains cname then
        checkDeclAxioms cname
        checkedModDecls := checkedModDecls + 1
  IO.println s!"AXIOM_ALLOWLIST_VERIFIED ({checkedTheorems.length} required theorems, {checkedModDecls} module decls <= [propext, Quot.sound, Classical.choice], 0 sorry)"

end PgValkeyInvalidation.AxiomCheck

#print axioms PgValkeyInvalidation.naive_allows_stale_late_fill
#print axioms PgValkeyInvalidation.init_consistent
#print axioms PgValkeyInvalidation.boot_consistent
#print axioms PgValkeyInvalidation.protocol_step_preserves_safety
#print axioms PgValkeyInvalidation.protocol_preserves_safety
#print axioms PgValkeyInvalidation.reachable_consistent
#print axioms PgValkeyInvalidation.readable_respects_watermark_and_auth
#print axioms PgValkeyInvalidation.residual_old_token_unreadable
#print axioms PgValkeyInvalidation.stale_late_fill_impossible
#print axioms PgValkeyInvalidation.stale_fill_blocked_after_wipe_recovery
#print axioms PgValkeyInvalidation.stale_fill_blocked_after_fence_promotion_with_residual
#print axioms PgValkeyInvalidation.quiescent_drain_matches_db
#print axioms PgValkeyInvalidation.quiescent_drain_inherited_v2_no_post_writes
#print axioms PgValkeyInvalidation.fresh_fill_reachable
#print axioms PgValkeyInvalidation.eviction_preserves_floor_and_safety
#print axioms PgValkeyInvalidation.first_fill_sets_floor_to_snap_ver
#print axioms PgValkeyInvalidation.post_reopen_first_fill_sets_floor
#print axioms PgValkeyInvalidation.negative_floor_loss_breaks_safety
#print axioms PgValkeyInvalidation.negative_token_reuse_breaks_safety
#print axioms PgValkeyInvalidation.negative_unfenced_promotion_breaks_safety
#print axioms PgValkeyInvalidation.negative_unbumped_wipe_reopen_breaks_safety
