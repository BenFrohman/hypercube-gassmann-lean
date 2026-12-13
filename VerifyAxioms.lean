/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import HypercubeGassmann
import HypercubeGassmann.Stage2BalancedQ4
import HypercubeGassmann.Stage3GeneralParity
import HypercubeGassmann.MinimalityBridge
import HypercubeGassmann.Semantics
import Lean

/-!
# VerifyAxioms

Enumerates every theorem declared in the modules `HypercubeGassmann` and `HypercubeGassmann.*` (including
private lemmas; compiler-generated equation, injectivity and sizeOf lemmas are skipped) and checks that each depends only on the three standard axioms
`propext`, `Classical.choice`, `Quot.sound`. Any other axiom (including
`sorryAx`) aborts with an error.

The file then prints, in Lean's own `#print axioms` format, the axiom dependencies of the
headline theorems of Stage 1, Stage 2, Stage 3, the minimality bridge and the Semantics locks.

Run with: `lake env lean VerifyAxioms.lean`
-/

open Lean Elab Command

/-- The only axioms permitted. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

#eval show CommandElabM Unit from do
  let env ← getEnv
  let ourMods := env.header.moduleNames.filter (fun m => (`HypercubeGassmann).isPrefixOf m)
  let modIdxs := ourMods.filterMap env.getModuleIdx?
  if modIdxs.isEmpty then
    throwError "no HypercubeGassmann modules found in the environment"
  let mut names : Array Name := #[]
  for (n, ci) in env.constants.map₁.toList do
    if (env.getModuleIdxFor? n).any modIdxs.contains then
      if ci matches .thmInfo _ then
        let display := (privateToUserName? n).getD n
        let last := display.getString!
        let auto := last == "inj" || last == "injEq" || last == "sizeOf_spec" ||
          last == "eq_def" || last.startsWith "eq_"
        unless display.isInternal || auto do
          names := names.push n
  names := names.qsort (fun a b => ((privateToUserName? a).getD a).toString <
    ((privateToUserName? b).getD b).toString)
  if names.isEmpty then
    throwError "no theorems found in HypercubeGassmann"
  let mut failures : Array Name := #[]
  for n in names do
    let axs ← liftCoreM (collectAxioms n)
    let display := (privateToUserName? n).getD n
    let bad := axs.filter (fun a => !allowedAxioms.contains a)
    if bad.isEmpty then
      let shown := allowedAxioms.filter (fun a => axs.contains a)
      IO.println s!"[PASS] {display} -> axioms: {shown}"
    else
      IO.println s!"[FAIL] {display} -> disallowed axioms: {bad.toList} (all: {axs.toList})"
      failures := failures.push display
  if failures.isEmpty then
    IO.println s!"[SUMMARY] {names.size} theorems audited; all depend only on propext, Classical.choice, Quot.sound"
  else
    throwError s!"[SUMMARY] {failures.size} of {names.size} theorems use disallowed axioms: {failures.toList}"

/-! ## Headline theorems in `#print axioms` format -/

-- Stage 1 (HypercubeGassmann.lean)
#print axioms HypercubeGassmann.bcds_H1_orbit_steps
#print axioms HypercubeGassmann.bcds_H1_orderOf_eq_four
#print axioms HypercubeGassmann.bcds_H1_dihedral_order_eight
#print axioms HypercubeGassmann.bcds_H1_Q2_balanced
#print axioms HypercubeGassmann.reflectedGray4_spectrum
#print axioms HypercubeGassmann.q4Cycle_eq
#print axioms HypercubeGassmann.q4Cycle_totally_balanced

-- Stage 2 (HypercubeGassmann/Stage2BalancedQ4.lean)
#print axioms HypercubeGassmann.Stage2.no_four_splice_hamiltonian
#print axioms HypercubeGassmann.Stage2.balancedCycleQ4_is_hamiltonian
#print axioms HypercubeGassmann.Stage2.balancedCycleQ4_totally_balanced
#print axioms HypercubeGassmann.Stage2.induced_even_walk_eq
#print axioms HypercubeGassmann.Stage2.induced_even_cycle

-- Stage 3 (HypercubeGassmann/Stage3GeneralParity.lean)
#print axioms HypercubeGassmann.Stage3.base_sign_Qn
#print axioms HypercubeGassmann.Stage3.hamiltonian_sign_Qn
#print axioms HypercubeGassmann.Stage3.kSpec_even
#print axioms HypercubeGassmann.Stage3.no_kSpec_splice_hamiltonian

-- Minimality bridge (HypercubeGassmann/MinimalityBridge.lean)
#print axioms HypercubeGassmann.Bridge.returnMap_splice_right
#print axioms HypercubeGassmann.Bridge.returnMap_splice_left
#print axioms HypercubeGassmann.Bridge.hamiltonian_iff_returnMap_cycle
#print axioms HypercubeGassmann.Bridge.hamiltonian_sign
#print axioms HypercubeGassmann.Bridge.sign_returnMap_base
#print axioms HypercubeGassmann.Bridge.nonBaseEdges_foldl_le
#print axioms HypercubeGassmann.Bridge.nonBaseEdges_of_totallyBalanced
#print axioms HypercubeGassmann.Bridge.hamiltonian_splice_count_odd
#print axioms HypercubeGassmann.Bridge.splice_lower_bound_Qpow
#print axioms HypercubeGassmann.Bridge.five_is_exact_minimum_Q4

-- Semantics locks (HypercubeGassmann/Semantics.lean)
#print axioms HypercubeGassmann.Semantics.paper_claim_prop_2_2_holds
#print axioms HypercubeGassmann.Semantics.paper_claim_prop_dihedral_holds
#print axioms HypercubeGassmann.Semantics.paper_claim_sec_2_1_holds
#print axioms HypercubeGassmann.Semantics.paper_claim_thm_torus_holds
#print axioms HypercubeGassmann.Semantics.paper_claim_lem_splice_sign_holds
#print axioms HypercubeGassmann.Semantics.paper_claim_thm_ham_iff_holds
#print axioms HypercubeGassmann.Semantics.paper_claim_thm_parity_holds
#print axioms HypercubeGassmann.Semantics.paper_claim_thm_five_holds
#print axioms HypercubeGassmann.Semantics.paper_claim_tab_splices_holds
#print axioms HypercubeGassmann.Semantics.paper_claim_thm_general_holds
#print axioms HypercubeGassmann.Semantics.paper_claim_tab_general_holds
