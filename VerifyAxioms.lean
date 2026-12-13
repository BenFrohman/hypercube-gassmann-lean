/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import HypercubeGassmann
import HypercubeGassmann.Stage2BalancedQ4
import HypercubeGassmann.Stage3GeneralParity
import Lean

/-!
# VerifyAxioms

Enumerates every theorem declared in the modules `HypercubeGassmann` and `HypercubeGassmann.*` (including
private lemmas; compiler-generated equation, injectivity and sizeOf lemmas are skipped) and checks that each depends only on the three standard axioms
`propext`, `Classical.choice`, `Quot.sound`. Any other axiom (including
`sorryAx`) aborts with an error.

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
