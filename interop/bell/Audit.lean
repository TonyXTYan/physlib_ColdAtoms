/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibBellTests
import Lean.Util.CollectAxioms

/-!
Check every public declaration in the integration project and in the
parts of each physics library it imports. Missing groups fail the check.
-/

open Lean Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let roots : List Name := [`PhyslibQuantumMechanics, `PhyslibQuantumOptics,
    `PhysLibRelativity, `PhyslibColdAtoms, `PhyslibBellTests]
  for root in roots do
    let mut total : Nat := 0
    let mut extra : Nat := 0
    for i in [:env.header.moduleNames.size] do
      unless root.isPrefixOf env.header.moduleNames[i]! do continue
      for c in env.header.moduleData[i]!.constNames do
        if c.isInternal then continue
        total := total + 1
        let axs ← liftCoreM <| collectAxioms c
        let other := axs.filter (fun a => !allowed.contains a)
        unless other.isEmpty do
          extra := extra + 1
          logError m!"{c} uses {other}"
    if total == 0 then logError m!"No declarations found for {root}"
    logInfo m!"{root} checked {total} declarations; standard axioms only: {extra == 0 && total != 0}"
