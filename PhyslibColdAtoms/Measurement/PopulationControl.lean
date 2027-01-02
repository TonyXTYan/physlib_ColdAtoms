/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Measurement.PopulationLaw

/-!
# A spurious violation from selecting local atom counts

## Overview

Alice receives one or two atoms with equal probability. Bob always
receives one. A second independent fair bit sets their common output
sign. Bob reverses it on his second setting if the source sent two atoms
to Alice. The source fixes both local response plans before the settings.

Alice then keeps just the one-atom trials on her first setting and just
the two-atom trials on her second. Each setting pair has retention one
half. Every output marginal after selection is fair.

## Key results

* `before_local` proves locality if either filter is fixed in advance.
* `after_eq` gives the Popescu–Rohrlich table if Alice switches the
  filter according to her setting.
* `failure` contrasts the local unfiltered source with the selected
  score of four. Equal retention and no signalling both miss the bias.
-/

namespace PhyslibColdAtoms.PopulationBell.Selection

open PhyslibQuantumMechanics Fine

noncomputable section

/-- The first bit determines Alice's count. The second flips both outputs. -/
def source : Source (Bool × Bool) where
  left i := if i.1 then 2 else 1
  right _ := 1
  weight _ := 1 / 4
  nonneg _ := by norm_num
  total := by norm_num [Fintype.sum_prod_type]

/-- Bob's second answer can depend on a shared source bit. Neither
answer uses the remote setting. -/
def plan (i : Bool × Bool) : Plan := ((i.2, i.2), (i.2, i.2 ^^ i.1))

private theorem local_plan (i : Bool × Bool) :
    deterministic (plan i) ∈ localPolytope :=
  subset_convexHull ℝ _ ⟨plan i, rfl⟩

/-- A local population filter at Alice. -/
def keep (t : Bool) (n _m : ℕ) : Bool := n == (if t then 2 else 1)

theorem retention (t : Bool) : source.mass (keep t) = 1 / 2 := by
  cases t <;> norm_num [Source.mass, source, Fintype.sum_prod_type, keep]

/-- Apply the same filter at all four setting pairs. -/
def before (t : Bool) : Table :=
  (source.herald (keep t) (by rw [retention]; norm_num)).mix (deterministic ∘ plan)

theorem before_local (t : Bool) : before t ∈ localPolytope :=
  source.herald_local (keep t) _ fun i _ => local_plan i

/-- Postselection replaces the filter when Alice changes setting. -/
def after : Table := fun x y => before x x y

theorem after_eq : after = pr := by
  funext x y a b
  rw [after, before, Source.herald_mix, retention]
  cases x <;> cases y <;> cases a <;> cases b <;>
    norm_num [Fintype.sum_prod_type, source, keep, plan, deterministic, answer,
      pr, isotropic, CHSH.win]

theorem failure :
    source.mix (deterministic ∘ plan) ∈ localPolytope ∧
    Valid after ∧ NoSignalling after ∧ score after false false = 4 ∧ ¬ HasJoint after := by
  rw [after_eq]
  exact ⟨source.local_of_local (fun i _ => local_plan i), pr_separation⟩

end
end PhyslibColdAtoms.PopulationBell.Selection
