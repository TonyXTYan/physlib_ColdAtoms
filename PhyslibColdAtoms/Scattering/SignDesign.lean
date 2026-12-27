/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.BellSignBudget
import PhyslibColdAtoms.Scattering.RapidAllowance
import PhyslibColdAtoms.Scattering.TunedBell

/-!
# A common sign test for the strip designs

## Overview

The geometry supplies three numbers. The joint admission floor f,
excess coefficient z and disagreement coefficient v enter the two
inequalities in the sign-test budget. The same two counts determine
the decision for all designs. No fitted probability or multiplier
enters the data analysis.

## Key results

* `StripDesign.Tuned.sign_run` gives the joint admission, excess and
  error bounds for tuned estimates with any proved flight allowance.
* `StripDesign.MeetsSignBudget` covers the long, short and two tuned
  estimates of the score and the fourth correlation.
* `StripDesign.sign_test` applies the same fixed-count test in all
  four cases.

## Hypotheses

Use one distinguishable pair per trial, unit masses and sphere radius,
ℏ = 1, the specified correlated relative input within 10⁻⁹ in L² of
the shell and a setting-independent source in the allowed box. The
fixed coherent filters and two calibrated square pulses act on the
full ladders without further interactions or emission. Each detector
has independent efficiency 85%. Misses and rejections score +1. Choose
one design and count in advance. Use independent identically distributed
pairs with independent uniform settings and a local hidden-variable null.
-/

namespace PhyslibColdAtoms.Scattering.StripDesign

open MeasureTheory BellLaw
noncomputable section

/-- Use the sign test with any tuned allowance. The CHSH bound uses
the same joint fraction as the corresponding product-test estimate. -/
theorem Tuned.sign_run {D : StripDesign} {J : D.Allowance} (E : Tuned D J)
    (ν : Measure Space3) [IsProbabilityMeasure ν] (p q : KickSetting 0)
    (hs : ∀ᵐ s ∂ν, D.Allowed s) {g : SquareIntegrable}
    (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) (L : BellLaw) (hl : L.IsLocal)
    {n : ℕ} (hn : SignBudget n E.fraction E.z E.v) :
    let Q := D.presetLaw ν p q hs hg
    E.fraction ≤ D.jointFraction ν (sphereMeasurement D.time g) ∧
      2 + E.fraction * E.z ≤ Q.chsh ∧ L.ControlsErrors Q (signReject n) := by
  obtain ⟨hj, he, hf, hz, hc⟩ := E.scores ν p q hs hg
  exact ⟨hj, he, sign_errors_of_fourth _ L hl hf E.margin
    (by linarith only [E.moment_le]) hz hc hn⟩

/-- The sign-test count condition for any of four estimates. The
first tuned case uses the default inverse-cubic squared flight error
and the last uses the sharper inverse seventh power. -/
def MeetsSignBudget (D : StripDesign) (n : ℕ) : Prop :=
  (D.Eligible ∧ SignBudget n D.admission (margin D.width) (moment D.width)) ∨
  (D.Ready ∧ SignBudget n D.shortFloor D.shortMargin 0.371) ∨
  (∃ E : Tuned D, SignBudget n E.fraction E.z E.v) ∨
  (∃ E : Tuned D D.rapid, SignBudget n E.fraction E.z E.v)

/-- Any of the four analytic estimates suffices for a 5% bound on
each error with the same decision rule on the original records. -/
theorem sign_test (D : StripDesign) (ν : Measure Space3) [IsProbabilityMeasure ν]
    (p q : KickSetting 0) (hs : ∀ᵐ s ∂ν, D.Allowed s) {g : SquareIntegrable}
    (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) (L : BellLaw) (hl : L.IsLocal)
    {n : ℕ} (hn : D.MeetsSignBudget n) :
    L.ControlsErrors (D.presetLaw ν p q hs hg) (signReject n) := by
  rcases hn with ⟨he, h⟩ | ⟨hr, h⟩ | ⟨E, h⟩ | ⟨E, h⟩
  · rw [D.presetLaw_eq ν p q hs hg he]
    obtain ⟨hf, hz, hc⟩ := D.long_scores ν p q he hs hg
    exact sign_errors_of_fourth _ L hl hf (margin_pos D.positive.le D.narrow).le
      (moment_pos D.positive.le) hz hc h
  · obtain ⟨hf, hz, hc⟩ :=
      D.short_scores ν p q hs hg hr.cost hr.positive.le le_rfl hr.fourth
    exact sign_errors_of_fourth _ L hl hf hr.positive.le (by norm_num) hz hc h
  · exact (E.sign_run ν p q hs hg L hl h).2.2
  · exact (E.sign_run ν p q hs hg L hl h).2.2

end
end PhyslibColdAtoms.Scattering.StripDesign
