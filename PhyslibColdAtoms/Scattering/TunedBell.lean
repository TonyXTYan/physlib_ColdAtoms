/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.ShortRun
import PhyslibColdAtoms.Scattering.YoungBounds

/-!
# From tuned inequalities to the moving-pair experiment

## Overview

Each choice of the four positive parameters gives weight estimates
for the same laboratory filters and a score estimate for the same
four pulse settings. For the second moment one may use either the
bound from the full scan or the one valid for all correlations.
The resulting test counts every incident pair, including rejections
and detector misses.

## Key results

* `StripDesign.Tuned.budget` applies the chosen coefficients to a
  single total momentum sector.
* `StripDesign.Tuned.scores` gives the two score bounds at a common fraction.
* `StripDesign.Tuned.run` gives joint admission, a CHSH excess and
  bounds on both testing errors for the mixed source.

## Hypotheses

One distinguishable pair per trial, unit masses and sphere radius,
ℏ = 1, a relative input within 10⁻⁹ in L² of the specified shell and
a setting-independent law in the allowed momentum box. The two
coherent filters and both calibrated pulses are fixed in advance.
Square pulses act on the full ladders without further interactions
or emission. Detection is independently 85% efficient. Select the
count and multiplier before sampling. Both hypotheses use independent
identically distributed trials with independent uniform settings.
The null is a local hidden-variable model.
-/

namespace PhyslibColdAtoms.Scattering.StripDesign.Tuned

open MeasureTheory BellLaw
noncomputable section

variable {D : StripDesign} {J : D.Allowance} (E : Tuned D J)

private lemma fraction_nonneg : 0 ≤ E.fraction := by
  have ht := E.T_pos
  have hu := D.share_pos
  unfold fraction
  positivity

/-- The chosen parameters control the joint fraction, squared discrepancy
and one-sided weight for each allowed half total momentum. -/
theorem budget {s : Space3} (hs : D.Allowed s) {g : SquareIntegrable}
    (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) :
    D.selection.Budget s (sphereMeasurement D.time g) E.fraction E.δ E.ρ := by
  obtain ⟨a, ha, h₁⟩ := E.weight
  obtain ⟨b, hb, h₂⟩ := E.mismatch
  obtain ⟨c, hc, h₃⟩ := E.solo
  obtain ⟨hw, hd, hr⟩ := D.weights_of_allowance J hs hg ha hb hc
  obtain ⟨hx, hn⟩ := D.full_weight hg
  have hv : 0 ≤ volume.real D.selection.labels := measureReal_nonneg
  have ht := (mul_le_mul_of_nonneg_right h₁ hv).trans hw
  refine ⟨hx, ?_, ?_, ?_⟩
  · refine (mul_le_mul_of_nonneg_left hn E.fraction_nonneg).trans (le_trans (le_of_eq ?_) ht)
    rw [fraction, D.volume_share]
    ring
  · refine hd.trans ((mul_le_mul_of_nonneg_right h₂ hv).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ht E.defect
  · refine hr.trans ((mul_le_mul_of_nonneg_right h₃ hv).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ht E.single

-- The product test uses the seen fraction f. Its count condition only
-- needs the smaller joint admission floor.
private lemma power {Q L : BellLaw} (hl : L.IsLocal) {f : ℝ} (hf : E.fraction ≤ f)
    (hz : 2 + E.z * f ≤ Q.chsh)
    (hc : 1 - 4 * (E.v + E.z / 8) * f ≤ clickProduct (Q.cell true true))
    {n : ℕ} (hn : 1536 * E.v ≤ (n : ℝ) * E.fraction * E.z ^ 2) :
    L.ControlsErrors Q (productReject E.bet n) := by
  have hv : 0 < E.v := by linarith only [E.moment_le]
  have hpos : 0 < E.z := by
    by_contra! h
    rw [le_antisymm h E.margin] at hn
    linarith only [hn, hv]
  have hb : 0 < E.bet := div_pos hpos (by positivity)
  have hu : E.bet < 1 := by
    rw [bet, div_lt_iff₀ (by positivity)]
    linarith only [E.z_le, E.moment_le]
  have he : 4 * (E.v + E.z / 8) / 4 - E.z / 8 = E.v := by ring
  refine product_errors_of_fourth Q L hl hb hu (E.fraction_nonneg.trans hf) hz hc ?_ ?_
  · rw [he, bet]
    exact le_of_eq (by field_simp)
  · rw [he]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf hv.le)
      (by positivity : 0 ≤ (n : ℝ) * E.bet ^ 2))
    unfold bet
    field_simp
    linarith only [hn]

/-- Joint admission and the two score inequalities for a tuned
geometry. They apply before choosing a statistical test. -/
theorem scores (ν : Measure Space3) [IsProbabilityMeasure ν] (p q : KickSetting 0)
    (hs : ∀ᵐ s ∂ν, D.Allowed s) {g : SquareIntegrable}
    (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) :
    let Q := D.presetLaw ν p q hs hg
    let u := D.selection.fraction (sphereMeasurement D.time g) ν
    E.fraction ≤ D.jointFraction ν (sphereMeasurement D.time g) ∧
      2 + E.fraction * E.z ≤ Q.chsh ∧ E.fraction ≤ u ∧ 2 + E.z * u ≤ Q.chsh ∧
      1 - 4 * (E.v + E.z / 8) * u ≤ clickProduct (Q.cell true true) := by
  let x := sphereMeasurement D.time g
  have ho := hs.mono fun _ h => D.overlap h
  have H := hs.mono fun _ h => E.budget h hg
  obtain ⟨τ, hτ, hscan⟩ := E.scan
  obtain ⟨hf, hz⟩ := D.selection.mixed_scan_margin p q x ν ho H hτ E.margin hscan
  let Q := D.presetLaw ν p q hs hg
  change 2 + E.z * D.selection.fraction x ν ≤ Q.chsh at hz
  refine ⟨D.joint_of_budget ν hs H, ?_, hf, hz, ?_⟩
  · rw [mul_comm E.fraction]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hf E.margin)).trans hz
  · change 1 - 4 * (E.v + E.z / 8) * D.selection.fraction x ν ≤
      clickProduct (D.selection.mixedTable x (p.scan (Real.pi / 2))
        (q.scan (5 * Real.pi / 4)) ν)
    rcases min_le_iff.mp E.moment with hu | hu
    · have hr : 1.7 ≤ 4 * (E.v + E.z / 8) := by linarith only [hu]
      refine le_trans ?_ (D.selection.mixed_correlation_lower (p.scan (Real.pi / 2))
        (q.scan (5 * Real.pi / 4)) x ν ho (D.full_weight hg).1)
      exact sub_le_sub_left (mul_le_mul_of_nonneg_right hr (E.fraction_nonneg.trans hf)) 1
    · exact D.selection.mixed_fourth p q x ν ho H
        (by linarith only [hu]) (by linarith only [hu, E.defect])

/-- Whenever the count condition holds, the same experiment achieves
the joint admission floor and CHSH excess and controls both errors
of the fixed-count product test. -/
theorem run (ν : Measure Space3) [IsProbabilityMeasure ν] (p q : KickSetting 0)
    (hs : ∀ᵐ s ∂ν, D.Allowed s) {g : SquareIntegrable}
    (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) (L : BellLaw) (hl : L.IsLocal)
    {n : ℕ} (hn : 1536 * E.v ≤ (n : ℝ) * E.fraction * E.z ^ 2) :
    let Q := D.presetLaw ν p q hs hg
    E.fraction ≤ D.jointFraction ν (sphereMeasurement D.time g) ∧
      2 + E.fraction * E.z ≤ Q.chsh ∧ L.ControlsErrors Q (productReject E.bet n) := by
  obtain ⟨hj, he, hf, hz, hc⟩ := E.scores ν p q hs hg
  exact ⟨hj, he, E.power hl hf hz hc hn⟩

end

end PhyslibColdAtoms.Scattering.StripDesign.Tuned
