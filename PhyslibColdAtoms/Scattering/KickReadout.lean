/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.KickDistribution
import PhyslibColdAtoms.Scattering.KickEnergy
import PhyslibColdAtoms.Scattering.KickLimit
import PhyslibColdAtoms.Scattering.TranslatedWeight
import PhyslibColdAtoms.Scattering.LadderScore

/-!
# A calibrated pulse over a continuum of momenta

## Overview

The same square pulse acts on every ladder in the admitted region.
Its strength and phase are constant. The diagonal frequencies vary
with the input momentum. Convergence of finite ladder evolutions gives
measurable transition amplitudes for the infinite ladder.

## Key results

* `KickSetting.frequencies` relates both local ladders to the physical
  momenta at every rung.
* `integrable_kickCounts` justifies integrating each outcome of the
  detector law. A pointwise identity alone would not ensure this.
* `kickCounts_score` relates the detector counts to the local score.

## Hypotheses

Total momentum zero, equal masses one and ℏ = 1. The independent
lattice Hamiltonians apply once the collision measurement state has
been prepared. No further interaction between the atoms is included.
A pulse lasts 25π in ladder units or 1600π in the collision time units.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory PhyslibQuantumMechanics.Bragg PhyslibQuantumMechanics.Bell
noncomputable section

/-- One pulse, fixed across the window, with intended phase `θ`.
The strength is expressed in the scaled ladder units. -/
structure KickSetting (θ : ℝ) where
  drive : ℝ
  phase : ℝ
  calibration : |drive - 1 / 50| + 1 / 50 * |phase - θ| ≤ 0.0001

namespace KickSetting

variable {θ : ℝ}

/-- Nominal settings meet the calibration requirements for every target phase. -/
def nominal (θ : ℝ) : KickSetting θ := ⟨1/50, θ, by norm_num⟩

/-- Extend the frequency parameter by zero outside the admitted region.
Only its value inside the window contributes to the integrals. -/
def offset (k : Space3) : ℝ := kickWindow.indicator (fun k => -kickDetuning k / 4) k

private lemma offset_bound (k : Space3) : |offset k| ≤ 1 / 40000 := by
  by_cases hk : k ∈ kickWindow
  · rw [offset, Set.indicator_of_mem hk, abs_div, abs_neg]
    norm_num
    linarith [kickDetuning_le hk]
  · rw [offset, Set.indicator_of_notMem hk]
    norm_num

/-- Full ladder pulse for the two inputs labelled by `k`. -/
def pulse (a : KickSetting θ) (k : Space3) : CertifiedPulse θ :=
  CertifiedPulse.lattice (offset_bound k) a.calibration

/-- The two opposite kicks give identical shifted kinetic frequencies.
The factor 64 converts the physical frequencies to the units of the pulse. -/
theorem frequencies (a : KickSetting θ) {k : Space3} (hk : k ∈ kickWindow) (n : ℤ) :
    (a.pulse k).freq n =
      64 * (‖k + (n : ℝ) • kickQ‖ ^ 2 / 2 - (‖k‖ ^ 2 + ‖k + kickQ‖ ^ 2) / 4) ∧
    (a.pulse k).freq n =
      64 * (‖-k + (n : ℝ) • (-kickQ)‖ ^ 2 / 2 - (‖-k‖ ^ 2 + ‖-k + -kickQ‖ ^ 2) / 4) := by
  rw [kick_energy, kick_energy_neg]
  have ho : offset k = -kickDetuning k / 4 := Set.indicator_of_mem hk _
  change braggFreq 1 (1/2) 2 (offset k) n = _ ∧ braggFreq 1 (1/2) 2 (offset k) n = _
  rw [ho]
  exact ⟨rfl, rfl⟩

/-- The amplitude at the negative port is measurable in the momentum label. -/
theorem measurable_negative (a : KickSetting θ) (j : Fin 2) :
    Measurable (fun k => (a.pulse k).negative j) := by
  have hm : Measurable offset :=
    ((continuous_kickDetuning.neg.div_const 4).measurable.indicator measurableSet_kickWindow)
  refine measurable_port (ω := fun k => braggFreq 1 (1/2) 2 (offset k))
    (Ω := a.drive) (φ := a.phase) (ψ := fun k => (a.pulse k).path j) ?_
    (fun k => ((a.pulse k).path_spec j).1) j (fun k => ((a.pulse k).path_spec j).2)
  intro n
  unfold braggFreq
  fun_prop

end KickSetting

variable {α β : ℝ} (a : KickSetting α) (b : KickSetting β) (x : SquareIntegrable)

/-- Nine joint weights at a given momentum label, before integration. -/
def kickCounts (k : Space3) : Click → Click → ℝ :=
  kickClicks (a.pulse k) (b.pulse k) (x k) (x (k + kickQ))

/-- The integrand of the measured correlation with all detector outcomes. -/
theorem kickCounts_score (k : Space3) :
    clickProduct (kickCounts a b x k) =
      ladderScore (a.pulse k) (b.pulse k) (x k) (x (k + kickQ)) :=
  clickProduct_kickClicks _ _ _ _

private lemma measurable_outcome (i j : Fin 2) :
    AEStronglyMeasurable (fun k => BraggPair.outcome (a.pulse k) (b.pulse k)
      (x k) (x (k + kickQ)) i j) volume := by
  have hu := (Lp.memLp x).aestronglyMeasurable
  have hw : AEStronglyMeasurable (fun k => x (k + kickQ)) volume :=
    ((Lp.memLp x).comp_measurePreserving (measurePreserving_add_right volume kickQ)).aestronglyMeasurable
  have ha (i : Fin 2) := (a.measurable_negative i).aestronglyMeasurable (μ := volume)
  have hb (i : Fin 2) := (b.measurable_negative i).aestronglyMeasurable (μ := volume)
  have hT := (hu.norm.pow 2).add (hw.norm.pow 2)
  have hA := hT.sub ((((hu.mul (ha 0)).norm.pow 2).add
    ((hw.mul (ha 1)).norm.pow 2)).const_mul (2 : ℝ))
  have hB := hT.sub ((((hu.mul (hb 0)).norm.pow 2).add
    ((hw.mul (hb 1)).norm.pow 2)).const_mul (2 : ℝ))
  have hC := ((hA.add hB).sub hT).add
    (((((hu.mul (ha 0)).mul (hb 0)).add ((hw.mul (ha 1)).mul (hb 1))).norm.pow 2).const_mul (4 : ℝ))
  unfold BraggPair.outcome
  dsimp only
  split_ifs
  · exact ((hT.add hA).add (hB.add hC)).div₀ (aestronglyMeasurable_const (b := (4 : ℝ)))
  · exact ((hT.add hA).sub (hB.add hC)).div₀ (aestronglyMeasurable_const (b := (4 : ℝ)))
  · exact ((hT.sub hA).add (hB.sub hC)).div₀ (aestronglyMeasurable_const (b := (4 : ℝ)))
  · exact ((hT.sub hA).sub (hB.sub hC)).div₀ (aestronglyMeasurable_const (b := (4 : ℝ)))

private lemma measurable_loss (P : Space3 → Fin 2 → Fin 2 → ℝ)
    (h : ∀ i j, AEStronglyMeasurable (fun k => P k i j) volume) (i j : Click) :
    AEStronglyMeasurable (fun k => lossyProb (17/20) (17/20) (P k) i j) volume := by
  cases i <;> cases j <;> simp only [lossyProb, Fin.sum_univ_two]
  · exact (((h 0 0).add (h 0 1)).add ((h 1 0).add (h 1 1))).const_mul _
  · exact ((h 0 _).add (h 1 _)).const_mul _
  · exact ((h _ 0).add (h _ 1)).const_mul _
  · exact (h _ _).const_mul _

/-- The incident weight dominates each cell, including the undetected outcomes. -/
theorem integrable_kickCounts (i j : Click) :
    Integrable (fun k => kickCounts a b x k i j) := by
  refine (integrable_kickInput x).mono' ?_ (ae_of_all _ fun k => ?_)
  · exact measurable_loss (fun k => BraggPair.outcome (a.pulse k) (b.pulse k)
      (x k) (x (k + kickQ))) (measurable_outcome a b x) i j
  · obtain ⟨hn, he⟩ := kickClicks_law (a.pulse k) (b.pulse k) (x k) (x (k + kickQ))
    rw [kickCounts, Real.norm_of_nonneg (hn i j), kickInput, ← he]
    exact (Finset.single_le_sum (f := fun j => kickClicks (a.pulse k) (b.pulse k)
      (x k) (x (k + kickQ)) i j) (fun j _ => hn i j) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => hn i j) (Finset.mem_univ i))

end

end PhyslibColdAtoms.Scattering
