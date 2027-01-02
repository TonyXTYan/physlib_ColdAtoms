/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.BoostAverage

/-!
# Bell violation with a distribution of total momenta

## Overview

The source chooses a sector of total momentum 2s. Each station sees
only its own atom. The bounds use the fraction seen by either filter,
so the same estimates control the mean violation and the frequency of
unequal scores. The zero-spread law recovers the original experiment.

## Key results

* `KickSelection.mixed_zero` recovers every cell at zero spread.
* `KickSelection.movingCentral` gives S > 2 + 7.4 × 10⁻¹⁵ for a single
  strip throughout the original flight interval.
* `KickSelection.movingStrips` gives S > 2 + 8.5 × 10⁻¹² at time 10⁹
  with all 901 strips, including every rejected and one-sided trial.

## Hypotheses

A setting-independent probability law of half total momentum supported
in the sheared box of `SmallBoost`. Each sector has the same correlated
relative input to within a common preparation error of 10⁻⁹ in L².
One distinguishable pair of unit masses, ℏ = 1 and a unit hard sphere.
The coherent filters precede independent calibrated square pulses.
After the flight there is no further interaction or spontaneous emission.
Independent detection on each arm is 85% efficient.
-/

namespace PhyslibColdAtoms.Scattering.KickSelection

open MeasureTheory PhyslibQuantumMechanics.Bell
noncomputable section

variable (S : KickSelection) (x : SquareIntegrable) (ν : Measure Space3)

/-- Exactly the stationary detector law when the source puts all
its mass at zero total momentum. -/
theorem mixed_zero {α β : ℝ} (a : KickSetting α) (b : KickSetting β) :
    S.mixedTable x a b (Measure.dirac 0) = S.table a b x := by
  funext i j
  rw [mixedTable, integral_dirac, boost_zero]

/-- Probability of admission on at least one side before detection. -/
def fraction : ℝ := ∫ s, S.seen s x / ‖x‖ ^ 2 ∂ν

variable [IsProbabilityMeasure ν]

/-- The sector admission fraction has a well-defined average. -/
lemma integrable_seen_fraction (ho : ∀ᵐ s ∂ν, S.Overlap s) (hx : 0 < ‖x‖ ^ 2) :
    Integrable (fun s => S.seen s x / ‖x‖ ^ 2) ν := by
  have hm : Measurable (fun s => (‖x‖ ^ 2 - S.unseen s x) / ‖x‖ ^ 2) :=
    (measurable_const.sub (S.measurable_unseen x)).div_const _
  refine (integrable_const (μ := ν) (1 : ℝ)).mono' (hm.aestronglyMeasurable.congr ?_) ?_
  · filter_upwards [ho] with s hs
    rw [sub_eq_of_eq_add (S.partition s x hs).symm]
  · filter_upwards [ho] with s hs
    have hn : 0 ≤ S.seen s x := by
      rw [seen_eq]
      exact integral_nonneg fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
    rw [Real.norm_of_nonneg (div_nonneg hn hx.le), div_le_iff₀ hx]
    linarith only [S.partition s x hs, S.unseen_nonneg s x]

variable (hs : ∀ᵐ s ∂ν, SmallBoost s)
  (a : KickSetting 0) (b : KickSetting (Real.pi / 2))
  (c : KickSetting (3 * Real.pi / 4)) (d : KickSetting (5 * Real.pi / 4))

/-- A uniform bound per unit of weight seen on either arm survives
averaging without measuring the sector or adapting the pulse settings. -/
theorem mixed_excess (ho : ∀ᵐ s ∂ν, S.Overlap s) (hx : 0 < ‖x‖ ^ 2) {p z : ℝ}
    (h : ∀ᵐ s ∂ν, p ≤ S.seen s x / ‖x‖ ^ 2 ∧
      2 + z * (S.seen s x / ‖x‖ ^ 2) ≤ S.boostCHSH s x a b c d) :
    p ≤ S.fraction x ν ∧ 2 + z * S.fraction x ν ≤ S.mixedCHSH x ν a b c d := by
  have hi := S.integrable_seen_fraction x ν ho hx
  constructor
  · have hp := integral_mono_ae (integrable_const p) hi (h.mono fun _ v => v.1)
    rw [integral_const, probReal_univ, one_smul] at hp
    exact hp
  · have hv := integral_mono_ae ((integrable_const (2 : ℝ)).add (hi.const_mul z))
      (S.integrable_boostCHSH x ν ho hx a b c d) (h.mono fun _ v => v.2)
    simp only [Pi.add_apply] at hv
    rw [integral_add (integrable_const _) (hi.const_mul z), integral_const_mul,
      integral_const, probReal_univ, one_smul] at hv
    rw [S.mixed_chsh x ν ho hx a b c d]
    exact hv

variable {g : SquareIntegrable} {t : ℝ}
include hs

/-- The single-strip admission probability and excess per seen pair. -/
theorem central_mixed_excess (ht : 100000000 ≤ t) (hu : t ≤ 1000000000)
    (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) :
    let y := sphereMeasurement t g
    (303 / 10 ^ 15 : ℝ) ≤ central.fraction y ν ∧
    2 + 0.0246 * central.fraction y ν ≤ central.mixedCHSH y ν a b c d := by
  have hh : SmallBoost 0 := by constructor <;> norm_num
  exact central.mixed_excess _ ν a b c d (hs.mono fun _ h => central_overlap h)
    (central_budget hh ht hu hg).positive (hs.mono fun _ h => central_excess a b c d h ht hu hg)

/-- The 901-strip admission probability and excess per seen pair. -/
theorem strips_mixed_excess (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) :
    let y := sphereMeasurement 1000000000 g
    (276 / 10 ^ 12 : ℝ) ≤ strips.fraction y ν ∧
    2 + 0.031 * strips.fraction y ν ≤ strips.mixedCHSH y ν a b c d := by
  have hh : SmallBoost 0 := by constructor <;> norm_num
  exact strips.mixed_excess _ ν a b c d (hs.mono fun _ h => strips_overlap h)
    (strips_budget hh hg).positive (hs.mono fun _ h => strips_excess a b c d h hg)

/-- One strip at any fixed flight time in the closed interval. -/
theorem movingCentral (ht : 100000000 ≤ t) (hu : t ≤ 1000000000)
    (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) :
    2 + 74 / 10 ^ 16 < central.mixedCHSH (sphereMeasurement t g) ν a b c d := by
  obtain ⟨hp, hv⟩ := central_mixed_excess ν hs a b c d ht hu hg
  linarith only [hp, hv]

/-- The 901-strip design at time 10⁹ accounts for one-sided
rejection and never conditions the score on acceptance. -/
theorem movingStrips (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) :
    2 + 85 / 10 ^ 13 < strips.mixedCHSH (sphereMeasurement 1000000000 g) ν a b c d := by
  obtain ⟨hp, hv⟩ := strips_mixed_excess ν hs a b c d hg
  linarith only [hp, hv]

end

end PhyslibColdAtoms.Scattering.KickSelection
