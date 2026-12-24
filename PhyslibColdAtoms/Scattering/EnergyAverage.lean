/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.WeakWave
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-!
# Many energies at late times

## Overview

The Riemann-Lebesgue lemma for energies: the phases `e^{-ic|K|²t}` of the kinetic energies average any
integrable function of the wave vector to zero at late times, and at early ones.

## Key results

* `tendsto_integral_energy` : `∫ F(K) e^{-ic|K|²t} dK → 0` as `|t| → ∞`.

## Hypotheses

Only that `F` is integrable.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter FourierTransform
open scoped Topology

/-- The phase of the kinetic energy `ħc|K|²` after the time `t`. -/
noncomputable def energyPhase (c t k : ℝ) : ℂ := Complex.exp (-(Complex.I * (c * k ^ 2 * t : ℝ)))

lemma norm_energyPhase (c t k : ℝ) : ‖energyPhase c t k‖ = 1 := by
  rw [energyPhase, show -(Complex.I * ((c * k ^ 2 * t : ℝ) : ℂ)) = ((-(c * k ^ 2 * t) : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

lemma continuous_energyPhase (c t : ℝ) : Continuous (energyPhase c t) := by unfold energyPhase; fun_prop

/-- An integral over the wave vectors as one over `v = |K|²`. -/
private lemma integral_energy_eq {F : Space3 → ℂ} (hF : Integrable F) (c t : ℝ) {G : ℝ → ℂ}
    (hG : ∀ r, G r = r ^ 2 • ∫ n : Direction, F (r • (n : Space3)) ∂solidAngle) :
    ∫ K, energyPhase c t ‖K‖ * F K =
      ∫ v in Ioi (0 : ℝ), energyPhase c t √v * ((2 * √v)⁻¹ • G √v) := by
  have hi : Integrable fun K => energyPhase c t ‖K‖ * F K :=
    hF.bdd_mul ((continuous_energyPhase c t).comp continuous_norm).aestronglyMeasurable
      (ae_of_all _ fun K => (norm_energyPhase c t ‖K‖).le)
  rw [integral_space_eq hi,
    ← integral_comp_rpow_Ioi (fun v => energyPhase c t √v * ((2 * √v)⁻¹ • G √v)) two_ne_zero]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr : 0 < r := hr
  have e1 : ∫ n : Direction, energyPhase c t ‖r • (n : Space3)‖ * F (r • (n : Space3)) ∂solidAngle =
      energyPhase c t r * ∫ n : Direction, F (r • (n : Space3)) ∂solidAngle := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun n => ?_)
    dsimp only
    rw [norm_smul, norm_direction, mul_one, Real.norm_of_nonneg hr.le]
  rw [e1, Real.rpow_two, Real.sqrt_sq hr.le, abs_of_pos two_pos, show (2 : ℝ) - 1 = 1 by norm_num,
    Real.rpow_one, hG, mul_smul_comm, mul_smul_comm, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]

/-- **The Riemann-Lebesgue lemma for energies.** -/
theorem tendsto_integral_energy {F : Space3 → ℂ} (hF : Integrable F) {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun t => ∫ K, energyPhase c t ‖K‖ * F K) (cocompact ℝ) (𝓝 0) := by
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℂ, ∀ r, G r = r ^ 2 • ∫ n : Direction, F (r • (n : Space3)) ∂solidAngle :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℂ, ∀ v, g v = (2 * √v)⁻¹ • G √v := ⟨_, fun _ => rfl⟩
  have hc' : c / (2 * Real.pi) ≠ 0 := by positivity
  have hRL := Real.tendsto_integral_exp_smul_cocompact ((Ioi (0 : ℝ)).indicator g)
  have hmap : Tendsto (fun t : ℝ => c / (2 * Real.pi) * t) (cocompact ℝ) (cocompact ℝ) :=
    (Homeomorph.mulLeft₀ (c / (2 * Real.pi)) hc').isClosedEmbedding.tendsto_cocompact
  refine (hRL.comp hmap).congr fun t => ?_
  rw [integral_energy_eq hF c t hG, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  dsimp only
  by_cases hv : v ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem hv, indicator_of_mem hv, ← hg, Circle.smul_def, smul_eq_mul,
      Real.fourierChar_apply, energyPhase, Real.sq_sqrt (le_of_lt hv)]
    congr 2
    push_cast
    field_simp
  · rw [indicator_of_notMem hv, indicator_of_notMem hv, smul_zero]

end PhyslibColdAtoms.Scattering
