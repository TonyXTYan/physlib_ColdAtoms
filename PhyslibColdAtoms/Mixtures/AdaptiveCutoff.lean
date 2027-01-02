/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import PhyslibColdAtoms.Mixtures.CoherentLimit

/-!
# Choosing a cut-off after the coupling and time

## Overview

Suppose the time t grows and the coupling scale ε has already been
chosen. Put A = ε²t(log t)². A cut-off Q tending to infinity can
satisfy the two sufficient conditions from the coherent estimate
exactly when A tends to zero.

Take the smaller of log t and the reciprocal fourth root of A.
The first choice makes ε²tQ⁵ at most A Q³. The second bounds A Q³
by the fourth root of A. Both choices tend to infinity.

## Key results

* `adaptiveCutoff_scales` verifies the two estimates for this choice.
* `exists_coherent_scales_iff` eliminates Q from the sufficient conditions.
* `tendsto_exactRate_adaptive` gives the collision limit with this cut-off.

## Hypotheses

The time tends to infinity and the real scale ε is eventually nonzero.
The equivalence concerns the two scalar conditions alone. For the
collision limit use a rounded cube, positive masses and free kinetic
energies, with a limiting relative speed, L → ∞ and t²/L → 0.
-/

namespace PhyslibColdAtoms.Mixtures.Contact

open BoxSum Constants Filter Real Scattering
open scoped Topology

variable {t ε : ℕ → ℝ}

/-- A cut-off determined by the observation time and coupling scale. -/
noncomputable def adaptiveCutoff (t ε : ℝ) : ℝ :=
  min (log t) (√(√(ε ^ 2 * t * log t ^ 2)))⁻¹

/-- **Constructing a diverging cut-off.** The bound on small
transfers controls both contributions since Q ≤ log t. -/
theorem adaptiveCutoff_scales (ht : Tendsto t atTop atTop)
    (hε : ∀ᶠ n in atTop, ε n ≠ 0)
    (hs : Tendsto (fun n => ε n ^ 2 * t n * log (t n) ^ 2) atTop (𝓝 0)) :
    let Q := fun n => adaptiveCutoff (t n) (ε n)
    Tendsto Q atTop atTop ∧
    Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 3 * log (t n) ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 5) atTop (𝓝 0) := by
  intro Q
  let A := fun n => ε n ^ 2 * t n * log (t n) ^ 2
  let u := fun n => √(√(A n))
  have hp : ∀ᶠ n in atTop, 0 < t n ∧ 0 < log (t n) ∧ 0 < A n := by
    filter_upwards [ht.eventually (eventually_gt_atTop 1), hε] with n h he
    have hn := zero_lt_one.trans h
    have hl := Real.log_pos h
    exact ⟨hn, hl, by unfold A; positivity⟩
  have hu : Tendsto u atTop (𝓝 0) := by simpa only [Real.sqrt_zero] using hs.sqrt.sqrt
  have hu' : Tendsto u atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hu, ?_⟩
    filter_upwards [hp] with n h
    exact Real.sqrt_pos.2 (Real.sqrt_pos.2 h.2.2)
  have hq : Tendsto Q atTop atTop :=
    tendsto_inf_atTop _ (Real.tendsto_log_atTop.comp ht) hu'.inv_tendsto_nhdsGT_zero
  have hi := hp.and (hq.eventually (eventually_gt_atTop 0))
  have hnear : Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 3 * log (t n) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hu
    · filter_upwards [hi] with n ⟨⟨htn, _, _⟩, hqn⟩
      positivity
    filter_upwards [hi] with n ⟨⟨_, _, ha⟩, hqn⟩
    have hun : 0 < u n := Real.sqrt_pos.2 (Real.sqrt_pos.2 ha)
    have hm : Q n ≤ (u n)⁻¹ := min_le_right _ _
    have hpow : u n ^ 4 = A n := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, show u n = √(√(A n)) from rfl,
        Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt ha.le]
    calc
      _ = A n * Q n ^ 3 := by unfold A; ring
      _ ≤ A n * (u n)⁻¹ ^ 3 := by gcongr
      _ = u n := by rw [← hpow]; field_simp
  refine ⟨hq, hnear, squeeze_zero' ?_ ?_ hnear⟩
  · filter_upwards [hi] with n ⟨⟨htn, _, _⟩, hqn⟩
    positivity
  filter_upwards [hi] with n ⟨⟨htn, _, _⟩, hqn⟩
  have hm : Q n ≤ log (t n) := min_le_left _ _
  rw [show (5 : ℕ) = 3 + 2 from rfl, pow_add, ← mul_assoc]
  gcongr

/-- The existence of a cut-off satisfying both sufficient conditions
is equivalent to the single scalar condition ε²t(log t)² → 0. -/
theorem exists_coherent_scales_iff (ht : Tendsto t atTop atTop)
    (hε : ∀ᶠ n in atTop, ε n ≠ 0) :
    (∃ Q : ℕ → ℝ, Tendsto Q atTop atTop ∧
      Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 3 * log (t n) ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 5) atTop (𝓝 0)) ↔
    Tendsto (fun n => ε n ^ 2 * t n * log (t n) ^ 2) atTop (𝓝 0) := by
  refine ⟨fun ⟨Q, hq, hn, _⟩ => ?_, fun hs => ⟨_, adaptiveCutoff_scales ht hε hs⟩⟩
  have hp := ht.eventually (eventually_gt_atTop 0)
  refine squeeze_zero' ?_ ?_ hn
  · filter_upwards [hp] with n h
    positivity
  filter_upwards [hp, hq.eventually (eventually_ge_atTop 1)] with n h hq'
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ hq')) (sq_nonneg _)

/-- **Golden rule with an adaptive cut-off.** First choose the
coupling and observation time. The rounded cube at the resulting
cut-off gives the collision coefficient for the exact evolution. -/
theorem tendsto_exactRate_adaptive {m₁ m₂ v : ℝ} {L : ℕ → ℝ} {p i : ℕ → Fin 3 → ℤ}
    (h₁ : 0 < m₁) (h₂ : 0 < m₂) (a : ℝ)
    (hL : Tendsto L atTop atTop) (ht : Tendsto t atTop atTop)
    (hmesh : Tendsto (fun n => t n ^ 2 / L n) atTop (𝓝 0))
    (hv : Tendsto (fun n => ‖velocity m₁ (L n) (p n) - velocity m₂ (L n) (i n)‖) atTop (𝓝 v))
    (hε : ∀ᶠ n in atTop, ε n ≠ 0)
    (hs : Tendsto (fun n => ε n ^ 2 * t n * log (t n) ^ 2) atTop (𝓝 0)) :
    let g := speciesCoupling m₁ m₂ a
    Tendsto (fun n =>
      let S := cutoffCube (2 * π / L n) (adaptiveCutoff (t n) (ε n))
      L n ^ 3 * (exactRate m₁ m₂ (L n) (ε n * g) (t n) (p n) (i n) S / ε n ^ 2))
      atTop (𝓝 (4 * π * a ^ 2 * v)) := by
  obtain ⟨hq, hn, hf⟩ := adaptiveCutoff_scales ht hε hs
  exact tendsto_exactRate_coherent h₁ h₂ a hL ht hq hmesh hv hε hn hf

end PhyslibColdAtoms.Mixtures.Contact
