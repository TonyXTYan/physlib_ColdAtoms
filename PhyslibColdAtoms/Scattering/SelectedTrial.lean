/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.CollisionClock

/-!
# A Bell test on two selected regions of momentum space

## Overview

Pair each momentum `k` in a region `A` with `T k`, where `T` is a linear isometry of space
onto itself. A target packet need only agree on these paired modes. Both selected errors
are bounded by the distance from the target in all of momentum space.

## Key results

* `selectedTrialS_of_close` gives positive preparation weight and `S > 2` if the full
  error in the mean square norm is at most an eighth of the norm of the target on `A`.

## Hypotheses

For the physical measurement choose disjoint regions `A` and `T '' A`, and prepare the pair
in their union before choosing the settings. The algebraic estimate does not need disjointness.
Ideal local splitters mix corresponding modes. Both detectors have independent 85% efficiency
and assign `+1` to a missed atom, so every prepared pair counts.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory

/-- CHSH for paired momenta at fixed settings `(0, π/2)` and `(3π/4, 5π/4)`. -/
noncomputable def selectedTrialS (A : Set Space3) (T : Space3 ≃ₗᵢ[ℝ] Space3)
    (x : SquareIntegrable) : ℝ :=
  packetTrialS (volume.restrict A) x (fun k => x (T k)) (17 / 20) 0

/-- Only the target amplitudes on the selected modes must agree. The actual packet may
differ even there, subject to a single bound on the full squared error. -/
theorem selectedTrialS_of_close {A : Set Space3} {T : Space3 ≃ₗᵢ[ℝ] Space3}
    {x y : SquareIntegrable} (hs : ∀ᵐ k ∂(volume.restrict A), y (T k) = y k)
    (hp : 0 < ∫ k in A, ‖y k‖ ^ 2)
    (he : ‖x - y‖ ^ 2 ≤ (∫ k in A, ‖y k‖ ^ 2) / 64) :
    0 < branchWeight (volume.restrict A) x (fun k => x (T k)) ∧ 2 < selectedTrialS A T x := by
  have hu := (Lp.memLp x).restrict A
  have hw : MemLp (fun k => x (T k)) 2 (volume.restrict A) :=
    ((Lp.memLp x).comp_measurePreserving T.measurePreserving).restrict A
  let g := fun k => ‖x k - y k‖ ^ 2
  have hi : Integrable g := ((Lp.memLp x).sub (Lp.memLp y)).integrable_norm_pow two_ne_zero
  have ht :=
    T.measurePreserving.integrable_comp_of_integrable hi
  have hg : (∫ k, g k) = ‖x - y‖ ^ 2 := by
    rw [norm_sq_eq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub x y] with k hk
    simp only [g, hk, Pi.sub_apply]
  have h₁ : (∫ k in A, g k) ≤ ‖x - y‖ ^ 2 :=
    (setIntegral_le_integral hi (ae_of_all _ fun k => sq_nonneg _)).trans_eq hg
  have h₂ : (∫ k in A, (g ∘ T) k) ≤ ‖x - y‖ ^ 2 :=
    (setIntegral_le_integral ht (ae_of_all _ fun k => sq_nonneg _)).trans_eq
      ((T.measurePreserving.integral_comp T.toHomeomorph.measurableEmbedding g).trans hg)
  have ha : (∫ k in A, (‖x k - y k‖ ^ 2 + ‖x (T k) - y k‖ ^ 2)) =
      (∫ k in A, g k) + ∫ k in A, (g ∘ T) k := by
    rw [← integral_add hi.integrableOn ht.integrableOn]
    apply integral_congr_ae
    filter_upwards [hs] with k hk
    simp only [Function.comp_apply, g, hk]
  have hb : (∫ k in A, (‖x k - y k‖ ^ 2 + ‖x (T k) - y k‖ ^ 2)) ≤
      (∫ k in A, ‖y k‖ ^ 2) / 24 := by
    rw [ha]
    exact (add_le_add h₁ h₂).trans (by linarith only [he, hp])
  exact packetTrialS_close_joint_of_integral (u := x) (w := fun k => x (T k)) (f := y)
    hu hw ((Lp.memLp y).restrict A) hp hb

end PhyslibColdAtoms.Scattering
