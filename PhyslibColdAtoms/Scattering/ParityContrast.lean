/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.CollisionParity

/-!
# A central collision preserves the Bell value for opposite momenta

## Overview

Let `P` reverse relative momentum. At the fixed splitter settings, the loss of contrast
is `‖g - P g‖² / (2 ‖g‖²)` for a nonzero packet `g`. The collision commutes with `P` and
preserves distances between packets. Hence this measurement gives the incident CHSH
value at every time, including for asymmetric packets. A violation at these settings
is already present in the incoming state.

## Key results

* `oppositeTrialS_parity` expresses the Bell value through the distance to the reversed packet.
* `LongTail.oppositeTrialS_measuredFlight` proves that the Bell value is constant throughout
  the collision.

## Hypotheses

A central potential bounded outside its core with `|U(r)| ≤ D/r⁶` at large radius, and a
positive kinetic coefficient. The ideal splitters pair all opposite momenta at the fixed
phases of `oppositeTrialS`. Each detector has efficiency 85% and a missed atom scores `+1`.
The physical measurement requires positive pair weight.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory

/-- Both halves of momentum space contribute equally to the squared distance from the
packet obtained by reversing every momentum. -/
lemma opposite_mismatch (g : SquareIntegrable) :
    (∫ K, ‖g K - g (-K)‖ ^ 2 ∂halfVolume) =
      ‖g - turnedOp (LinearIsometryEquiv.neg ℝ) g‖ ^ 2 / 2 := by
  let P : Space3 ≃ₗᵢ[ℝ] Space3 := LinearIsometryEquiv.neg ℝ
  let d (K : Space3) := ‖g K - g (-K)‖ ^ 2
  have hm := (Lp.memLp g).comp_measurePreserving P.measurePreserving
  have hi : Integrable d := ((Lp.memLp g).sub hm).integrable_norm_pow two_ne_zero
  have he (K : Space3) : d (-K) = d K := by
    unfold d
    rw [neg_neg, norm_sub_rev]
  have hn : ‖g - turnedOp P g‖ ^ 2 = ∫ K, d K := by
    rw [norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub g (turnedOp P g), coeFn_turnedOp P g] with K a b
    rw [a, Pi.sub_apply, b]
    rfl
  change (∫ K, d K ∂halfVolume) = ‖g - turnedOp P g‖ ^ 2 / 2
  rw [hn, ← integral_opposite hi]
  simp_rw [he]
  have hi₂ : Integrable d halfVolume := hi.restrict
  rw [integral_add hi₂ hi₂]
  ring

/-- At the fixed phases the contrast of any nonzero input is determined by parity. -/
theorem oppositeTrialS_parity (g : SquareIntegrable) (hg : 0 < ‖g‖) :
    oppositeTrialS g = 2 * Real.sqrt 2 * (17 / 20) ^ 2 *
      (1 - ‖g - turnedOp (LinearIsometryEquiv.neg ℝ) g‖ ^ 2 / (2 * ‖g‖ ^ 2)) +
      2 * (1 - 17 / 20) ^ 2 := by
  obtain ⟨hu, hw⟩ := memLp_opposite g
  have hp : 0 < branchWeight halfVolume g (fun K => g (-K)) := by
    rw [opposite_weight]
    positivity
  rw [oppositeTrialS, packetTrialS_defect hu hw hp, opposite_mismatch, opposite_weight]
  ring

/-- For every incident state, the Bell value of the full opposite-momentum measurement
at any time equals its incident value. The zero vector maps to itself by norm preservation. -/
theorem LongTail.oppositeTrialS_measuredFlight {L : LongTail} {D R c : ℝ}
    (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6) (hc : 0 < c)
    (t : ℝ) (g : SquareIntegrable) :
    oppositeTrialS (measuredFlight hR hD hc t g) = oppositeTrialS g := by
  have hn := norm_measuredFlight hR hD hc t g
  rcases (norm_nonneg g).eq_or_lt with h | h
  · have he : measuredFlight hR hD hc t g = g :=
      (norm_eq_zero.mp (hn.trans h.symm)).trans (norm_eq_zero.mp h.symm).symm
    rw [he]
  rw [oppositeTrialS_parity _ (h.trans_eq hn.symm), oppositeTrialS_parity g h, hn,
    ← measuredFlight_turn hR hD hc, norm_measuredFlight_sub hR hD hc]

end PhyslibColdAtoms.Scattering
