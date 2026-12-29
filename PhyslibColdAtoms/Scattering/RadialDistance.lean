/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.HardSphereClock

/-!
# The distance from an outgoing packet in radial coordinates

## Overview

The error of the momentum state in the frame with free evolution removed can be
computed in position space by restoring that evolution to the outgoing packet.
Each wave is multiplied by the radius before taking the squared difference.
This absorbs the volume factor in three dimensions, so the outer integration is
with respect to the radius alone.

## Key results

* `LongTail.radial_settling_error` gives the integral and its integrability
  for a packet in an arbitrary angular state.
* `shellDistance_sq` and `integrable_shellDistance` specialise the result to
  the shell beam scattered by a unit hard sphere.

## Hypotheses

The nominal amplitude is continuous and supported on a bounded band away from
zero momentum. The central potential is bounded outside a possible core and
has a tail bounded by `D/r⁶`. The kinetic coefficient is positive.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set

/-- The spatial integral of the squared reduced-wave error gives the squared
momentum error up to the Fourier normalisation. -/
theorem LongTail.radial_settling_error {L : LongTail} {R D c k₁ k₂ : ℝ}
    (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6) (hc : 0 < c)
    {φ : Space3 → ℂ} (h : IsPacket k₁ k₂ φ) (t : ℝ) :
    let g := h.memLp.toLp φ
    let F := fun r : ℝ => ∫ n : Direction, ‖(r : ℂ) *
      (L.wholePacket φ c t (r • (n : Space3)) -
        freePacket (L.outMomenta φ) c t (r • (n : Space3)))‖ ^ 2 ∂solidAngle
    IntegrableOn F (Ioi 0) ∧
      ‖settled hR hD hc t g - scatteringOperator hR hD g‖ ^ 2 =
        1 / (2 * Real.pi) ^ 3 * ∫ r in Ioi 0, F r := by
  let θ := L.outMomenta φ
  have hθ := isPacket_outMomenta hR hD h
  let w := L.wholePacket φ c t - freePacket θ c t
  have hw : MemLp w 2 := (memLp_wholePacket (c := c) hR hD h t).sub (memLp_freePacket hθ t)
  have hi : Integrable (fun x => ‖w x‖ ^ 2) := hw.integrable_norm_pow two_ne_zero
  have he (r : ℝ) : r ^ 2 • (∫ n : Direction, ‖w (r • (n : Space3))‖ ^ 2 ∂solidAngle) =
      ∫ n : Direction, ‖(r : ℂ) * w (r • (n : Space3))‖ ^ 2 ∂solidAngle := by
    rw [smul_eq_mul, ← integral_const_mul]
    simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  constructor
  · have hI := integrableOn_directions hi
    simp_rw [he] at hI
    exact hI
  · have hz := norm_settled_sub_packet hR hD hc t (h.memLp.toLp φ) hθ
    rw [flight_toLp hR hD hc t h, ← MemLp.toLp_sub] at hz
    have hs := congrArg (fun z : ℝ => z ^ 2) hz
    rw [mul_pow, waveNorm_sq, norm_toLp_sq] at hs
    have hs' : (∫ x, ‖w x‖ ^ 2) = (2 * Real.pi) ^ 3 *
        ‖settled hR hD hc t (h.memLp.toLp φ) - hθ.memLp.toLp θ‖ ^ 2 := hs
    rw [integral_space_eq hi] at hs'
    simp_rw [he] at hs'
    rw [scatteringOperator_toLp hR hD h, one_div, ← div_eq_inv_mul, eq_div_iff (by positivity), mul_comm]
    exact hs'.symm

/-- The angular integral of the squared difference is integrable in the radius. -/
theorem integrable_shellDistance (t : ℝ) :
    let L := LongTail.ofShortRange (hardSphere 1 (by norm_num))
    IntegrableOn (fun r : ℝ => ∫ n : Direction, ‖(r : ℂ) *
      (L.wholePacket shellBeam 1 t (r • (n : Space3)) -
        freePacket (L.outMomenta shellBeam) 1 t (r • (n : Space3)))‖ ^ 2 ∂solidAngle) (Ioi 0) := by
  let S := hardSphere 1 (by norm_num)
  exact (LongTail.radial_settling_error S.core_lt_ofShortRange S.tail_ofShortRange
    (by norm_num : (0 : ℝ) < 1) shellBeam_isPacket t).1

/-- The exact squared error for the unit hard sphere, including the interior
where the interacting wave vanishes. -/
theorem shellDistance_sq (t : ℝ) :
    let L := LongTail.ofShortRange (hardSphere 1 (by norm_num))
    shellDistance t ^ 2 = 1 / (2 * Real.pi) ^ 3 * ∫ r in Ioi (0 : ℝ), ∫ n : Direction,
      ‖(r : ℂ) * (L.wholePacket shellBeam 1 t (r • (n : Space3)) -
        freePacket (L.outMomenta shellBeam) 1 t (r • (n : Space3)))‖ ^ 2 ∂solidAngle := by
  let S := hardSphere 1 (by norm_num)
  exact (LongTail.radial_settling_error S.core_lt_ofShortRange S.tail_ofShortRange
    (by norm_num : (0 : ℝ) < 1) shellBeam_isPacket t).2

end PhyslibColdAtoms.Scattering
