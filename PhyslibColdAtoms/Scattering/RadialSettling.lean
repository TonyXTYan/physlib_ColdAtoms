/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.SphereRemainder
import PhyslibColdAtoms.Scattering.RadialDistance
import PhyslibColdAtoms.Scattering.PhaseIntegral
import PhyslibColdAtoms.Scattering.SineCurvature

/-!
# The shell beam settles by time 88

## Overview

Inside a unit hard sphere only the freely propagated final packet contributes
to the error. Outside it the outgoing parts cancel and only an incoming
oscillatory integral remains. In both regions two integrations by parts give
a squared error controlled by the packet curvature and an inverse fourth
power of the phase gradient. Integrating over the radius yields a bound
that decays as `1/t³` for the squared distance.

## Key results

* `shellDistance_sq_le` gives a rational function of time bounding the squared
  distance between the actual and asymptotic momentum amplitudes.
* `shellDistance_sq_after` gives a single bound for all times after a chosen
  positive time.
* `shellBeam_settled_by_88` proves a relative L² error of at most `1/8` from
  time 88 onwards.

## Hypotheses

The incident relative momentum amplitude is `shellBeam`. It is radial, with
wave numbers from `1/8` to `3/8`. The radius of the sphere and the coefficient
of the kinetic energy are one. We remove the free phase before comparison.
This gives a sufficient time with the time origin fixed by the incident packet.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set

private lemma remainder_sq {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    ‖∫ k in (1 / 8 : ℝ)..3 / 8, reversePhase (max 2 (1 + r)) t k *
      ((beamBase k * Real.sin (k * min 1 r) : ℝ) : ℂ)‖ ^ 2 ≤
      84 * phaseWeight (1 + r) t := by
  have hy : min 1 r ∈ Icc (0 : ℝ) 1 := ⟨le_min zero_le_one hr.le, min_le_left _ _⟩
  obtain ⟨F', F'', h₀, h₁, hc, hl, hu, hb⟩ := sine_curvature hy
  have hp : ∀ k ∈ Icc (1 / 8 : ℝ) (3 / 8), 0 < max 2 (1 + r) + 2 * t * k := by
    intro k hk
    have hk' : 0 < k := by linarith [hk.1]
    positivity
  refine (quadraticPhase_bound (by norm_num) hp h₀ h₁ hc
    (by rw [beamBase_left, zero_mul]) (by rw [beamBase_right, zero_mul]) hl hu).trans ?_
  exact mul_le_mul hb (phaseWeight_anti (by positivity) (le_max_right _ _) ht)
    (phaseWeight_nonneg _ _) (by norm_num)

private lemma angular_error {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    let L := LongTail.ofShortRange (hardSphere 1 (by norm_num))
    (∫ n : Direction, ‖(r : ℂ) * (L.wholePacket shellBeam 1 t (r • (n : Space3)) -
      freePacket (L.outMomenta shellBeam) 1 t (r • (n : Space3)))‖ ^ 2 ∂solidAngle) ≤
      (4 * Real.pi) ^ 3 * 84 * phaseWeight (1 + r) t := by
  let U := ∫ k in (1 / 8 : ℝ)..3 / 8, reversePhase (max 2 (1 + r)) t k *
    ((beamBase k * Real.sin (k * min 1 r) : ℝ) : ℂ)
  have he : (∫ n : Direction, ‖-(4 * Real.pi : ℂ) * U‖ ^ 2 ∂solidAngle) =
      (4 * Real.pi) ^ 3 * ‖U‖ ^ 2 := by
    have h : ‖(4 * Real.pi : ℂ)‖ = 4 * Real.pi := by
      rw [← Complex.ofReal_ofNat 4, ← Complex.ofReal_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    rw [integral_const, solidAngle_univ, smul_eq_mul, norm_mul, norm_neg, h]
    ring
  refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun n =>
    congrArg (fun z : ℂ => ‖z‖ ^ 2) (shellBeam_remainder hr n t)))) ?_
  change (∫ _ : Direction, ‖-(4 * Real.pi : ℂ) * U‖ ^ 2 ∂solidAngle) ≤ _
  rw [he, mul_assoc]
  exact mul_le_mul_of_nonneg_left (remainder_sq ht hr) (by positivity)

/-- The time dependence is entirely in the integrated phase weight. -/
theorem shellDistance_phaseWeight {t : ℝ} (ht : 0 < t) :
    shellDistance t ^ 2 ≤ 672 * ∫ r in Ioi 0, phaseWeight (1 + r) t := by
  have hi := (integral_phaseWeight ht).1
  have hb := setIntegral_mono_on (integrable_shellDistance t)
    (hi.const_mul ((4 * Real.pi) ^ 3 * 84)) measurableSet_Ioi
    (fun _ hr => angular_error ht hr)
  rw [integral_const_mul] at hb
  refine (shellDistance_sq t).le.trans ((mul_le_mul_of_nonneg_left hb
    (by positivity : 0 ≤ 1 / (2 * Real.pi) ^ 3)).trans_eq ?_)
  have := Real.pi_pos
  field_simp
  ring

/-- Bound all later errors without assuming that the actual error is monotone. -/
theorem shellDistance_sq_after {t u : ℝ} (ht : 0 < t) (hu : t ≤ u) :
    shellDistance u ^ 2 ≤
      56 / t * (1 / (1 + t / 4) ^ 2 - 1 / (1 + 3 * t / 4) ^ 2) := by
  refine (shellDistance_phaseWeight (ht.trans_le hu)).trans
    ((mul_le_mul_of_nonneg_left (integral_phaseWeight_anti_time ht hu)
      (by norm_num : (0 : ℝ) ≤ 672)).trans_eq ?_)
  rw [(integral_phaseWeight ht).2]
  ring

/-- At every positive time the squared absolute error has this explicit upper bound. -/
theorem shellDistance_sq_le {t : ℝ} (ht : 0 < t) :
    shellDistance t ^ 2 ≤
      56 / t * (1 / (1 + t / 4) ^ 2 - 1 / (1 + 3 * t / 4) ^ 2) :=
  shellDistance_sq_after ht le_rfl

/-- A bound on the absolute error used for measurements on a part of momentum space. -/
theorem shellDistance_sq_at_88 {t : ℝ} (ht : 88 ≤ t) :
    shellDistance t ^ 2 ≤ 2520 / 2374681 :=
  (shellDistance_sq_after (by norm_num : (0 : ℝ) < 88) ht).trans (by norm_num)

/-- From time 88 onwards the relative error in the momentum state is at most an eighth. -/
theorem shellBeam_settled_by_88 {t : ℝ} (ht : 88 ≤ t) :
    shellDistance t ≤ ‖shellInput‖ / 8 := by
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [shellInput_sq_ge, shellDistance_sq_at_88 ht]

end PhyslibColdAtoms.Scattering
