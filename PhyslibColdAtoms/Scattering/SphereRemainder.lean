/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.SphereRadial
import PhyslibColdAtoms.Scattering.ShellMass
import PhyslibColdAtoms.Scattering.TransverseClock
import PhyslibColdAtoms.Scattering.QuadraticPhase
import PhyslibColdAtoms.Scattering.ShellCurvature

/-!
# The difference between the hard-sphere packet and its outgoing approximation

## Overview

Outside the unit hard sphere the two reduced radial waves have the same outgoing
part. Subtraction leaves a phase `−t k² − (1+r) k` which varies more rapidly
with wave number as time increases. Inside the core the actual wave vanishes
and the free reference remains, giving the phase `−t k² − 2k`.

## Key results

* `shellBeam_remainder` expresses the difference at every positive radius as one
  integral over the exact band of the packet.

## Hypotheses

The incoming state has radial amplitude `shellBeam`. The kinetic coefficient and
sphere radius equal one. There is no assumption on time in this identity.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set LongTail

private lemma shifted_sine (x y : ℂ) :
    Complex.exp (-x * Complex.I) * Complex.sin y =
      (Complex.exp (-(x + y) * Complex.I) - Complex.exp ((y - x) * Complex.I)) *
        Complex.I / 2 := by
  rw [show -(x + y) * Complex.I = -x * Complex.I + -y * Complex.I by ring,
    show (y - x) * Complex.I = -x * Complex.I + y * Complex.I by ring,
    Complex.exp_add, Complex.exp_add, Complex.sin]
  ring

private lemma exterior_sub (k r : ℝ) :
    Complex.exp (-(k : ℂ) * Complex.I) * Real.sin (k * (r - 1)) -
      Complex.exp (-(2 * (k : ℂ) * Complex.I)) * Real.sin (k * r) =
      -(Complex.exp (-((k * (1 + r) : ℝ) : ℂ) * Complex.I) * Real.sin k) := by
  rw [Complex.ofReal_sin, Complex.ofReal_sin, Complex.ofReal_sin, ← neg_mul (2 * (k : ℂ)),
    shifted_sine, shifted_sine, shifted_sine]
  push_cast
  ring_nf

/-- The exact radial error uses the displacement `2` inside the sphere and
`1 + r` outside. The sine factor is evaluated at `k r` inside and `k` outside. -/
theorem shellBeam_remainder {r : ℝ} (hr : 0 < r) (n : Direction) (t : ℝ) :
    let L := LongTail.ofShortRange (hardSphere 1 (by norm_num))
    (r : ℂ) * (L.wholePacket shellBeam 1 t (r • (n : Space3)) -
      freePacket (L.outMomenta shellBeam) 1 t (r • (n : Space3))) =
        -(4 * Real.pi : ℂ) * ∫ k in (1 / 8 : ℝ)..3 / 8, reversePhase (max 2 (1 + r)) t k *
          ((beamBase k * Real.sin (k * min 1 r) : ℝ) : ℂ) := by
  let S := hardSphere 1 (by norm_num)
  let L := LongTail.ofShortRange S
  have hi := shellBeam_packet_tight
  have ho := isPacket_outMomenta S.core_lt_ofShortRange S.tail_ofShortRange hi
  have he : ∀ K K', ‖K‖ = ‖K'‖ → shellBeam K = shellBeam K' := by
    intro K K' h
    rw [shellBeam, shellBeam, h]
  have he' : ∀ K K', ‖K‖ = ‖K'‖ → L.outMomenta shellBeam K = L.outMomenta shellBeam K' := by
    intro K K' h
    rw [shellBeam_out_phase, shellBeam_out_phase, h, he K K' h]
  let A (k : ℝ) := energyPhase 1 t k * shellBeam (k • (n : Space3)) * k *
    Complex.exp (-(k : ℂ) * Complex.I) * Real.sin (k * (r - 1))
  let B (k : ℝ) := energyPhase 1 t k * L.outMomenta shellBeam (k • (n : Space3)) * k *
    Real.sin (k * r)
  have hb (k : ℝ) (hk : k ∈ Ioc (1 / 8) (3 / 8)) :
      B k = energyPhase 1 t k * (beamBase k : ℂ) *
        (Complex.exp (-(2 * (k : ℂ) * Complex.I)) * Real.sin (k * r)) := by
    have hk' : 0 < k := by linarith [hk.1]
    unfold B
    rw [shellBeam_out_phase, norm_ray hk', shellBeam_on_band (Ioc_subset_Icc_self hk), beamBase,
      Complex.ofReal_mul]
    ring
  dsimp only
  rw [mul_sub, ho.freePacket_radial he' hr t n, intervalIntegral.integral_of_le hi.le]
  by_cases hr' : 1 < r
  · rw [hardSphere_wholePacket_radial hi he t hr' n, ← mul_sub, neg_mul, ← mul_neg,
      ← integral_neg, min_eq_left hr'.le, max_eq_right (by linarith : 2 ≤ 1 + r)]
    have hc := continuous_energyPhase 1 t
    have ca : Continuous A := by
      have hφ := hi.continuous
      unfold A
      fun_prop
    have cb : Continuous B := by
      have hφ : Continuous (L.outMomenta shellBeam) := ho.continuous
      unfold B
      fun_prop
    congr 1
    rw [← integral_sub ca.integrableOn_Ioc cb.integrableOn_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioc fun k hk => ?_
    rw [hb k hk, show A k = energyPhase 1 t k * (beamBase k : ℂ) *
        (Complex.exp (-(k : ℂ) * Complex.I) * Real.sin (k * (r - 1))) by
          unfold A
          rw [shellBeam_on_band (Ioc_subset_Icc_self hk), beamBase, Complex.ofReal_mul]
          ring, ← mul_sub, exterior_sub, reversePhase, mul_one, Complex.ofReal_mul (beamBase k)]
    ring
  · have hm : r • (n : Space3) ∉ {x : Space3 | L.core < ‖x‖} := by
      change ¬L.core < ‖r • (n : Space3)‖
      rw [norm_ray hr]
      exact hr'
    rw [wholePacket, indicator_of_notMem hm, mul_zero, zero_sub, neg_mul,
      min_eq_right (le_of_not_gt hr'), max_eq_left (by linarith : 1 + r ≤ 2)]
    congr 2
    refine setIntegral_congr_fun measurableSet_Ioc fun k hk => ?_
    change B k = _
    rw [hb k hk, reversePhase, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring_nf

end PhyslibColdAtoms.Scattering
