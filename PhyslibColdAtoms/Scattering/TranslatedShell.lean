/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.KickWindow
import PhyslibColdAtoms.Scattering.TransverseSettling
import PhyslibColdAtoms.Scattering.PlaceRate

/-!
# Comparing the two branches joined by one fixed Bragg kick

## Overview

A translation changes kinetic energy across the accepted momenta. On
the thin window the two squared wave numbers differ by at most 10⁻¹¹.
Even after a flight of 10⁹ model time units this costs at most 0.01
radians of phase. The hard-sphere phase and radial amplitude also vary.

## Key results

* `translated_reference` bounds the pointwise difference of the two
  outgoing reference amplitudes including the free phases.
* `translated_settling` controls the actual momentum state in squared
  L² distance from that reference.

## Hypotheses

The hard sphere has radius one and kinetic coefficient one. The reference
is the outgoing state of the radial shell beam. The settling estimate
permits an absolute L² preparation error of 10⁻⁹ from that input. The
phase bound needs an upper time limit and the settling bound needs a
lower one.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory LongTail PhyslibQuantumMechanics.Bragg

/-- The outgoing reference in the laboratory frame at the pulse start. -/
noncomputable def shellReference (t : ℝ) (k : Space3) : ℂ :=
  energyPhase 1 t ‖k‖ *
    (LongTail.ofShortRange (hardSphere 1 (by norm_num))).outMomenta shellBeam k

/-- Free and hard-sphere phases do not change the modulus. -/
lemma norm_shellReference (t : ℝ) (k : Space3) : ‖shellReference t k‖ = ‖shellBeam k‖ := by
  simp [shellReference, shellBeam_out_phase, norm_energyPhase, Complex.norm_exp]

private lemma shellReference_eq (t : ℝ) (k : Space3) :
    shellReference t k = ph (-(‖k‖ ^ 2 * t + 2 * ‖k‖)) * shellBeam k := by
  rw [shellReference, shellBeam_out_phase, ← mul_assoc, energyPhase, ← Complex.exp_add, ph]
  push_cast
  congr 2
  ring

private lemma profile_one {r : ℝ} (hr : |r - 1/4| ≤ 1/32) :
    0 ≤ 1 - (8 * r - 2) ^ 2 ∧ 1 - (8 * r - 2) ^ 2 ≤ 1 := by
  rw [abs_le] at hr
  constructor
  · nlinarith [hr.1, hr.2]
  · linarith [sq_nonneg (8 * r - 2)]

private lemma cube_change {x y : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    |x ^ 3 - y ^ 3| ≤ |x - y| * 3 := by
  rw [show x ^ 3 - y ^ 3 = (x - y) * (x ^ 2 + x * y + y ^ 2) by ring, abs_mul]
  have := hx.1
  have := hy.1
  rw [abs_of_nonneg (show 0 ≤ x ^ 2 + x * y + y ^ 2 by positivity)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  nlinarith [hx.1, hx.2, hy.1, hy.2, mul_le_of_le_one_right hx.1 hy.2]

/-- Small change of kinetic and scattering phase across the paired modes. -/
theorem translated_reference {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1000000000)
    {k : Space3} (hk : k ∈ kickWindow) :
    ‖shellReference t k - shellReference t (k + kickQ)‖ ≤ 0.011 := by
  let r := ‖k‖
  let s := ‖k + kickQ‖
  obtain ⟨hr, hs⟩ := kickWindow_norm hk
  have hE : |r ^ 2 - s ^ 2| ≤ 1 / 100000000000 := kickWindow_energy hk
  have hdiff : |r - s| ≤ 1 / 10000000000 := by
    have hsum : 1 / 10 ≤ |r + s| := by
      apply le_trans _ (le_abs_self _)
      change |r - 1/4| ≤ _ at hr
      change |s - 1/4| ≤ _ at hs
      linarith [(abs_le.mp hr).1, (abs_le.mp hs).1]
    rw [sq_sub_sq, abs_mul] at hE
    linarith [mul_le_mul_of_nonneg_left hsum (abs_nonneg (r-s))]
  have hn : ‖shellBeam k‖ ≤ 1 := by
    change ‖((max 0 (1 - (8 * r - 2) ^ 2) ^ 3 : ℝ) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), max_eq_right (profile_one hr).1]
    exact pow_le_one₀ (profile_one hr).1 (profile_one hr).2
  have hshape : ‖shellBeam k - shellBeam (k + kickQ)‖ ≤ 0.0001 := by
    change ‖((max 0 (1 - (8 * r - 2) ^ 2) ^ 3 : ℝ) : ℂ) -
      ((max 0 (1 - (8 * s - 2) ^ 2) ^ 3 : ℝ) : ℂ)‖ ≤ _
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      max_eq_right (profile_one hr).1, max_eq_right (profile_one hs).1]
    refine (cube_change (profile_one hr) (profile_one hs)).trans ?_
    have he : |(1 - (8*r-2)^2) - (1 - (8*s-2)^2)| ≤ 0.00001 := by
      rw [abs_le]
      constructor <;> linarith only [(abs_le.mp hE).1, (abs_le.mp hE).2,
        (abs_le.mp hdiff).1, (abs_le.mp hdiff).2]
    linarith
  have hp : ‖ph (-(r ^ 2 * t + 2*r)) - ph (-(s ^ 2 * t + 2*s))‖ ≤ 0.0109 := by
    apply (norm_ph_sub_le _ _).trans
    have h := mul_le_mul hE hu ht (by norm_num)
    rw [← abs_of_nonneg ht, ← abs_mul, abs_le] at h
    rw [abs_le]
    constructor <;> linarith only [h.1, h.2, (abs_le.mp hdiff).1, (abs_le.mp hdiff).2]
  rw [shellReference_eq, shellReference_eq]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (ph (-(s ^ 2 * t + 2*s)) * shellBeam k) _).trans ?_
  change ‖ph (-(r ^ 2 * t + 2*r)) * shellBeam k - _‖ +
    ‖_ - ph (-(s ^ 2 * t + 2*s)) * shellBeam (k + kickQ)‖ ≤ _
  rw [← sub_mul, ← mul_sub, norm_mul, norm_mul, norm_ph, one_mul]
  linarith only [hshape, (mul_le_of_le_one_right (norm_nonneg _) hn).trans hp]


/-- In the stated interval, the integrated squared discrepancy is small
compared with the weight even of this narrow window. -/
theorem translated_settling {t : ℝ} (ht : 100000000 ≤ t) {g : SquareIntegrable}
    (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) :
    MemLp (shellReference t) 2 volume ∧
    (∫ k, ‖sphereMeasurement t g k - shellReference t k‖ ^ 2) ≤ 2 / 10 ^ 18 := by
  let S := hardSphere 1 (by norm_num)
  let x := sphereMeasurement t g
  let y := sphereMeasurement t shellInput
  have hr := S.core_lt_ofShortRange
  have hd := S.tail_ofShortRange
  have hθ := isPacket_outMomenta hr hd shellBeam_isPacket
  obtain ⟨hm, _, he⟩ := measuredFlight_comparison hr hd (by norm_num : (0 : ℝ) < 1)
    shellInput hθ.memLp t
  rw [← scatteringOperator_toLp hr hd shellBeam_isPacket] at he
  let z := hm.toLp (shellReference t)
  have he' : ‖y - z‖ = shellDistance t := he
  have he₁ : ‖x - y‖ = ‖g - shellInput‖ :=
    norm_measuredFlight_sub hr hd (by norm_num : (0 : ℝ) < 1) t g shellInput
  have he₂ : shellDistance t ≤ 1 / 10 ^ 10 := by
    have h := (shellDistance_sq_after (by norm_num : (0 : ℝ) < 100000000) ht).trans
      (show _ ≤ ((1 : ℝ) / 10 ^ 10) ^ 2 by norm_num)
    exact le_of_sq_le_sq h (by norm_num)
  have h : ‖x - z‖ ≤ 11 / 10 ^ 10 := by
    linarith only [norm_sub_le_norm_sub_add_norm_sub x y z, he', he₁, hg, he₂]
  refine ⟨hm, le_trans (le_of_eq ?_) ((pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (by norm_num : ((11 : ℝ) / 10 ^ 10) ^ 2 ≤ 2 / 10 ^ 18))⟩
  rw [norm_sq_eq_integral]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub x z, hm.coeFn_toLp] with k a b
  change z k = shellReference t k at b
  simp only [a, Pi.sub_apply, b, x]

end PhyslibColdAtoms.Scattering
