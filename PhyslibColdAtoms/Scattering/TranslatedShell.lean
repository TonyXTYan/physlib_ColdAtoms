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
the central window the two squared wave numbers differ by at most 10⁻¹¹.
Even after a flight of 10⁹ model time units this costs at most 0.01
radians of phase. The hard-sphere phase and radial amplitude also vary.

## Key results

* `translated_reference_width` adds at most 0.0001 to the phase tolerance
  throughout the certified detuning range.
* `translated_reference_mod` specialises this to 0.01 radians modulo 2π.
* `translated_reference` applies the zero-turn case to the central window.
* `translated_settling` controls the actual momentum state in squared
  L² distance from that reference.

## Hypotheses

The hard sphere has radius one and kinetic coefficient one. The reference
is the outgoing state of the radial shell beam. The settling estimate
permits an absolute L² preparation error of 10⁻⁹ from that input. The
central window requires an upper time limit. For other selections the
phase condition is imposed modulo 2π. Settling needs a lower time limit.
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

private lemma ph_turn (x : ℝ) (m : ℤ) : ph (x + 2 * Real.pi * m) = ph x := by
  rw [ph_add, show ph (2 * Real.pi * m) = 1 from ?_, mul_one]
  unfold ph
  push_cast
  convert Complex.exp_int_mul_two_pi_mul_I m using 2
  ring

/-- Close free phases modulo a whole number of turns suffice even when
the unreduced kinetic phases differ greatly. The energy bound controls
the radial profile and the extra hard-sphere phase. -/
theorem translated_reference_width {k : Space3} (hk : k ∈ transverseRegion)
    (hE : |‖k‖ ^ 2 - ‖k + kickQ‖ ^ 2| ≤ 1 / 320000) {t h : ℝ} {m : ℤ}
    (hturn : |t * (‖k‖ ^ 2 - ‖k + kickQ‖ ^ 2) - 2 * Real.pi * m| ≤ h) :
    ‖shellReference t k - shellReference t (k + kickQ)‖ ≤ h + 0.0001 := by
  let r := ‖k‖
  let s := ‖k + kickQ‖
  obtain ⟨hr, hs⟩ := transverse_kick_norm hk
  change |r - 1/4| ≤ _ at hr
  change |s - 1/4| ≤ _ at hs
  change |r ^ 2 - s ^ 2| ≤ _ at hE
  have hdiff : |r - s| ≤ (1 / 140000) := by
    have hsum : 7 / 16 ≤ |r + s| :=
      le_trans (by linarith [(abs_le.mp hr).1, (abs_le.mp hs).1]) (le_abs_self _)
    rw [sq_sub_sq, abs_mul] at hE
    linarith only [hE, mul_le_mul_of_nonneg_left hsum (abs_nonneg (r-s))]
  have hn : ‖shellBeam k‖ ≤ 1 := by
    change ‖((max 0 (1 - (8 * r - 2) ^ 2) ^ 3 : ℝ) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), max_eq_right (profile_one hr).1]
    exact pow_le_one₀ (profile_one hr).1 (profile_one hr).2
  have hshape : ‖shellBeam k - shellBeam (k + kickQ)‖ ≤ 12 / 140000 := by
    change ‖((max 0 (1 - (8 * r - 2) ^ 2) ^ 3 : ℝ) : ℂ) -
      ((max 0 (1 - (8 * s - 2) ^ 2) ^ 3 : ℝ) : ℂ)‖ ≤ _
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      max_eq_right (profile_one hr).1, max_eq_right (profile_one hs).1]
    refine (cube_change (profile_one hr) (profile_one hs)).trans ?_
    have hsum : |(8*r-2) + (8*s-2)| ≤ 1 / 2 := by
      rw [abs_le] at hr hs ⊢
      constructor <;> linarith
    rw [show (1 - (8*r-2)^2) - (1 - (8*s-2)^2) =
        8 * (s-r) * ((8*r-2) + (8*s-2)) by ring,
      abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_sub_comm s r]
    refine le_trans (b := (8 : ℝ) * (1 / 140000) * (1 / 2) * 3) ?_ (by norm_num)
    gcongr
  have hp : ‖ph (-(r ^ 2 * t + 2*r)) - ph (-(s ^ 2 * t + 2*s))‖ ≤ h + 2 / 140000 := by
    rw [← ph_turn (-(r ^ 2 * t + 2*r)) m]
    apply (norm_ph_sub_le _ _).trans
    change |t * (r ^ 2 - s ^ 2) - 2 * Real.pi * m| ≤ _ at hturn
    rw [abs_le] at hturn hdiff ⊢
    constructor <;> linarith only [hturn.1, hturn.2, hdiff.1, hdiff.2]
  rw [shellReference_eq, shellReference_eq]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (ph (-(s ^ 2 * t + 2*s)) * shellBeam k) _).trans ?_
  change ‖ph (-(r ^ 2 * t + 2*r)) * shellBeam k - _‖ +
    ‖_ - ph (-(s ^ 2 * t + 2*s)) * shellBeam (k + kickQ)‖ ≤ _
  rw [← sub_mul, ← mul_sub, norm_mul, norm_mul, norm_ph, one_mul]
  linarith only [hshape, (mul_le_of_le_one_right (norm_nonneg _) hn).trans hp]

/-- With the original energy cut and phase tolerance of 0.01 radians,
the two reference amplitudes differ by at most 0.0101. -/
theorem translated_reference_mod {k : Space3} (hk : k ∈ transverseRegion)
    (hE : |‖k‖ ^ 2 - ‖k + kickQ‖ ^ 2| ≤ 0.00000283) {t : ℝ} {m : ℤ}
    (hturn : |t * (‖k‖ ^ 2 - ‖k + kickQ‖ ^ 2) - 2 * Real.pi * m| ≤ 0.01) :
    ‖shellReference t k - shellReference t (k + kickQ)‖ ≤ 0.0101 :=
  (translated_reference_width hk (by linarith only [hE]) hturn).trans (by norm_num)

/-- Small change of kinetic and scattering phase across the paired modes. -/
theorem translated_reference {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1000000000)
    {k : Space3} (hk : k ∈ kickWindow) :
    ‖shellReference t k - shellReference t (k + kickQ)‖ ≤ 0.011 := by
  have he := kickWindow_energy hk
  refine le_trans (translated_reference_mod (kickWindow_subset hk) (by linarith)
    (t := t) (m := 0) ?_) (by norm_num)
  rw [Int.cast_zero, mul_zero, sub_zero, abs_mul, abs_of_nonneg ht]
  exact (mul_le_mul hu he (abs_nonneg _) (by norm_num)).trans (by norm_num)

private theorem reference_comparison (t : ℝ) :
    ∃ hm : MemLp (shellReference t) 2 volume,
      ‖sphereMeasurement t shellInput - hm.toLp (shellReference t)‖ = shellDistance t := by
  let S := hardSphere 1 (by norm_num)
  have hr := S.core_lt_ofShortRange
  have hd := S.tail_ofShortRange
  have hθ := isPacket_outMomenta hr hd shellBeam_isPacket
  obtain ⟨hm, _, he⟩ := measuredFlight_comparison hr hd (by norm_num : (0 : ℝ) < 1)
    shellInput hθ.memLp t
  rw [← scatteringOperator_toLp hr hd shellBeam_isPacket] at he
  exact ⟨hm, he⟩

/-- The outgoing reference is square integrable at every flight time. -/
lemma shellReference_memLp (t : ℝ) : MemLp (shellReference t) 2 volume :=
  (reference_comparison t).choose

/-- The comparison in the rotating frame measures exactly the same
distance as the two momentum amplitudes in the laboratory frame. -/
theorem shellReference_distance (t : ℝ) :
    ‖sphereMeasurement t shellInput - (shellReference_memLp t).toLp (shellReference t)‖ =
      shellDistance t :=
  (reference_comparison t).choose_spec

/-- From time 10⁸ onwards the integrated squared discrepancy from the
outgoing reference is small even on the scale of the narrow window. -/
theorem translated_settling {t : ℝ} (ht : 100000000 ≤ t) {g : SquareIntegrable}
    (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) :
    MemLp (shellReference t) 2 volume ∧
    (∫ k, ‖sphereMeasurement t g k - shellReference t k‖ ^ 2) ≤ 2 / 10 ^ 18 := by
  let S := hardSphere 1 (by norm_num)
  let x := sphereMeasurement t g
  let y := sphereMeasurement t shellInput
  have hr := S.core_lt_ofShortRange
  have hd := S.tail_ofShortRange
  have hm := shellReference_memLp t
  let z := hm.toLp (shellReference t)
  have he' : ‖y - z‖ = shellDistance t := shellReference_distance t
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
