/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.PacketBell

/-!
# How far a detuned Bragg pulse is from the ideal one

## Overview

A square pulse with the detuning `Δ` and the Rabi frequency `Ω` turns the Bloch vector of an atom about a tilted axis. Here
`a = Δ/Ω` is the tilt and `s = Ωt` the area. The measurement after a `π/2` pulse is given by the vector `(b, c, d)`: the bias `b`,
and the turn `c + id` of the coherence, which are `0` and `1` for the ideal pulse. It obeys `b' = -c`, `c' = b - ad`, `d' = ac`.

## Key results

* `turn_pulse_eq`, `bias_pulse_eq` : bias and turn of a square pulse in `a` and `s`.
* `cos_le_rotB` : the tilt only slows down the way of the vector from the pole.
* `norm_rotZ_sub_le` : **the turn after a `π/2` pulse changes by at most the change of `Δ/Ω`**, and the constant `1` is the best.
* `rotB_nonneg`, `rotB_le` : the bias after a `π/2` pulse lies between `0` and `(Δ/Ω)²`.
* `one_sub_re_mul_le`, `abs_im_mul_le` : **two atoms with opposite detunings** lose only the fourth order of `Δ/Ω`.
* `mirror_miss_le` : a `π` pulse misses at most the share `(Δ/Ω)²` of the atoms.
-/

namespace PhyslibColdAtoms.Scattering

open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bragg PhyslibQuantumMechanics.Rabi
open scoped ComplexConjugate

/-! ## A. The vector of a tilted pulse -/

/-- The generalised Rabi frequency in units of `Ω`. -/
noncomputable def tilt (a : ℝ) : ℝ := Real.sqrt (1 + a ^ 2)

/-- The real part of the turn. -/
noncomputable def rotC (a s : ℝ) : ℝ := Real.sin (tilt a * s) / tilt a

/-- The imaginary part of the turn. -/
noncomputable def rotD (a s : ℝ) : ℝ := a * (1 - Real.cos (tilt a * s)) / tilt a ^ 2

/-- The bias. -/
noncomputable def rotB (a s : ℝ) : ℝ := (a ^ 2 + Real.cos (tilt a * s)) / tilt a ^ 2

lemma tilt_sq (a : ℝ) : tilt a ^ 2 = 1 + a ^ 2 := Real.sq_sqrt (by positivity)

lemma one_le_tilt (a : ℝ) : 1 ≤ tilt a := Real.one_le_sqrt.2 (by linarith [sq_nonneg a])

lemma tilt_pos (a : ℝ) : 0 < tilt a := one_pos.trans_le (one_le_tilt a)

lemma tilt_le (a : ℝ) : tilt a ≤ 1 + a ^ 2 / 2 := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [sq_nonneg (a ^ 2)]

lemma rot_unit (a s : ℝ) : rotB a s ^ 2 + rotC a s ^ 2 + rotD a s ^ 2 = 1 := by
  have h0 := (tilt_pos a).ne'
  have h1 := tilt_sq a
  have h2 := Real.sin_sq_add_cos_sq (tilt a * s)
  rw [rotB, rotC, rotD]
  generalize Real.sin (tilt a * s) = S at *
  generalize Real.cos (tilt a * s) = C at *
  have e : ((a ^ 2 + C) / tilt a ^ 2) ^ 2 + (S / tilt a) ^ 2 + (a * (1 - C) / tilt a ^ 2) ^ 2 =
      ((a ^ 2 + C) ^ 2 + S ^ 2 * tilt a ^ 2 + (a * (1 - C)) ^ 2) / (tilt a ^ 2) ^ 2 := by field_simp
  have h3 : (0 : ℝ) < 1 + a ^ 2 := by positivity
  rw [e, h1, div_eq_one_iff_eq (by positivity)]
  have : S ^ 2 = 1 - C ^ 2 := by linarith
  rw [this]; ring

lemma hasDerivAt_rot (a s : ℝ) : HasDerivAt (rotB a) (-rotC a s) s ∧ HasDerivAt (rotC a) (rotB a s - a * rotD a s) s ∧
    HasDerivAt (rotD a) (a * rotC a s) s := by
  have h0 := (tilt_pos a).ne'
  have h1 := tilt_sq a
  have hl : HasDerivAt (fun s => tilt a * s) (tilt a) s := by simpa using (hasDerivAt_id s).const_mul (tilt a)
  have hs := hl.sin
  have hc := hl.cos
  have h3 : (1 + a ^ 2 : ℝ) ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · refine ((hc.const_add (a ^ 2)).div_const (tilt a ^ 2)).congr_deriv ?_
    rw [rotC]; field_simp
  · refine (hs.div_const (tilt a)).congr_deriv ?_
    rw [rotB, rotD, h1]; field_simp; ring
  · refine (((hc.const_sub 1).const_mul a).div_const (tilt a ^ 2)).congr_deriv ?_
    rw [rotC]; field_simp

/-- `sin(wx) ≤ w sin x` for `w ≥ 1` up to a quarter turn. -/
lemma abs_sin_mul_le {w x : ℝ} (hw : 1 ≤ w) (hx : 0 ≤ x) (hx' : x ≤ Real.pi / 2) : |Real.sin (w * x)| ≤ w * Real.sin x := by
  have hπ := Real.pi_pos
  have hw0 : 0 < w := one_pos.trans_le hw
  rcases le_total (w * x) (Real.pi / 2) with h | h
  · have hs : 0 ≤ Real.sin (w * x) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
    rw [abs_of_nonneg hs]
    have m1 : w * x ∈ Set.Icc 0 Real.pi := ⟨by positivity, by linarith⟩
    have m2 : (0 : ℝ) ∈ Set.Icc 0 Real.pi := ⟨le_rfl, hπ.le⟩
    have p1 : (0 : ℝ) ≤ 1 / w := by positivity
    have p2 : (0 : ℝ) ≤ 1 - 1 / w := sub_nonneg.2 ((div_le_one hw0).2 hw)
    have h1 := strictConcaveOn_sin_Icc.concaveOn.2 m1 m2 p1 p2 (by ring)
    simp only [smul_eq_mul, Real.sin_zero, mul_zero, add_zero] at h1
    have h2 : 1 / w * (w * x) = x := by field_simp
    rw [h2] at h1
    calc Real.sin (w * x) = w * (1 / w * Real.sin (w * x)) := by field_simp
      _ ≤ w * Real.sin x := by gcongr
  · refine (Real.abs_sin_le_one _).trans ?_
    have h1 := Real.mul_le_sin hx hx'
    calc (1 : ℝ) = 2 / Real.pi * (Real.pi / 2) := by field_simp
      _ ≤ 2 / Real.pi * (w * x) := by gcongr
      _ = w * (2 / Real.pi * x) := by ring
      _ ≤ w * Real.sin x := by gcongr

/-- The tilt only slows down the way of the vector from the pole. -/
lemma cos_le_rotB (a : ℝ) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ Real.pi / 2) : Real.cos s ≤ rotB a s := by
  have hπ := Real.pi_pos
  have h0 := tilt_pos a
  have h1 := tilt_sq a
  have h2 := abs_sin_mul_le (one_le_tilt a) (by linarith : 0 ≤ s / 2) (by linarith)
  have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
  rw [sq_abs, mul_pow] at h3
  have e1 : Real.cos s = 1 - 2 * Real.sin (s / 2) ^ 2 := by
    have := Real.cos_two_mul' (s / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at this
    rw [this, Real.cos_sq']; ring
  have e2 : Real.cos (tilt a * s) = 1 - 2 * Real.sin (tilt a * (s / 2)) ^ 2 := by
    have := Real.cos_two_mul' (tilt a * (s / 2))
    rw [show 2 * (tilt a * (s / 2)) = tilt a * s by ring] at this
    rw [this, Real.cos_sq']; ring
  rw [rotB, le_div_iff₀ (by positivity), e1, e2]
  nlinarith

/-- **The vector after the area `s ≤ π/2` changes by at most `|a - b|(1 - cos s)`.** -/
theorem rot_sub_le (a b : ℝ) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ Real.pi / 2) :
    Real.sqrt ((rotB a s - rotB b s) ^ 2 + (rotC a s - rotC b s) ^ 2 + (rotD a s - rotD b s) ^ 2) ≤
      |a - b| * (1 - Real.cos s) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun s => (rotB a s - rotB b s) ^ 2 + (rotC a s - rotC b s) ^ 2 + (rotD a s - rotD b s) ^ 2 :=
    ⟨_, rfl⟩
  have F0 : ∀ s, 0 ≤ F s := fun s => by rw [hF]; positivity
  have dF : ∀ s, HasDerivAt F (2 * (a - b) * ((rotD a s - rotD b s) * rotC b s - (rotC a s - rotC b s) * rotD b s)) s := fun s => by
    obtain ⟨x1, x2, x3⟩ := hasDerivAt_rot a s
    obtain ⟨y1, y2, y3⟩ := hasDerivAt_rot b s
    rw [hF]
    refine ((((x1.sub y1).pow 2).add ((x2.sub y2).pow 2)).add ((x3.sub y3).pow 2)).congr_deriv ?_
    simp only [Pi.sub_apply]
    push_cast
    ring
  obtain ⟨h, hh⟩ : ∃ h : ℝ → ℝ, h = fun s => Real.sqrt (F s + ε ^ 2) - |a - b| * (1 - Real.cos s) := ⟨_, rfl⟩
  have pos : ∀ s, 0 < F s + ε ^ 2 := fun s => by have := F0 s; positivity
  have dh : ∀ s, HasDerivAt h (2 * (a - b) * ((rotD a s - rotD b s) * rotC b s - (rotC a s - rotC b s) * rotD b s) /
      (2 * Real.sqrt (F s + ε ^ 2)) - |a - b| * Real.sin s) s := fun s => by
    rw [hh]
    refine (((dF s).add_const (ε ^ 2)).sqrt (pos s).ne').sub ?_
    refine (((Real.hasDerivAt_cos s).const_sub 1).const_mul |a - b|).congr_deriv (by ring)
  have mono : AntitoneOn h (Set.Icc 0 (Real.pi / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun s _ => (dh s).continuousAt.continuousWithinAt)
      (fun s _ => (dh s).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [interior_Icc] at hs
    rw [(dh s).deriv, sub_nonpos, div_le_iff₀ (by have := Real.sqrt_pos.2 (pos s); positivity)]
    have sn : 0 ≤ Real.sin s := Real.sin_nonneg_of_nonneg_of_le_pi hs.1.le (by linarith [hs.2, Real.pi_pos])
    -- the part of the vector outside the axis
    have k1 : rotC b s ^ 2 + rotD b s ^ 2 ≤ Real.sin s ^ 2 := by
      have c1 := cos_le_rotB b hs.1.le hs.2.le
      have c2 : 0 ≤ Real.cos s := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [hs.1, Real.pi_pos]) hs.2.le
      have c3 := pow_le_pow_left₀ c2 c1 2
      have c4 := rot_unit b s
      have c5 := Real.sin_sq_add_cos_sq s
      linarith
    have k2 : (rotC a s - rotC b s) ^ 2 + (rotD a s - rotD b s) ^ 2 ≤ F s + ε ^ 2 := by
      rw [hF]; nlinarith [sq_nonneg (rotB a s - rotB b s), sq_nonneg ε]
    have k3 : |(rotD a s - rotD b s) * rotC b s - (rotC a s - rotC b s) * rotD b s| ≤ Real.sqrt (F s + ε ^ 2) * Real.sin s := by
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt (pos s).le]
      refine le_trans ?_ (mul_le_mul k2 k1 (by positivity) (pos s).le)
      nlinarith [sq_nonneg ((rotC a s - rotC b s) * rotC b s + (rotD a s - rotD b s) * rotD b s)]
    have k4 := mul_le_mul_of_nonneg_left k3 (abs_nonneg (a - b))
    rw [← abs_mul] at k4
    have := (le_abs_self _).trans k4
    linarith
  have h1 := mono ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hs, hs'⟩ hs
  have h2 : h 0 = ε := by
    rw [hh, hF]
    simp only [rotB, rotC, rotD, mul_zero, Real.cos_zero, Real.sin_zero, sub_self, zero_div, tilt_sq]
    have e : ∀ a : ℝ, (a ^ 2 + 1) / (1 + a ^ 2) = 1 := fun a => by rw [add_comm]; exact div_self (by positivity)
    rw [e, e]
    simp [Real.sqrt_sq hε.le]
  have h3 : Real.sqrt (F s) ≤ Real.sqrt (F s + ε ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
  rw [h2, hh] at h1
  rw [hF] at h3 h1
  dsimp only at h1 h3
  linarith

/-! ## B. A quarter turn -/

/-- The turn of the coherence after a `π/2` pulse with `a = Δ/Ω`. -/
noncomputable def rotZ (a : ℝ) : ℂ := ⟨rotC a (Real.pi / 2), rotD a (Real.pi / 2)⟩

/-- **The turn changes by at most the change of `Δ/Ω`.** -/
theorem norm_rotZ_sub_le (a b : ℝ) : ‖rotZ a - rotZ b‖ ≤ |a - b| := by
  have h := rot_sub_le a b (by positivity) (le_refl (Real.pi / 2))
  rw [Real.cos_pi_div_two, sub_zero, mul_one] at h
  refine le_trans ?_ h
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  refine Real.sqrt_le_sqrt ?_
  simp only [rotZ, Complex.sub_re, Complex.sub_im]
  linarith [sq_nonneg (rotB a (Real.pi / 2) - rotB b (Real.pi / 2))]

lemma rotZ_neg (a : ℝ) : rotZ (-a) = conj (rotZ a) := by
  apply Complex.ext <;> simp [rotZ, rotC, rotD, tilt, neg_div]

lemma normSq_rotZ (a : ℝ) : Complex.normSq (rotZ a) = 1 - rotB a (Real.pi / 2) ^ 2 := by
  have := rot_unit a (Real.pi / 2)
  rw [Complex.normSq_apply]
  simp only [rotZ]
  linarith

lemma norm_rotZ_le (a : ℝ) : ‖rotZ a‖ ≤ 1 := by
  have := normSq_rotZ a
  rw [Complex.normSq_eq_norm_sq] at this
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 (by nlinarith [sq_nonneg (rotB a (Real.pi / 2))])

lemma rotB_nonneg (a : ℝ) : 0 ≤ rotB a (Real.pi / 2) := by
  have := cos_le_rotB a (by positivity) (le_refl (Real.pi / 2))
  rwa [Real.cos_pi_div_two] at this

lemma rotB_le_one (a s : ℝ) : rotB a s ≤ 1 := by
  have := rot_unit a s
  exact (abs_le.1 ((sq_le_one_iff_abs_le_one _).1 (by nlinarith [sq_nonneg (rotC a s), sq_nonneg (rotD a s)]))).2

/-- The bias is of second order. -/
lemma rotB_le (a : ℝ) : rotB a (Real.pi / 2) ≤ a ^ 2 := by
  rcases le_total 1 (a ^ 2) with h | h
  · exact (rotB_le_one _ _).trans h
  · have hπ := Real.pi_pos
    have h1 := one_le_tilt a
    have h2 : tilt a ≤ 3 / 2 := (tilt_le a).trans (by linarith)
    have h3 : Real.cos (tilt a * (Real.pi / 2)) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith) (by nlinarith)
    rw [rotB, tilt_sq, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (a ^ 2)]

/-- Two atoms: the loss of the common coherence is of fourth order, up to the square of the sum of the detunings. -/
theorem one_sub_re_mul_le (a b : ℝ) : 0 ≤ 1 - (rotZ a * rotZ b).re ∧ 1 - (rotZ a * rotZ b).re ≤
    (rotB a (Real.pi / 2) ^ 2 + rotB b (Real.pi / 2) ^ 2) / 2 + (a + b) ^ 2 / 2 := by
  constructor
  · have h1 := Complex.re_le_norm (rotZ a * rotZ b)
    rw [norm_mul] at h1
    have := (mul_le_of_le_one_right (norm_nonneg (rotZ a)) (norm_rotZ_le b)).trans (norm_rotZ_le a)
    linarith
  · have h1 := norm_rotZ_sub_le a (-b)
    rw [rotZ_neg, sub_neg_eq_add] at h1
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [sq_abs, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub, normSq_rotZ, Complex.normSq_conj, normSq_rotZ,
      Complex.conj_conj] at h2
    linarith

lemma abs_im_mul_le (a b : ℝ) : |(rotZ a * rotZ b).im| ≤ |a + b| := by
  have h1 := norm_rotZ_sub_le a (-b)
  rw [rotZ_neg, sub_neg_eq_add] at h1
  have e : (rotZ a * rotZ b).im = ((rotZ a - conj (rotZ b)) * rotZ b).im := by
    rw [sub_mul, Complex.sub_im, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_im, sub_zero]
  rw [e]
  refine (Complex.abs_im_le_norm _).trans ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (norm_rotZ_le b)).trans h1

/-! ## C. Square pulses -/

section Pulse

variable {Ω : ℝ} (hΩ : 0 < Ω) (Δ φ t : ℝ)
include hΩ

lemma rabiFreq_eq : rabiFreq Ω Δ = Ω * tilt (Δ / Ω) := by
  rw [rabiFreq, tilt, ← Real.sqrt_sq hΩ.le, ← Real.sqrt_mul (sq_nonneg Ω), Real.sqrt_sq hΩ.le]
  congr 1; field_simp

/-- The bias of a square pulse. -/
lemma bias_pulse_eq : pulseBias (pulse Ω Δ φ t) = rotB (Δ / Ω) (Ω * t) := by
  have h0 := (tilt_pos (Δ / Ω)).ne'
  have h1 := tilt_sq (Δ / Ω)
  have e : ∀ x : ℝ, 2 * Real.sin (x / 2) ^ 2 = 1 - Real.cos x := fun x => by
    have := Real.cos_two_mul' (x / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at this
    rw [this, Real.cos_sq']; ring
  rw [bias_pulse hΩ, mul_right_comm, e, rabiFreq_eq hΩ, rotB, show Ω * tilt (Δ / Ω) * t = tilt (Δ / Ω) * (Ω * t) by ring]
  generalize Real.cos (tilt (Δ / Ω) * (Ω * t)) = C
  have e2 : Δ / (Ω * tilt (Δ / Ω)) = Δ / Ω / tilt (Δ / Ω) := by rw [div_div]
  rw [e2]
  generalize Δ / Ω = a at *
  rw [div_pow, h1]
  have : (1 + a ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- The turn of a square pulse. -/
lemma turn_pulse_eq : pulseTurn (pulse Ω Δ φ t) =
    pulseTurn (splitter φ) * (⟨rotC (Δ / Ω) (Ω * t), rotD (Δ / Ω) (Ω * t)⟩ : ℂ) := by
  have h0 := (tilt_pos (Δ / Ω)).ne'
  have h1 := tilt_sq (Δ / Ω)
  have e : ∀ x : ℝ, 2 * Real.sin (x / 2) ^ 2 = 1 - Real.cos x := fun x => by
    have := Real.cos_two_mul' (x / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at this
    rw [this, Real.cos_sq']; ring
  have hΩ' := hΩ.ne'
  rw [turn_pulse, rabiFreq_eq hΩ, show Ω * tilt (Δ / Ω) * t = tilt (Δ / Ω) * (Ω * t) by ring]
  congr 1
  have e1 : Ω / (Ω * tilt (Δ / Ω)) * Real.sin (tilt (Δ / Ω) * (Ω * t)) = rotC (Δ / Ω) (Ω * t) := by
    rw [rotC]; field_simp
  have e2 : 2 * (Ω / (Ω * tilt (Δ / Ω))) * (Δ / (Ω * tilt (Δ / Ω))) * Real.sin (tilt (Δ / Ω) * (Ω * t) / 2) ^ 2 =
      rotD (Δ / Ω) (Ω * t) := by
    rw [rotD, ← e]; field_simp
  rw [e1, e2]
  apply Complex.ext <;> simp

end Pulse

/-! ## D. A half turn -/

/-- The share of the atoms that a `π` pulse misses, `1 - sin²(πw/2)/w²` with `w = √(1 + a²)`, is at most `a²`. -/
theorem mirror_miss_le (a : ℝ) : 1 - rotC a (Real.pi / 2) ^ 2 ≤ a ^ 2 := by
  rcases le_total 1 (a ^ 2) with h | h
  · linarith [sq_nonneg (rotC a (Real.pi / 2))]
  · have hπ := Real.pi_pos
    have h3 := Real.abs_cos_sub_cos_le (tilt a * (Real.pi / 2)) (Real.pi / 2)
    have h1 := one_le_tilt a
    have h2 := tilt_le a
    rw [Real.cos_pi_div_two, sub_zero, abs_of_nonneg (a := tilt a * (Real.pi / 2) - Real.pi / 2) (by nlinarith)] at h3
    have h4 : |Real.cos (tilt a * (Real.pi / 2))| ≤ a ^ 2 := by nlinarith [Real.pi_le_four, sq_nonneg a]
    have h5 := pow_le_pow_left₀ (abs_nonneg _) h4 2
    rw [sq_abs, Real.cos_sq'] at h5
    rw [rotC, div_pow, tilt_sq, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    nlinarith

end PhyslibColdAtoms.Scattering
