/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.PairMomentum
import PhyslibColdAtoms.Scattering.DetunedPulses

/-!
# A Bell test in which every pulse is a real one

## Overview

A pair flies apart, meets a mirror pulse, flies on and meets the splitting pulse. All pulses are square Bragg pulses with a Doppler
shift. For an atom with a given momentum the whole sequence is one `2 × 2` matrix, so the counts are those of `PacketBell` with
matrices that depend on the total momentum `P` and the offset `x`.

## Key results

* `mirror_facts` : a mirror pulse with a flight after it, against the ideal one.
* `bias_mul_le`, `norm_turn_mul_sub_le` : what the mirror does to the measurement.
* `chsh_point_ge` : **the price of real pulses for one momentum of the atoms**.
* `labelPulseCorr`, `label_chsh_ge` : the same for all momenta together.

## Hypotheses

The pair is found only in the two selected pairs of momenta. Atoms with one momentum of each pair are left out.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Bragg PhyslibQuantumMechanics.Rabi
open scoped ComplexConjugate Topology

/-! ## A. The mirror -/

section Mirror

variable {S T : Matrix (Fin 2) (Fin 2) ℂ}

/-- The measurement after a splitting pulse `S` and a matrix `T` before it. -/
lemma bias_turn_mul (hS : S ∈ Matrix.unitaryGroup (Fin 2) ℂ) (T : Matrix (Fin 2) (Fin 2) ℂ) :
    pulseBias (S * T) = pulseBias S * (Complex.normSq (T 0 0) - Complex.normSq (T 1 0)) +
        2 * (conj (T 0 0) * T 1 0 * pulseTurn S).re ∧
      pulseTurn (S * T) = conj (T 0 0) * (pulseBias S * T 0 1 + pulseTurn S * T 1 1) +
        conj (T 1 0) * (conj (pulseTurn S) * T 0 1 - pulseBias S * T 1 1) := by
  obtain ⟨a1, a2, a3, -⟩ := column_facts hS
  have hA : Complex.normSq (S 0 1) - Complex.normSq (S 1 1) = -pulseBias S := by rw [pulseBias]; linarith
  constructor
  · rw [← Complex.ofReal_inj]
    have e : ∀ z : ℂ, ((2 * z.re : ℝ) : ℂ) = z + conj z := fun z => by rw [Complex.add_conj]
    have hA' : (Complex.normSq (S 0 1) : ℂ) - Complex.normSq (S 1 1) = -(pulseBias S : ℂ) := by exact_mod_cast hA
    have hB' : (pulseBias S : ℂ) = Complex.normSq (S 0 0) - Complex.normSq (S 1 0) := by rw [pulseBias]; push_cast; ring
    rw [Complex.ofReal_add, e, pulseBias]
    push_cast
    simp only [Matrix.mul_apply, Fin.sum_univ_two, ← Complex.mul_conj, map_add, map_mul, map_sub, Complex.conj_conj, pulseTurn] at *
    linear_combination (T 1 0 * conj (T 1 0)) * hA' - (T 0 0 * conj (T 0 0)) * hB'
  · have hA' : (Complex.normSq (S 0 1) : ℂ) - Complex.normSq (S 1 1) = -(pulseBias S : ℂ) := by exact_mod_cast hA
    have hB' : (pulseBias S : ℂ) = Complex.normSq (S 0 0) - Complex.normSq (S 1 0) := by rw [pulseBias]; push_cast; ring
    simp only [Matrix.mul_apply, Fin.sum_univ_two, ← Complex.mul_conj, map_add, map_mul, map_sub, Complex.conj_conj, pulseTurn] at *
    linear_combination (conj (T 1 0) * T 1 1) * hA' - (conj (T 0 0) * T 0 1) * hB'

/-- A matrix that swaps the two momenta up to the amplitude `ζ`, with the phase `e` between the two ways. -/
structure IsMirror (T : Matrix (Fin 2) (Fin 2) ℂ) (ζ : ℝ) (e : ℂ) : Prop where
  nonneg : 0 ≤ ζ
  le_one : ζ ≤ 1
  zero : ‖T 0 0‖ ≤ ζ
  one : ‖T 1 1‖ ≤ ζ
  up : ‖T 1 0‖ ≤ 1
  down : ‖T 0 1‖ ≤ 1
  phase : ‖conj (T 1 0) * T 0 1 - e‖ ≤ ζ ^ 2

lemma bias_mul_le {ζ : ℝ} {e : ℂ} (hS : S ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hT : IsMirror T ζ e) :
    |pulseBias (S * T)| ≤ |pulseBias S| + 2 * ζ := by
  rw [(bias_turn_mul hS T).1]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hT.zero.trans hT.le_one) 2
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hT.up 2
    rw [← Complex.normSq_eq_norm_sq] at h1 h2
    rw [abs_le]
    constructor <;> nlinarith [Complex.normSq_nonneg (T 0 0), Complex.normSq_nonneg (T 1 0)]
  · rw [abs_mul, abs_two]
    refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ?_) two_pos.le
    rw [norm_mul, norm_mul, RCLike.norm_conj]
    have h1 := mul_le_mul hT.zero hT.up (norm_nonneg _) hT.nonneg
    have h2 := mul_le_mul h1 (norm_turn_le hS) (norm_nonneg _) (mul_nonneg hT.nonneg zero_le_one)
    linarith

lemma norm_turn_mul_sub_le {ζ : ℝ} {e : ℂ} (hS : S ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hT : IsMirror T ζ e) :
    ‖pulseTurn (S * T) - conj (pulseTurn S) * e‖ ≤ 2 * ζ ^ 2 + 2 * |pulseBias S| * ζ := by
  have h0 := hT.nonneg
  have eq : pulseTurn (S * T) - conj (pulseTurn S) * e = (pulseBias S : ℂ) * (conj (T 0 0) * T 0 1) +
      conj (T 0 0) * T 1 1 * pulseTurn S + conj (pulseTurn S) * (conj (T 1 0) * T 0 1 - e) -
        (pulseBias S : ℂ) * (conj (T 1 0) * T 1 1) := by rw [(bias_turn_mul hS T).2]; ring
  have ht := norm_turn_le hS
  have n1 : ‖(pulseBias S : ℂ) * (conj (T 0 0) * T 0 1)‖ ≤ |pulseBias S| * (ζ * 1) := by
    rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hT.zero hT.down (norm_nonneg _) h0) (abs_nonneg _)
  have n2 : ‖conj (T 0 0) * T 1 1 * pulseTurn S‖ ≤ ζ * ζ * 1 := by
    rw [norm_mul, norm_mul, RCLike.norm_conj]
    exact mul_le_mul (mul_le_mul hT.zero hT.one (norm_nonneg _) h0) ht (norm_nonneg _) (by positivity)
  have n3 : ‖conj (pulseTurn S) * (conj (T 1 0) * T 0 1 - e)‖ ≤ 1 * ζ ^ 2 := by
    rw [norm_mul, RCLike.norm_conj]
    exact mul_le_mul ht hT.phase (norm_nonneg _) zero_le_one
  have n4 : ‖(pulseBias S : ℂ) * (conj (T 1 0) * T 1 1)‖ ≤ |pulseBias S| * (1 * ζ) := by
    rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hT.up hT.one (norm_nonneg _) zero_le_one) (abs_nonneg _)
  rw [eq]
  have k1 := norm_sub_le ((pulseBias S : ℂ) * (conj (T 0 0) * T 0 1) + conj (T 0 0) * T 1 1 * pulseTurn S +
    conj (pulseTurn S) * (conj (T 1 0) * T 0 1 - e)) ((pulseBias S : ℂ) * (conj (T 1 0) * T 1 1))
  have k2 := norm_add₃_le (a := (pulseBias S : ℂ) * (conj (T 0 0) * T 0 1)) (b := conj (T 0 0) * T 1 1 * pulseTurn S)
    (c := conj (pulseTurn S) * (conj (T 1 0) * T 0 1 - e))
  linarith

/-- **A real mirror pulse and the flight after it**, with the phases `d₀`, `d₁` of the two momenta. -/
theorem mirror_facts {Ω : ℝ} (hΩ : 0 < Ω) (Δ χ : ℝ) {d₀ d₁ : ℂ} (h₀ : ‖d₀‖ = 1) (h₁ : ‖d₁‖ = 1) :
    ∃ ζ : ℝ, ζ ≤ |Δ / Ω| ∧ IsMirror (!![d₀, 0; 0, d₁] * pulse Ω Δ χ (Real.pi / Ω)) ζ (conj d₁ * d₀ * ph (-(2 * χ))) := by
  obtain ⟨s, hs⟩ : ∃ s, s = rotC (Δ / Ω) (Real.pi / 2) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = pulse Ω Δ χ (Real.pi / Ω) := ⟨_, rfl⟩
  have hU : M ∈ Matrix.unitaryGroup (Fin 2) ℂ := by rw [hM]; exact pulse_mem_unitaryGroup χ _ (by positivity)
  have hW := rabiFreq_eq hΩ Δ
  have h3 := (tilt_pos (Δ / Ω)).ne'
  have hΩ' := hΩ.ne'
  have es : Ω / rabiFreq Ω Δ * Real.sin (rabiFreq Ω Δ * (Real.pi / Ω) / 2) = s := by
    rw [hs, rotC, hW]
    have : Ω * tilt (Δ / Ω) * (Real.pi / Ω) / 2 = tilt (Δ / Ω) * (Real.pi / 2) := by field_simp
    rw [this]; field_simp
  have e10 : M 1 0 = -(Complex.I * ph χ * s) := by
    rw [hM, ← es]
    simp only [pulse, ps, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one]
    push_cast; ring
  have e01 : M 0 1 = -(Complex.I * ph (-χ) * s) := by
    rw [hM, ← es]
    simp only [pulse, ps, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one]
    push_cast; ring
  have n10 : ‖M 1 0‖ ^ 2 = s ^ 2 := by
    rw [e10, norm_neg, norm_mul, norm_mul, Complex.norm_I, norm_ph, Complex.norm_real, Real.norm_eq_abs, one_mul, one_mul, sq_abs]
  have n01 : ‖M 0 1‖ ^ 2 = s ^ 2 := by
    rw [e01, norm_neg, norm_mul, norm_mul, Complex.norm_I, norm_ph, Complex.norm_real, Real.norm_eq_abs, one_mul, one_mul, sq_abs]
  obtain ⟨a1, a2, -, -⟩ := column_facts hU
  simp only [Complex.normSq_eq_norm_sq] at a1 a2
  have hs1 : 0 ≤ 1 - s ^ 2 := by nlinarith [sq_nonneg ‖M 0 0‖]
  have t : ∀ i j, (!![d₀, 0; 0, d₁] * M) i j = ![d₀, d₁] i * M i j := fun i j => by
    fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hd : ∀ i, ‖![d₀, d₁] i‖ = 1 := fun i => by fin_cases i <;> simp [h₀, h₁]
  have hn : ∀ i j, ‖(!![d₀, 0; 0, d₁] * M) i j‖ = ‖M i j‖ := fun i j => by rw [t, norm_mul, hd, one_mul]
  rw [← hM]
  refine ⟨Real.sqrt (1 - s ^ 2), ?_, Real.sqrt_nonneg _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Real.sqrt_le_iff.2 ⟨abs_nonneg _, ?_⟩
    rw [sq_abs, hs]; exact mirror_miss_le _
  · exact Real.sqrt_le_one.2 (by linarith [sq_nonneg s])
  · rw [hn]; exact Real.le_sqrt_of_sq_le (by linarith)
  · rw [hn]; exact Real.le_sqrt_of_sq_le (by linarith)
  · rw [hn]; exact (sq_le_one_iff₀ (norm_nonneg _)).1 (by linarith)
  · rw [hn]; exact (sq_le_one_iff₀ (norm_nonneg _)).1 (by linarith)
  · rw [t, t, e10, e01, Real.sq_sqrt hs1]
    have e2 : ph (-(2 * χ)) = ph (-χ) * ph (-χ) := by rw [← ph_add]; congr 1; ring
    have e3 : conj (![d₀, d₁] 1 * -(Complex.I * ph χ * s)) * (![d₀, d₁] 0 * -(Complex.I * ph (-χ) * s)) -
        conj d₁ * d₀ * ph (-(2 * χ)) = -((1 - s ^ 2 : ℝ) : ℂ) * (conj d₁ * d₀ * ph (-(2 * χ))) := by
      rw [e2]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, conj_ph',
        Matrix.cons_val_fin_one]
      push_cast
      linear_combination (-(conj d₁ * d₀ * ph (-χ) * ph (-χ) * s ^ 2)) * Complex.I_sq
    rw [e3, norm_mul, norm_neg, norm_mul, norm_mul, RCLike.norm_conj, h₀, h₁, norm_ph, Complex.norm_real, Real.norm_of_nonneg hs1]
    simp

end Mirror

/-! ## B. One momentum of the atoms -/

section Point

lemma norm_add_sub_le {x y : ℂ} {m : ℝ} (hx : ‖x‖ ≤ m) (hy : ‖y‖ ≤ m) : ‖x + y‖ + ‖x - y‖ ≤ 2 * Real.sqrt 2 * m := by
  have hm : 0 ≤ m := (norm_nonneg _).trans hx
  have h1 := parallelogram_law_with_norm ℝ x y
  have h2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
  have h3 := pow_le_pow_left₀ (norm_nonneg _) hy 2
  refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt two_pos.le]
  nlinarith [sq_nonneg (‖x + y‖ - ‖x - y‖)]

/-- The CHSH sum of products of two turns moves by at most `2√2` times the errors of both. -/
lemma norm_chsh_sub_le {x₀ x₁ y₀ y₁ X₀ X₁ Y₀ Y₁ : ℂ} {d d' : ℝ} (hx₀ : ‖x₀ - X₀‖ ≤ d) (hx₁ : ‖x₁ - X₁‖ ≤ d) (hy₀ : ‖y₀ - Y₀‖ ≤ d')
    (hy₁ : ‖y₁ - Y₁‖ ≤ d') (n₀ : ‖y₀‖ ≤ 1) (n₁ : ‖y₁‖ ≤ 1) (N₀ : ‖X₀‖ ≤ 1) (N₁ : ‖X₁‖ ≤ 1) :
    ‖(x₀ * (y₀ + y₁) + x₁ * (y₀ - y₁)) - (X₀ * (Y₀ + Y₁) + X₁ * (Y₀ - Y₁))‖ ≤ 2 * Real.sqrt 2 * (d + d') := by
  have hd : 0 ≤ d := (norm_nonneg _).trans hx₀
  have e : (x₀ * (y₀ + y₁) + x₁ * (y₀ - y₁)) - (X₀ * (Y₀ + Y₁) + X₁ * (Y₀ - Y₁)) =
      ((x₀ - X₀) * (y₀ + y₁) + (x₁ - X₁) * (y₀ - y₁)) + (X₀ * ((y₀ - Y₀) + (y₁ - Y₁)) + X₁ * ((y₀ - Y₀) - (y₁ - Y₁))) := by ring
  rw [e]
  have k1 := norm_add_sub_le n₀ n₁
  have k2 := norm_add_sub_le hy₀ hy₁
  refine (norm_add_le _ _).trans ?_
  have l1 : ‖(x₀ - X₀) * (y₀ + y₁) + (x₁ - X₁) * (y₀ - y₁)‖ ≤ d * (‖y₀ + y₁‖ + ‖y₀ - y₁‖) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, mul_add]; gcongr
  have l2 : ‖X₀ * ((y₀ - Y₀) + (y₁ - Y₁)) + X₁ * ((y₀ - Y₀) - (y₁ - Y₁))‖ ≤
      ‖(y₀ - Y₀) + (y₁ - Y₁)‖ + ‖(y₀ - Y₀) - (y₁ - Y₁)‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) N₀) (mul_le_of_le_one_left (norm_nonneg _) N₁)
  have l3 := mul_le_mul_of_nonneg_left k1 hd
  linarith

lemma neg_le_chsh_bias {x₀ x₁ y₀ y₁ b b' : ℝ} (hx₀ : |x₀| ≤ b) (hx₁ : |x₁| ≤ b) (hy₀ : |y₀| ≤ b') (hy₁ : |y₁| ≤ b') :
    -(b ^ 2 + b' ^ 2) ≤ x₀ * (y₀ + y₁) + x₁ * (y₀ - y₁) := by
  have hb : 0 ≤ b := (abs_nonneg _).trans hx₀
  have k : |y₀ + y₁| + |y₀ - y₁| ≤ 2 * b' := by
    have := abs_le.1 hy₀; have := abs_le.1 hy₁
    rcases abs_cases (y₀ + y₁) with ⟨h, -⟩ | ⟨h, -⟩ <;> rcases abs_cases (y₀ - y₁) with ⟨h', -⟩ | ⟨h', -⟩ <;> rw [h, h'] <;> linarith
  have l : |x₀ * (y₀ + y₁) + x₁ * (y₀ - y₁)| ≤ b * (|y₀ + y₁| + |y₀ - y₁|) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, mul_add]; gcongr
  have := (abs_le.1 l).1
  nlinarith [mul_le_mul_of_nonneg_left k hb, sq_nonneg (b - b')]

/-- The CHSH sum of a fringe at the best phases. -/
lemma chsh_ph (Z : ℂ) (α : ℝ) : bellS (fun φA φB => -(2 * (ph (φA + φB) * Z).re)) α (α + Real.pi / 2) (3 * Real.pi / 4)
    (5 * Real.pi / 4) = 2 * Real.sqrt 2 * (2 * (ph α * Z).re) := by
  have h0 : ph (Real.pi / 2) = Complex.I := by rw [ph]; push_cast; exact Complex.exp_pi_div_two_mul_I
  have hr : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
  have hq : ph (Real.pi / 4) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
    rw [ph, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have e1 : ph (3 * Real.pi / 4) = Complex.I * ph (Real.pi / 4) := by rw [← h0, ← ph_add]; congr 1; ring
  have e2 : ph (5 * Real.pi / 4) = Complex.I * Complex.I * ph (Real.pi / 4) := by
    rw [← h0, ← ph_add, ← ph_add]; congr 1; ring
  simp only [bellS, ph_add, h0, e1, e2, hq]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

/-- The part of the coherence that a phase turns away costs at most a share of what is missing already. -/
lemma im_cost {g : ℂ} {N θ κ : ℝ} (hκ : 0 < κ) (hg : 2 * ‖g‖ ≤ N) :
    2 * (|θ| * |g.im|) ≤ κ * (N - 2 * g.re) + θ ^ 2 * N / (2 * κ) := by
  have h1 : g.im ^ 2 = ‖g‖ ^ 2 - g.re ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have h2 := abs_le.1 (Complex.abs_re_le_norm g)
  have h3 : g.im ^ 2 ≤ (N / 2 - g.re) * N := by
    rw [h1]; nlinarith [norm_nonneg g]
  have hN : 0 ≤ N := by linarith [norm_nonneg g]
  have h4 : (2 * (|θ| * |g.im|)) ^ 2 ≤ 4 * (κ * (N - 2 * g.re)) * (θ ^ 2 * N / (2 * κ)) := by
    have e : 4 * (κ * (N - 2 * g.re)) * (θ ^ 2 * N / (2 * κ)) = 4 * θ ^ 2 * ((N / 2 - g.re) * N) := by field_simp
    rw [e, mul_pow, mul_pow, sq_abs, sq_abs]
    nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg θ)]
  have h5 : 0 ≤ κ * (N - 2 * g.re) := mul_nonneg hκ.le (by linarith)
  have h6 : 0 ≤ θ ^ 2 * N / (2 * κ) := by positivity
  refine abs_le_of_sq_le_sq' ?_ (add_nonneg h5 h6) |>.2
  nlinarith [sq_nonneg (κ * (N - 2 * g.re) - θ ^ 2 * N / (2 * κ))]

/-- **What the real pulses cost in `S`**, for the detunings `a`, `b` of the two splitting pulses and `a'`, `b'` of the two mirror
pulses, each in units of its Rabi frequency. The first order, `a + b`, costs only its square. If the two atoms have opposite
detunings the splitting pulses cost the fourth order only. -/
noncomputable def pulsePrice (κ a b a' b' : ℝ) : ℝ :=
  Real.sqrt 2 * (1 + 1 / κ) * (a + b) ^ 2 + 33 / 2 * (a' ^ 2 + b' ^ 2) + 13 / 2 * (a ^ 4 + b ^ 4)

lemma pulsePrice_nonneg {κ : ℝ} (hκ : 0 < κ) (a b a' b' : ℝ) : 0 ≤ pulsePrice κ a b a' b' := by
  unfold pulsePrice; positivity

/-- The numbers for one atom. -/
lemma price_single {ζ β a a' : ℝ} (h0 : 0 ≤ ζ) (h1 : ζ ≤ |a'|) (h2 : 0 ≤ β) (h3 : β ≤ a ^ 2) :
    2 * Real.sqrt 2 * (2 * ζ ^ 2 + 2 * β * ζ) + (β + 2 * ζ) ^ 2 + Real.sqrt 2 * β ^ 2 ≤ 33 / 2 * a' ^ 2 + 13 / 2 * a ^ 4 := by
  have hr2 : Real.sqrt 2 ≤ 1.415 := Real.sqrt_le_iff.2 (by norm_num)
  have h4 := pow_le_pow_left₀ h0 h1 2
  rw [sq_abs] at h4
  have h5 := pow_le_pow_left₀ h2 h3 2
  rw [← pow_mul] at h5
  have h6 : 2 * β * ζ ≤ β ^ 2 + ζ ^ 2 := by nlinarith [sq_nonneg (β - ζ)]
  have h7 : 2 * Real.sqrt 2 * (2 * ζ ^ 2 + 2 * β * ζ) ≤ 2 * 1.415 * (3 * ζ ^ 2 + β ^ 2) := by
    have : 0 ≤ 2 * ζ ^ 2 + 2 * β * ζ := by positivity
    calc _ ≤ 2 * 1.415 * (2 * ζ ^ 2 + 2 * β * ζ) := by gcongr
      _ ≤ _ := by linarith
  have h8 : Real.sqrt 2 * β ^ 2 ≤ 1.415 * β ^ 2 := by gcongr
  have h9 : (β + 2 * ζ) ^ 2 ≤ 2 * β ^ 2 + 8 * ζ ^ 2 := by nlinarith [sq_nonneg (β - 2 * ζ)]
  norm_num at h5
  linarith [sq_nonneg a', sq_nonneg ζ, sq_nonneg β]

/-- The splitting pulses alone. -/
lemma splitters_ge {κ N : ℝ} (hκ : 0 < κ) (a b : ℝ) {g : ℂ} (ng : 2 * ‖g‖ ≤ N) :
    (1 + κ) * (2 * g.re) - κ * N - (((rotB a (Real.pi / 2) ^ 2 + rotB b (Real.pi / 2) ^ 2) / 2 + (a + b) ^ 2 / 2) +
        (a + b) ^ 2 / (2 * κ)) * N ≤ 2 * (conj (rotZ a * rotZ b) * g).re := by
  have hN0 : 0 ≤ N := by linarith [norm_nonneg g]
  obtain ⟨o1, o2⟩ := one_sub_re_mul_le a b
  have o3 := abs_im_mul_le a b
  have o4 := im_cost (θ := a + b) hκ ng
  rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  have h1 : -(|a + b| * |g.im|) ≤ (rotZ a * rotZ b).im * g.im := by
    have := mul_le_mul_of_nonneg_right o3 (abs_nonneg g.im)
    rw [← abs_mul] at this
    linarith [(abs_le.1 this).1]
  have h2 : (1 - (rotZ a * rotZ b).re) * (2 * g.re) ≤
      ((rotB a (Real.pi / 2) ^ 2 + rotB b (Real.pi / 2) ^ 2) / 2 + (a + b) ^ 2 / 2) * N := by
    have h3 := (abs_le.1 (Complex.abs_re_le_norm g)).2
    exact (mul_le_mul_of_nonneg_left (by linarith) o1).trans (mul_le_mul_of_nonneg_right o2 hN0)
  have h4 : (a + b) ^ 2 / (2 * κ) * N = (a + b) ^ 2 * N / (2 * κ) := by ring
  linarith

/-- The mirrors: the coherent part of the CHSH sum. -/
lemma mirrors_ge {x₀ x₁ y₀ y₁ zA zB eA eB c : ℂ} {d d' N α α₁ f₀ f₁ : ℝ} (hα : α₁ = α + Real.pi / 2) (hf₀ : f₀ = 3 * Real.pi / 4)
    (hf₁ : f₁ = 5 * Real.pi / 4) (hx₀ : ‖x₀ - Complex.I * ph α * conj zA * eA‖ ≤ d)
    (hx₁ : ‖x₁ - Complex.I * ph α₁ * conj zA * eA‖ ≤ d) (hy₀ : ‖y₀ - Complex.I * ph f₀ * conj zB * eB‖ ≤ d')
    (hy₁ : ‖y₁ - Complex.I * ph f₁ * conj zB * eB‖ ≤ d') (n₀ : ‖y₀‖ ≤ 1) (n₁ : ‖y₁‖ ≤ 1) (hz : ‖zA‖ ≤ 1) (hA : ‖eA‖ = 1)
    (hc : 2 * ‖c‖ ≤ N) :
    2 * Real.sqrt 2 * (2 * (conj (zA * zB) * (ph α * (eA * eB * c))).re) - 2 * Real.sqrt 2 * (d + d') * N ≤
      2 * (x₀ * y₀ * c).re + 2 * (x₀ * y₁ * c).re + 2 * (x₁ * y₀ * c).re - 2 * (x₁ * y₁ * c).re := by
  have nT : ∀ φ, ‖Complex.I * ph φ * conj zA * eA‖ ≤ 1 := fun φ => by
    rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, hA, norm_ph, Complex.norm_I]; linarith
  have k1 := norm_chsh_sub_le hx₀ hx₁ hy₀ hy₁ n₀ n₁ (nT α) (nT α₁)
  have k3 := chsh_ph (conj (zA * zB) * (eA * eB * c)) α
  rw [← hf₀, ← hf₁, ← hα] at k3
  simp only [bellS] at k3
  obtain ⟨X, hX⟩ : ∃ X, X = x₀ * (y₀ + y₁) + x₁ * (y₀ - y₁) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = Complex.I * ph α * conj zA * eA * (Complex.I * ph f₀ * conj zB * eB +
      Complex.I * ph f₁ * conj zB * eB) + Complex.I * ph α₁ * conj zA * eA * (Complex.I * ph f₀ * conj zB * eB -
        Complex.I * ph f₁ * conj zB * eB) := ⟨_, rfl⟩
  rw [← hX, ← hY] at k1
  have k4 : 2 * (Y * c).re - 2 * Real.sqrt 2 * (d + d') * N ≤ 2 * (X * c).re := by
    have h1 := Complex.abs_re_le_norm ((X - Y) * c)
    rw [norm_mul, sub_mul, Complex.sub_re] at h1
    have h2 := (abs_le.1 h1).1
    have h3 : ‖X - Y‖ * (2 * ‖c‖) ≤ 2 * Real.sqrt 2 * (d + d') * N :=
      mul_le_mul k1 hc (by positivity) ((norm_nonneg _).trans k1)
    linarith
  have k5 : 2 * (Y * c).re = 2 * Real.sqrt 2 * (2 * (ph α * (conj (zA * zB) * (eA * eB * c))).re) := by
    rw [← k3]
    have e : Y * c = -(ph (α + f₀) * (conj (zA * zB) * (eA * eB * c))) - ph (α + f₁) * (conj (zA * zB) * (eA * eB * c)) -
        ph (α₁ + f₀) * (conj (zA * zB) * (eA * eB * c)) + ph (α₁ + f₁) * (conj (zA * zB) * (eA * eB * c)) := by
      rw [hY]
      simp only [ph_add, map_mul]
      linear_combination (conj zA * eA * conj zB * eB * c * (ph α * ph f₀ + ph α * ph f₁ + ph α₁ * ph f₀ - ph α₁ * ph f₁)) *
        Complex.I_sq
    rw [e]
    simp only [Complex.add_re, Complex.sub_re, Complex.neg_re]
    ring
  have e1 : 2 * (X * c).re = 2 * (x₀ * y₀ * c).re + 2 * (x₀ * y₁ * c).re + 2 * (x₁ * y₀ * c).re - 2 * (x₁ * y₁ * c).re := by
    have : X * c = x₀ * y₀ * c + x₀ * y₁ * c + x₁ * y₀ * c - x₁ * y₁ * c := by rw [hX]; ring
    rw [this]; simp only [Complex.add_re, Complex.sub_re]; ring
  have e2 : conj (zA * zB) * (ph α * (eA * eB * c)) = ph α * (conj (zA * zB) * (eA * eB * c)) := by ring
  rw [e2]
  linarith

/-- **One momentum of the atoms**: the CHSH sum with real pulses. The branches have the amplitudes `u`, `w`, with
`N = |u|² + |w|²`, and `e` is the phase of the way through the mirrors. -/
theorem chsh_point_ge {ΩA ΩB ΔA ΔB a' b' κ : ℝ} (hA : 0 < ΩA) (hB : 0 < ΩB) (hκ : 0 < κ) {TA TB : Matrix (Fin 2) (Fin 2) ℂ}
    (hTB : TB ∈ Matrix.unitaryGroup (Fin 2) ℂ) {ζA ζB : ℝ}
    {eA eB : ℂ} (mA : IsMirror TA ζA eA) (mB : IsMirror TB ζB eB) (nA : ‖eA‖ = 1) (nB : ‖eB‖ = 1) (zA : ζA ≤ |a'|)
    (zB : ζB ≤ |b'|) (u w : ℂ) (α : ℝ) :
    2 * Real.sqrt 2 * ((1 + κ) * (2 * (ph α * (eA * eB * (conj u * w))).re) - κ * (‖u‖ ^ 2 + ‖w‖ ^ 2)) -
        pulsePrice κ (ΔA / ΩA) (ΔB / ΩB) a' b' * (‖u‖ ^ 2 + ‖w‖ ^ 2) ≤
      bellS (fun φA φB =>
        pulseBias (pulse ΩA ΔA φA (Real.pi / (2 * ΩA)) * TA) * pulseBias (pulse ΩB ΔB φB (Real.pi / (2 * ΩB)) * TB) *
            (‖u‖ ^ 2 + ‖w‖ ^ 2) +
          2 * (pulseTurn (pulse ΩA ΔA φA (Real.pi / (2 * ΩA)) * TA) * pulseTurn (pulse ΩB ΔB φB (Real.pi / (2 * ΩB)) * TB) *
            (conj u * w)).re) α (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) := by
  have ht : ∀ {Ω : ℝ}, 0 < Ω → Ω * (Real.pi / (2 * Ω)) = Real.pi / 2 := fun h => by have := h.ne'; field_simp
  obtain ⟨a, ha⟩ : ∃ a, a = ΔA / ΩA := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ΔB / ΩB := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = ‖u‖ ^ 2 + ‖w‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = conj u * w := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  have hcN : 2 * ‖c‖ ≤ N := by
    rw [hc, hN, norm_mul, RCLike.norm_conj]; nlinarith [sq_nonneg (‖u‖ - ‖w‖)]
  obtain ⟨SA, hSA⟩ : ∃ S : ℝ → Matrix (Fin 2) (Fin 2) ℂ, S = fun φ => pulse ΩA ΔA φ (Real.pi / (2 * ΩA)) := ⟨_, rfl⟩
  obtain ⟨SB, hSB⟩ : ∃ S : ℝ → Matrix (Fin 2) (Fin 2) ℂ, S = fun φ => pulse ΩB ΔB φ (Real.pi / (2 * ΩB)) := ⟨_, rfl⟩
  have uA : ∀ φ, SA φ ∈ Matrix.unitaryGroup (Fin 2) ℂ := fun φ => by rw [hSA]; exact pulse_mem_unitaryGroup φ _ (by positivity)
  have uB : ∀ φ, SB φ ∈ Matrix.unitaryGroup (Fin 2) ℂ := fun φ => by rw [hSB]; exact pulse_mem_unitaryGroup φ _ (by positivity)
  have bA : ∀ φ, pulseBias (SA φ) = rotB a (Real.pi / 2) := fun φ => by rw [hSA, ha]; dsimp only; rw [bias_pulse_eq hA, ht hA]
  have bB : ∀ φ, pulseBias (SB φ) = rotB b (Real.pi / 2) := fun φ => by rw [hSB, hb]; dsimp only; rw [bias_pulse_eq hB, ht hB]
  have tA : ∀ φ, conj (pulseTurn (SA φ)) * eA = Complex.I * ph φ * conj (rotZ a) * eA := fun φ => by
    rw [hSA, ha]; dsimp only
    rw [turn_pulse_eq hA, ht hA, turn_splitter, rotZ]
    simp [conj_ph']
  have tB : ∀ φ, conj (pulseTurn (SB φ)) * eB = Complex.I * ph φ * conj (rotZ b) * eB := fun φ => by
    rw [hSB, hb]; dsimp only
    rw [turn_pulse_eq hB, ht hB, turn_splitter, rotZ]
    simp [conj_ph']
  have ba0 := rotB_nonneg a
  have bb0 := rotB_nonneg b
  have ba1 := rotB_le a
  have bb1 := rotB_le b
  obtain ⟨βA, hβA⟩ : ∃ β, β = rotB a (Real.pi / 2) := ⟨_, rfl⟩
  obtain ⟨βB, hβB⟩ : ∃ β, β = rotB b (Real.pi / 2) := ⟨_, rfl⟩
  have dA : ∀ φ, ‖pulseTurn (SA φ * TA) - conj (pulseTurn (SA φ)) * eA‖ ≤ 2 * ζA ^ 2 + 2 * βA * ζA := fun φ => by
    have := norm_turn_mul_sub_le (uA φ) mA
    rwa [bA, abs_of_nonneg ba0, ← hβA] at this
  have dB : ∀ φ, ‖pulseTurn (SB φ * TB) - conj (pulseTurn (SB φ)) * eB‖ ≤ 2 * ζB ^ 2 + 2 * βB * ζB := fun φ => by
    have := norm_turn_mul_sub_le (uB φ) mB
    rwa [bB, abs_of_nonneg bb0, ← hβB] at this
  have cA : ∀ φ, |pulseBias (SA φ * TA)| ≤ βA + 2 * ζA := fun φ => by
    have := bias_mul_le (uA φ) mA
    rwa [bA, abs_of_nonneg ba0, ← hβA] at this
  have cB : ∀ φ, |pulseBias (SB φ * TB)| ≤ βB + 2 * ζB := fun φ => by
    have := bias_mul_le (uB φ) mB
    rwa [bB, abs_of_nonneg bb0, ← hβB] at this
  obtain ⟨f₀, hf₀⟩ : ∃ x, x = 3 * Real.pi / 4 := ⟨_, rfl⟩
  obtain ⟨f₁, hf₁⟩ : ∃ x, x = 5 * Real.pi / 4 := ⟨_, rfl⟩
  obtain ⟨α₁, hα₁⟩ : ∃ x, x = α + Real.pi / 2 := ⟨_, rfl⟩
  have k2 := mul_le_mul_of_nonneg_right (neg_le_chsh_bias (cA α) (cA α₁) (cB f₀) (cB f₁)) hN0
  simp only [tA] at dA
  simp only [tB] at dB
  have k1 := mirrors_ge hα₁ hf₀ hf₁ (dA α) (dA α₁) (dB f₀) (dB f₁) (norm_turn_le (mul_mem (uB f₀) hTB))
    (norm_turn_le (mul_mem (uB f₁) hTB)) (norm_rotZ_le a) nA hcN
  have ng : 2 * ‖ph α * (eA * eB * c)‖ ≤ N := by rw [norm_mul, norm_mul, norm_mul, norm_ph, nA, nB]; linarith
  have k8 := mul_le_mul_of_nonneg_left (splitters_ge hκ a b ng) (by positivity : 0 ≤ 2 * Real.sqrt 2)
  rw [← hβA, ← hβB] at k8
  have l3 := mul_le_mul_of_nonneg_right (add_le_add (price_single mA.nonneg zA (hβA ▸ ba0) (hβA ▸ ba1))
    (price_single mB.nonneg zB (hβB ▸ bb0) (hβB ▸ bb1))) hN0
  have e2 : pulsePrice κ a b a' b' * N = 2 * Real.sqrt 2 * (((a + b) ^ 2 / 2 + (a + b) ^ 2 / (2 * κ)) * N) +
      (33 / 2 * a' ^ 2 + 13 / 2 * a ^ 4 + (33 / 2 * b' ^ 2 + 13 / 2 * b ^ 4)) * N := by
    rw [pulsePrice]; field_simp; ring
  have fA : ∀ φ, pulse ΩA ΔA φ (Real.pi / (2 * ΩA)) = SA φ := fun φ => by rw [hSA]
  have fB : ∀ φ, pulse ΩB ΔB φ (Real.pi / (2 * ΩB)) = SB φ := fun φ => by rw [hSB]
  rw [← hf₀, ← hf₁, ← hα₁]
  simp only [bellS, fA, fB, ← hN, ← hc, ← ha, ← hb]
  rw [e2]
  clear dA dB cA cB tA tB
  linarith

end Point

/-! ## C. All momenta together -/

section Label

variable {Λ X : Type*} [MeasurableSpace Λ] [MeasurableSpace X] {ρ : Measure Λ} {ν : Measure X}

/-- The correlation of pairs with a label `P` that nobody records, for pulses that depend on the label too. -/
noncomputable def labelPulseCorr (ρ : Measure Λ) (ν : Measure X) (U V : Λ → X → Matrix (Fin 2) (Fin 2) ℂ) (u w : Λ → X → ℂ) : ℝ :=
  (∫ P, branchWeight ν (u P) (w P) * packetCorr ν (U P) (V P) (u P) (w P) ∂ρ) / ∫ P, branchWeight ν (u P) (w P) ∂ρ

/-- For pulses that don't depend on the label it is `labelCorr`. -/
lemma labelPulseCorr_const (U V : X → Matrix (Fin 2) (Fin 2) ℂ) (u w : Λ → X → ℂ) :
    labelPulseCorr ρ ν (fun _ => U) (fun _ => V) u w = labelCorr ρ ν U V u w := rfl

/-- The correlation of one offset times its weight. -/
noncomputable def pointCorr (U V : Matrix (Fin 2) (Fin 2) ℂ) (u w : ℂ) : ℝ :=
  pulseBias U * pulseBias V * (‖u‖ ^ 2 + ‖w‖ ^ 2) + 2 * (pulseTurn U * pulseTurn V * (conj u * w)).re

lemma abs_pointCorr_le {U V : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin 2) ℂ) (u w : ℂ) : |pointCorr U V u w| ≤ 2 * (‖u‖ ^ 2 + ‖w‖ ^ 2) := by
  rw [pointCorr]
  refine (abs_add_le _ _).trans ?_
  have h1 : |pulseBias U * pulseBias V * (‖u‖ ^ 2 + ‖w‖ ^ 2)| ≤ 1 * (‖u‖ ^ 2 + ‖w‖ ^ 2) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖u‖ ^ 2 + ‖w‖ ^ 2)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_bias_le hV)).trans (abs_bias_le hU)
  have h2 : ‖pulseTurn U * pulseTurn V * (conj u * w)‖ ≤ 1 * (‖u‖ * ‖w‖) := by
    rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_turn_le hV)).trans (norm_turn_le hU)
  have h3 := (Complex.abs_re_le_norm _).trans h2
  have h4 : |2 * (pulseTurn U * pulseTurn V * (conj u * w)).re| = 2 * |(pulseTurn U * pulseTurn V * (conj u * w)).re| := by
    rw [abs_mul, abs_two]
  rw [h4]
  nlinarith [sq_nonneg (‖u‖ - ‖w‖)]

section Slice

variable {U V : X → Matrix (Fin 2) (Fin 2) ℂ} {u w : X → ℂ} (hU : ∀ x, U x ∈ Matrix.unitaryGroup (Fin 2) ℂ)
  (hV : ∀ x, V x ∈ Matrix.unitaryGroup (Fin 2) ℂ) (mU : ∀ i j, AEStronglyMeasurable (fun x => U x i j) ν)
  (mV : ∀ i j, AEStronglyMeasurable (fun x => V x i j) ν) (hu : MemLp u 2 ν) (hw : MemLp w 2 ν)
include hU hV mU mV hu hw

lemma integrable_pointCorr : Integrable (fun x => pointCorr (U x) (V x) (u x) (w x)) ν := by
  have hi := integrable_outProb hU hV mU mV hu hw
  refine ((((hi 0 0).add (hi 1 1)).sub (hi 0 1)).sub (hi 1 0)).congr (ae_of_all _ fun x => ?_)
  have := corr_outProb (hU x) (hV x) (u x) (w x)
  simp only [corr, Complex.normSq_eq_norm_sq] at this
  exact this

lemma weight_mul_packetCorr : branchWeight ν u w * packetCorr ν U V u w = ∫ x, pointCorr (U x) (V x) (u x) (w x) ∂ν := by
  rcases (branchWeight_nonneg ν u w).eq_or_lt with h0 | h0
  · have h1 := norm_integral_le_of_norm_le (f := fun x => pointCorr (U x) (V x) (u x) (w x)) ((integrable_weight hu hw).const_mul 2)
      (ae_of_all ν fun x => abs_pointCorr_le (hU x) (hV x) (u x) (w x))
    rw [integral_const_mul] at h1
    change ‖_‖ ≤ 2 * branchWeight ν u w at h1
    rw [← h0, mul_zero, norm_le_zero_iff] at h1
    rw [← h0, zero_mul, h1]
  · rw [packetCorr_pulses hU hV mU mV hu hw, mul_div_cancel₀ _ h0.ne']
    rfl

end Slice

variable {U V : ℝ → Λ → X → Matrix (Fin 2) (Fin 2) ℂ} {u w : Λ → X → ℂ}

/-- **From one momentum to all of them.** If the CHSH sum of each momentum is at least that of the overlap `o` minus the price
`q`, then so is `S`, with the mean of the price over the pairs. -/
theorem label_chsh_ge (hU : ∀ φ P x, U φ P x ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hV : ∀ φ P x, V φ P x ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (mU : ∀ φ P i j, AEStronglyMeasurable (fun x => U φ P x i j) ν) (mV : ∀ φ P i j, AEStronglyMeasurable (fun x => V φ P x i j) ν)
    (hu : ∀ P, MemLp (u P) 2 ν) (hw : ∀ P, MemLp (w P) 2 ν)
    (hJ : ∀ φA φB, Integrable (fun P => ∫ x, pointCorr (U φA P x) (V φB P x) (u P x) (w P x) ∂ν) ρ) {o : Λ → X → ℂ}
    (io : ∀ P, Integrable (o P) ν) (iO : Integrable (fun P => ∫ x, o P x ∂ν) ρ)
    (iW : Integrable (fun P => branchWeight ν (u P) (w P)) ρ) {q : Λ → ℝ}
    (iq : Integrable (fun P => q P * branchWeight ν (u P) (w P)) ρ) {κ : ℝ} {z : ℂ} {a₀ a₁ b₀ b₁ : ℝ}
    (point : ∀ P, ∀ᵐ x ∂ν, 2 * Real.sqrt 2 * ((1 + κ) * (2 * (z * o P x).re) - κ * (‖u P x‖ ^ 2 + ‖w P x‖ ^ 2)) -
      q P * (‖u P x‖ ^ 2 + ‖w P x‖ ^ 2) ≤ bellS (fun φA φB => pointCorr (U φA P x) (V φB P x) (u P x) (w P x)) a₀ a₁ b₀ b₁)
    (h0 : 0 < ∫ P, branchWeight ν (u P) (w P) ∂ρ) :
    2 * Real.sqrt 2 * ((1 + κ) * (2 * (z * ∫ P, (∫ x, o P x ∂ν) ∂ρ).re / ∫ P, branchWeight ν (u P) (w P) ∂ρ) - κ) -
        (∫ P, q P * branchWeight ν (u P) (w P) ∂ρ) / (∫ P, branchWeight ν (u P) (w P) ∂ρ) ≤
      bellS (fun φA φB => labelPulseCorr ρ ν (U φA) (V φB) u w) a₀ a₁ b₀ b₁ := by
  obtain ⟨W, hW⟩ : ∃ W : Λ → ℝ, W = fun P => branchWeight ν (u P) (w P) := ⟨_, rfl⟩
  obtain ⟨O, hO⟩ : ∃ O : Λ → ℂ, O = fun P => ∫ x, o P x ∂ν := ⟨_, rfl⟩
  obtain ⟨J, hJ'⟩ : ∃ J : ℝ → ℝ → Λ → ℝ, J = fun φA φB P => ∫ x, pointCorr (U φA P x) (V φB P x) (u P x) (w P x) ∂ν := ⟨_, rfl⟩
  have iJ : ∀ φA φB, Integrable (J φA φB) ρ := fun φA φB => by rw [hJ']; exact hJ φA φB
  have eE : ∀ φA φB, labelPulseCorr ρ ν (U φA) (V φB) u w = (∫ P, J φA φB P ∂ρ) / ∫ P, W P ∂ρ := fun φA φB => by
    rw [labelPulseCorr, hW, hJ']
    simp only [weight_mul_packetCorr (hU φA _) (hV φB _) (mU φA _) (mV φB _) (hu _) (hw _)]
  -- each value of the label
  have slice : ∀ P, 2 * Real.sqrt 2 * ((1 + κ) * (2 * (z * O P).re) - κ * W P) - q P * W P ≤
      J a₀ b₀ P + J a₀ b₁ P + J a₁ b₀ P - J a₁ b₁ P := fun P => by
    have ip : ∀ φA φB, Integrable (fun x => pointCorr (U φA P x) (V φB P x) (u P x) (w P x)) ν := fun φA φB =>
      integrable_pointCorr (hU φA P) (hV φB P) (mU φA P) (mV φB P) (hu P) (hw P)
    have iN := integrable_weight (hu P) (hw P)
    have ire : Integrable (fun x => (z * o P x).re) ν := ((io P).const_mul z).re
    have e1 : ∫ x, (z * o P x).re ∂ν = (z * O P).re := by
      rw [hO, ← integral_const_mul]
      exact Complex.reCLM.integral_comp_comm ((io P).const_mul z)
    have i1 : Integrable (fun x => (1 + κ) * (2 * (z * o P x).re) - κ * (‖u P x‖ ^ 2 + ‖w P x‖ ^ 2)) ν :=
      ((ire.const_mul 2).const_mul (1 + κ)).sub (iN.const_mul κ)
    have i2 : Integrable (fun x => 2 * Real.sqrt 2 * ((1 + κ) * (2 * (z * o P x).re) - κ * (‖u P x‖ ^ 2 + ‖w P x‖ ^ 2)) -
        q P * (‖u P x‖ ^ 2 + ‖w P x‖ ^ 2)) ν := (i1.const_mul _).sub (iN.const_mul _)
    have i3 : Integrable (fun x => pointCorr (U a₀ P x) (V b₀ P x) (u P x) (w P x) + pointCorr (U a₀ P x) (V b₁ P x) (u P x) (w P x)) ν :=
      (ip a₀ b₀).add (ip a₀ b₁)
    have i4 : Integrable (fun x => pointCorr (U a₀ P x) (V b₀ P x) (u P x) (w P x) + pointCorr (U a₀ P x) (V b₁ P x) (u P x) (w P x) +
        pointCorr (U a₁ P x) (V b₀ P x) (u P x) (w P x)) ν := i3.add (ip a₁ b₀)
    have h1 := integral_mono_ae i2 (i4.sub (ip a₁ b₁)) (point P)
    rw [integral_sub (i1.const_mul _) (iN.const_mul _), integral_const_mul, integral_const_mul,
      integral_sub ((ire.const_mul 2).const_mul (1 + κ)) (iN.const_mul κ), integral_const_mul, integral_const_mul, integral_const_mul,
      e1] at h1
    simp only [Pi.sub_apply] at h1
    rw [integral_sub i4 (ip a₁ b₁), integral_add i3 (ip a₁ b₀), integral_add (ip a₀ b₀) (ip a₀ b₁)] at h1
    rw [hJ', hW]
    exact h1
  have iO' : Integrable O ρ := by rw [hO]; exact iO
  have iW' : Integrable W ρ := by rw [hW]; exact iW
  have iq' : Integrable (fun P => q P * W P) ρ := by rw [hW]; exact iq
  have ire : Integrable (fun P => (z * O P).re) ρ := (iO'.const_mul z).re
  have e1 : ∫ P, (z * O P).re ∂ρ = (z * ∫ P, O P ∂ρ).re := by
    rw [← integral_const_mul]
    exact Complex.reCLM.integral_comp_comm (iO'.const_mul z)
  have i1 : Integrable (fun P => (1 + κ) * (2 * (z * O P).re) - κ * W P) ρ := ((ire.const_mul 2).const_mul (1 + κ)).sub (iW'.const_mul κ)
  have i3 : Integrable (fun P => J a₀ b₀ P + J a₀ b₁ P) ρ := (iJ a₀ b₀).add (iJ a₀ b₁)
  have i4 : Integrable (fun P => J a₀ b₀ P + J a₀ b₁ P + J a₁ b₀ P) ρ := i3.add (iJ a₁ b₀)
  have h1 := integral_mono ((i1.const_mul (2 * Real.sqrt 2)).sub iq') (i4.sub (iJ a₁ b₁)) slice
  simp only [Pi.sub_apply] at h1
  rw [integral_sub (i1.const_mul _) iq', integral_const_mul, integral_sub ((ire.const_mul 2).const_mul (1 + κ)) (iW'.const_mul κ),
    integral_const_mul, integral_const_mul, integral_const_mul, e1, integral_sub i4 (iJ a₁ b₁), integral_add i3 (iJ a₁ b₀),
    integral_add (iJ a₀ b₀) (iJ a₀ b₁)] at h1
  have h0' : 0 < ∫ P, W P ∂ρ := by rw [hW]; exact h0
  have e2 : ∀ P, branchWeight ν (u P) (w P) = W P := fun P => by rw [hW]
  have e3 : ∀ P, ∫ x, o P x ∂ν = O P := fun P => by rw [hO]
  simp only [bellS, eE, e2, e3]
  rw [← add_div, ← add_div, ← sub_div, le_div_iff₀ h0']
  refine le_trans (le_of_eq ?_) h1
  field_simp

/-- A bounded factor that is continuous in the label keeps a family of waves continuous in the mean square. -/
lemma tendsto_bounded_mul {Λ : Type*} [TopologicalSpace Λ] [FirstCountableTopology Λ] {k f : Λ → X → ℂ} (hk : ∀ P x, ‖k P x‖ ≤ 1)
    (mk : ∀ P, AEStronglyMeasurable (k P) ν) (ck : ∀ x, Continuous fun P => k P x) (hf : ∀ P, MemLp (f P) 2 ν)
    (tf : ∀ P₀, Tendsto (fun P => ∫ x, ‖f P x - f P₀ x‖ ^ 2 ∂ν) (𝓝 P₀) (𝓝 0)) :
    (∀ P, MemLp (fun x => k P x * f P x) 2 ν) ∧
      ∀ P₀, Tendsto (fun P => ∫ x, ‖k P x * f P x - k P₀ x * f P₀ x‖ ^ 2 ∂ν) (𝓝 P₀) (𝓝 0) := by
  have hkf : ∀ P Q, MemLp (fun x => k P x * f Q x) 2 ν := fun P Q =>
    (hf Q).mono ((mk P).mul (hf Q).aestronglyMeasurable) (ae_of_all _ fun x => by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hk P x))
  refine ⟨fun P => hkf P P, fun P₀ => ?_⟩
  have i0 := (hf P₀).integrable_norm_pow two_ne_zero
  have t1 : Tendsto (fun P => ∫ x, ‖(k P x - k P₀ x) * f P₀ x‖ ^ 2 ∂ν) (𝓝 P₀) (𝓝 0) := by
    have h0 : ∫ _x : X, (0 : ℝ) ∂ν = 0 := integral_zero _ _
    rw [← h0]
    refine tendsto_integral_filter_of_dominated_convergence (fun x => 4 * ‖f P₀ x‖ ^ 2) ?_ ?_ (i0.const_mul 4)
      (ae_of_all _ fun x => ?_)
    · exact Eventually.of_forall fun P => ((((mk P).sub (mk P₀)).mul (hf P₀).aestronglyMeasurable).norm.pow 2)
    · refine Eventually.of_forall fun P => ae_of_all _ fun x => ?_
      have h1 : ‖k P x - k P₀ x‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hk P x, hk P₀ x])
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rw [Real.norm_of_nonneg (by positivity), norm_mul, mul_pow]
      have := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖f P₀ x‖)
      linarith
    · have c1 : Continuous fun P => ‖(k P x - k P₀ x) * f P₀ x‖ ^ 2 :=
        (((ck x).sub continuous_const).mul continuous_const).norm.pow 2
      simpa using c1.tendsto P₀
  have t2 := ((tf P₀).const_mul 2).add (t1.const_mul 2)
  rw [mul_zero, add_zero] at t2
  refine squeeze_zero (fun P => integral_nonneg fun x => sq_nonneg _) (fun P => ?_) t2
  have i1 : Integrable (fun x => ‖f P x - f P₀ x‖ ^ 2) ν := ((hf P).sub (hf P₀)).integrable_norm_pow two_ne_zero
  have m2 : MemLp (fun x => (k P x - k P₀ x) * f P₀ x) 2 ν := by
    refine ((hkf P P₀).sub (hkf P₀ P₀)).ae_eq (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply]; ring
  have i2 := m2.integrable_norm_pow two_ne_zero
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul 2) (i2.const_mul 2)]
  refine integral_mono (((hkf P P).sub (hkf P₀ P₀)).integrable_norm_pow two_ne_zero) ((i1.const_mul 2).add (i2.const_mul 2)) fun x => ?_
  have e : k P x * f P x - k P₀ x * f P₀ x = k P x * (f P x - f P₀ x) + (k P x - k P₀ x) * f P₀ x := by ring
  have h1 : ‖k P x * (f P x - f P₀ x)‖ ≤ ‖f P x - f P₀ x‖ := by
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hk P x)
  have h2 := (norm_add_le (k P x * (f P x - f P₀ x)) ((k P x - k P₀ x) * f P₀ x)).trans (add_le_add_left h1 _)
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  simp only [e]
  nlinarith [sq_nonneg (‖f P x - f P₀ x‖ - ‖(k P x - k P₀ x) * f P₀ x‖)]

/-- The correlations of all offsets change continuously with the pulses and, in the mean square, with the branches. -/
theorem continuous_pointCorr {Λ : Type*} [TopologicalSpace Λ] [FirstCountableTopology Λ] {U V : Λ → X → Matrix (Fin 2) (Fin 2) ℂ}
    (hU : ∀ P x, U P x ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hV : ∀ P x, V P x ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (mU : ∀ P i j, AEStronglyMeasurable (fun x => U P x i j) ν) (mV : ∀ P i j, AEStronglyMeasurable (fun x => V P x i j) ν)
    (cU : ∀ x i j, Continuous fun P => U P x i j) (cV : ∀ x i j, Continuous fun P => V P x i j)
    {u w : Λ → X → ℂ} (hu : ∀ P, MemLp (u P) 2 ν) (hw : ∀ P, MemLp (w P) 2 ν)
    (tu : ∀ P₀, Tendsto (fun P => ∫ x, ‖u P x - u P₀ x‖ ^ 2 ∂ν) (𝓝 P₀) (𝓝 0))
    (tw : ∀ P₀, Tendsto (fun P => ∫ x, ‖w P x - w P₀ x‖ ^ 2 ∂ν) (𝓝 P₀) (𝓝 0)) :
    Continuous fun P => ∫ x, pointCorr (U P x) (V P x) (u P x) (w P x) ∂ν := by
  obtain ⟨b, hb⟩ : ∃ b : Λ → X → ℂ, b = fun P x => ((pulseBias (U P x) * pulseBias (V P x) : ℝ) : ℂ) := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : Λ → X → ℂ, τ = fun P x => conj (pulseTurn (U P x) * pulseTurn (V P x)) := ⟨_, rfl⟩
  have b1 : ∀ P x, ‖b P x‖ ≤ 1 := fun P x => by
    rw [hb, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_bias_le (hV P x))).trans (abs_bias_le (hU P x))
  have τ1 : ∀ P x, ‖τ P x‖ ≤ 1 := fun P x => by
    rw [hτ, RCLike.norm_conj, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_turn_le (hV P x))).trans (norm_turn_le (hU P x))
  have fb : ∀ {M : X → Matrix (Fin 2) (Fin 2) ℂ}, (∀ i j, AEStronglyMeasurable (fun x => M x i j) ν) →
      AEStronglyMeasurable (fun x => pulseBias (M x)) ν ∧ AEStronglyMeasurable (fun x => pulseTurn (M x)) ν := fun {M} m =>
    ⟨(Complex.continuous_normSq.comp_aestronglyMeasurable (m 0 0)).sub (Complex.continuous_normSq.comp_aestronglyMeasurable (m 1 0)),
      ((Complex.continuous_conj.comp_aestronglyMeasurable (m 0 0)).mul (m 0 1)).sub
        ((Complex.continuous_conj.comp_aestronglyMeasurable (m 1 0)).mul (m 1 1))⟩
  have fc : ∀ {M : Λ → Matrix (Fin 2) (Fin 2) ℂ}, (∀ i j, Continuous fun P => M P i j) →
      (Continuous fun P => pulseBias (M P)) ∧ Continuous fun P => pulseTurn (M P) := fun {M} m =>
    ⟨(Complex.continuous_normSq.comp (m 0 0)).sub (Complex.continuous_normSq.comp (m 1 0)),
      ((Complex.continuous_conj.comp (m 0 0)).mul (m 0 1)).sub ((Complex.continuous_conj.comp (m 1 0)).mul (m 1 1))⟩
  have mb : ∀ P, AEStronglyMeasurable (b P) ν := fun P => by
    rw [hb]; exact Complex.continuous_ofReal.comp_aestronglyMeasurable ((fb (mU P)).1.mul (fb (mV P)).1)
  have mτ : ∀ P, AEStronglyMeasurable (τ P) ν := fun P => by
    rw [hτ]; exact Complex.continuous_conj.comp_aestronglyMeasurable ((fb (mU P)).2.mul (fb (mV P)).2)
  have cb : ∀ x, Continuous fun P => b P x := fun x => by
    rw [hb]; exact Complex.continuous_ofReal.comp ((fc (cU x)).1.mul (fc (cV x)).1)
  have cτ : ∀ x, Continuous fun P => τ P x := fun x => by
    rw [hτ]; exact Complex.continuous_conj.comp ((fc (cU x)).2.mul (fc (cV x)).2)
  obtain ⟨A1, A2⟩ := tendsto_bounded_mul b1 mb cb hu tu
  obtain ⟨B1, B2⟩ := tendsto_bounded_mul b1 mb cb hw tw
  obtain ⟨C1, C2⟩ := tendsto_bounded_mul τ1 mτ cτ hu tu
  have e : ∀ P, ∫ x, pointCorr (U P x) (V P x) (u P x) (w P x) ∂ν =
      (branchOverlap ν (fun x => b P x * u P x) (u P)).re + (branchOverlap ν (fun x => b P x * w P x) (w P)).re +
        2 * (branchOverlap ν (fun x => τ P x * u P x) (w P)).re := fun P => by
    have i1 := integrable_overlap (A1 P) (hu P)
    have i2 := integrable_overlap (B1 P) (hw P)
    have i3 := integrable_overlap (C1 P) (hw P)
    have j1 : Integrable (fun x => (conj (b P x * u P x) * u P x).re) ν := i1.re
    have j2 : Integrable (fun x => (conj (b P x * w P x) * w P x).re) ν := i2.re
    have j3 : Integrable (fun x => 2 * (conj (τ P x * u P x) * w P x).re) ν := i3.re.const_mul 2
    have j4 : Integrable (fun x => (conj (b P x * u P x) * u P x).re + (conj (b P x * w P x) * w P x).re) ν := j1.add j2
    have r : ∀ {f : X → ℂ}, Integrable f ν → (∫ x, f x ∂ν).re = ∫ x, (f x).re ∂ν := fun h =>
      (Complex.reCLM.integral_comp_comm h).symm
    rw [branchOverlap, branchOverlap, branchOverlap, r i1, r i2, r i3, ← integral_add j1 j2, ← integral_const_mul, ← integral_add j4 j3]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hb, hτ, pointCorr]
    have n : ∀ z : ℂ, ((pulseBias (U P x) * pulseBias (V P x) : ℝ) : ℂ) * conj z * z =
        ((pulseBias (U P x) * pulseBias (V P x) * ‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
      rw [mul_assoc, Complex.conj_mul']; push_cast; ring
    have e1 : (conj (((pulseBias (U P x) * pulseBias (V P x) : ℝ) : ℂ) * u P x) * u P x).re =
        pulseBias (U P x) * pulseBias (V P x) * ‖u P x‖ ^ 2 := by
      rw [map_mul, Complex.conj_ofReal, n, Complex.ofReal_re]
    have e2 : (conj (((pulseBias (U P x) * pulseBias (V P x) : ℝ) : ℂ) * w P x) * w P x).re =
        pulseBias (U P x) * pulseBias (V P x) * ‖w P x‖ ^ 2 := by
      rw [map_mul, Complex.conj_ofReal, n, Complex.ofReal_re]
    have e3 : conj (conj (pulseTurn (U P x) * pulseTurn (V P x)) * u P x) * w P x =
        pulseTurn (U P x) * pulseTurn (V P x) * (conj (u P x) * w P x) := by
      rw [map_mul, Complex.conj_conj, mul_assoc]
    rw [e3]
    rw [e1, e2]; ring
  simp only [e]
  have c : ∀ {f g : Λ → X → ℂ} (hf : ∀ P, MemLp (f P) 2 ν) (hg : ∀ P, MemLp (g P) 2 ν),
      (∀ P₀, Tendsto (fun P => ∫ x, ‖f P x - f P₀ x‖ ^ 2 ∂ν) (𝓝 P₀) (𝓝 0)) →
      (∀ P₀, Tendsto (fun P => ∫ x, ‖g P x - g P₀ x‖ ^ 2 ∂ν) (𝓝 P₀) (𝓝 0)) →
      Continuous fun P => (branchOverlap ν (f P) (g P)).re := fun hf hg tf tg =>
    Complex.continuous_re.comp (continuous_iff_continuousAt.2 fun P₀ =>
      (tendsto_overlap_weight hf hg (hf P₀) (hg P₀) (tf P₀) (tg P₀)).1)
  exact ((c A1 hu A2 tu).add (c B1 hw B2 tw)).add (continuous_const.mul (c C1 hw C2 tw))

end Label

end PhyslibColdAtoms.Scattering
