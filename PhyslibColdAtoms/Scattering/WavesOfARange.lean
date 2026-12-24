/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.ScatteredRate
import PhyslibColdAtoms.Scattering.OnlyWave

/-!
# The scattering waves of a range of energies

## Overview

A wave packet holds many energies, so the form of the scattering wave far away is needed for all of
them at once. For the wave numbers `k₁ ≤ k ≤ k₂` the wave is

`ψ = e^{ik·x} + f e^{ikr}/r + rest`, `|rest| ≤ H (1+r)^{-5/8}/r`,

with one number `H` for all these energies, all beams and all directions, from the core on. The square
of `(1+r)^{-5/8}` has a finite integral, which is what a packet needs.

## Key results

* `LongTail.exists_wave_bounds` : one summable bound for all partial waves of the range.
* `LongTail.exists_range_bound` : **the form far away for a range of energies**.
* `LongTail.continuousOn_ampAt` : the amplitude `f` is continuous in the energy, the beam and the
  direction together.
* `LongTail.continuousOn_rest`, `LongTail.continuousOn_rest_place` : the rest is continuous.

## Hypotheses

Those of `WaveFarAway`: the potential is bounded outside the core and `|U| ≤ D/r⁶` from some distance on.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter LongTail
open scoped Topology Interval

/-- Bounds for each `l` and one bound for the high `l` make one sequence of bounds with a convergent
sum. -/
private lemma exists_bounds {P : ℕ → ℝ → Prop} {g : ℕ → ℝ} (h1 : ∀ l, ∃ b, 0 ≤ b ∧ P l b)
    (hg : ∀ l, 0 ≤ g l) (h2 : ∀ᶠ l in atTop, P l (g l)) (hs : Summable fun l : ℕ => (2 * (l : ℝ) + 1) * g l) :
    ∃ b : ℕ → ℝ, (∀ l, 0 ≤ b l) ∧ (∀ l, P l (b l)) ∧ Summable fun l : ℕ => (2 * (l : ℝ) + 1) * b l := by
  choose c hc0 hc using h1
  obtain ⟨N, hN⟩ := eventually_atTop.1 h2
  refine ⟨fun l => if N ≤ l then g l else c l, fun l => ?_, fun l => ?_, ?_⟩
  · dsimp only; split_ifs; exacts [hg l, hc0 l]
  · dsimp only; split_ifs with h; exacts [hN l h, hc l]
  · refine .of_norm_bounded_eventually_nat hs.norm ?_
    filter_upwards [eventually_ge_atTop N] with l hl
    rw [ite_eq_left hl]

/-- `σ^{-9/2}` with `σ² ≈ l` has a convergent sum with the weight `2l + 1`. -/
private lemma summable_rootL : Summable fun l : ℕ => (2 * (l : ℝ) + 1) * rootL l ^ (-(9 / 2) : ℝ) := by
  have h := (Real.summable_nat_rpow (p := -(5 / 4))).2 (by norm_num)
  refine .of_norm_bounded_eventually_nat (h.mul_left 3) ?_
  filter_upwards [eventually_ge_atTop 1] with l hl
  obtain ⟨g1, -, g3, -, -⟩ := rootL_facts hl
  have hl0 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  rw [Real.norm_of_nonneg (by positivity)]
  have e : rootL l ^ (-(9 / 2) : ℝ) = (rootL l ^ 2) ^ (-(9 / 4) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul g1.le]; norm_num
  have h1 : (rootL l ^ 2) ^ (-(9 / 4) : ℝ) ≤ (l : ℝ) ^ (-(9 / 4) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) g3 (by norm_num)
  have e2 : (l : ℝ) * (l : ℝ) ^ (-(9 / 4) : ℝ) = (l : ℝ) ^ (-(5 / 4) : ℝ) := by
    rw [← Real.rpow_one_add' (by linarith) (by norm_num)]; norm_num
  have h3 : 0 ≤ (l : ℝ) ^ (-(9 / 4) : ℝ) := by positivity
  calc (2 * (l : ℝ) + 1) * rootL l ^ (-(9 / 2) : ℝ) ≤ (3 * l) * (l : ℝ) ^ (-(9 / 4) : ℝ) := by
        rw [e]; gcongr; linarith
    _ = _ := by rw [mul_assoc, e2]

/-- Between two bounds: `y ≤ Kσ⁻⁷` and `y ≤ Kσ⁻³/r` give `y ≤ Kσ^{-9/2} r^{-5/8}`. -/
private lemma le_between {y K σ r : ℝ} (hy : 0 ≤ y) (hK : 0 ≤ K) (hσ : 0 < σ) (hr : 0 < r)
    (h1 : y ≤ K * (σ ^ 7)⁻¹) (h2 : y ≤ K * (σ ^ 3)⁻¹ / r) :
    y ≤ K * σ ^ (-(9 / 2) : ℝ) * r ^ (-(5 / 8) : ℝ) := by
  have e0 : y = y ^ (3 / 8 : ℝ) * y ^ (5 / 8 : ℝ) := by
    rw [← Real.rpow_add' hy (by norm_num)]; norm_num
  have e1 : (σ ^ 7)⁻¹ = σ ^ (-7 : ℝ) := by rw [Real.rpow_neg hσ.le]; norm_cast
  have e2 : (σ ^ 3)⁻¹ = σ ^ (-3 : ℝ) := by rw [Real.rpow_neg hσ.le]; norm_cast
  have e3 : (1 : ℝ) / r = r ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
  rw [e1] at h1
  rw [e2, ← mul_one_div, e3] at h2
  have k1 := Real.rpow_le_rpow hy h1 (show (0 : ℝ) ≤ 3 / 8 by norm_num)
  have k2 := Real.rpow_le_rpow hy h2 (show (0 : ℝ) ≤ 5 / 8 by norm_num)
  have p1 := Real.rpow_nonneg hσ.le (-7)
  have p2 := Real.rpow_nonneg hσ.le (-3)
  have p3 := Real.rpow_nonneg hr.le (-1)
  rw [Real.mul_rpow hK p1, ← Real.rpow_mul hσ.le] at k1
  rw [Real.mul_rpow (by positivity) p3, Real.mul_rpow hK p2, ← Real.rpow_mul hσ.le, ← Real.rpow_mul hr.le] at k2
  have hKK : K ^ (3 / 8 : ℝ) * K ^ (5 / 8 : ℝ) = K := by
    rw [← Real.rpow_add' hK (by norm_num)]; norm_num
  have hσσ : σ ^ (-7 * (3 / 8) : ℝ) * σ ^ (-3 * (5 / 8) : ℝ) = σ ^ (-(9 / 2) : ℝ) := by
    rw [← Real.rpow_add hσ]; norm_num
  calc y = y ^ (3 / 8 : ℝ) * y ^ (5 / 8 : ℝ) := e0
    _ ≤ (K ^ (3 / 8 : ℝ) * σ ^ (-7 * (3 / 8) : ℝ)) *
        (K ^ (5 / 8 : ℝ) * σ ^ (-3 * (5 / 8) : ℝ) * r ^ (-1 * (5 / 8) : ℝ)) := by gcongr
    _ = (K ^ (3 / 8 : ℝ) * K ^ (5 / 8 : ℝ)) * (σ ^ (-7 * (3 / 8) : ℝ) * σ ^ (-3 * (5 / 8) : ℝ)) *
        r ^ (-1 * (5 / 8) : ℝ) := by ring
    _ = _ := by rw [hKK, hσσ]; norm_num

/-- `r^{-5/8} ≤ 2 (1 + r)^{-5/8}` from `1` on. -/
private lemma rpow_shift {r : ℝ} (hr : 1 ≤ r) : r ^ (-(5 / 8) : ℝ) ≤ 2 * (1 + r) ^ (-(5 / 8) : ℝ) := by
  have h1 : (2 * r) ^ (-(5 / 8) : ℝ) ≤ (1 + r) ^ (-(5 / 8) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
  rw [Real.mul_rpow (by norm_num) (by linarith)] at h1
  have h2 : (2 : ℝ)⁻¹ ≤ 2 ^ (-(5 / 8) : ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h3 : 0 ≤ r ^ (-(5 / 8) : ℝ) := by positivity
  have h4 := mul_le_mul_of_nonneg_right h2 h3
  linarith

/-- One is at most `(1 + b)(1 + r)^{-5/8}` up to `b`. -/
private lemma one_le_shift {r b : ℝ} (hr : 0 < r) (hb : r ≤ b) :
    1 ≤ (1 + b) * (1 + r) ^ (-(5 / 8) : ℝ) := by
  have h1 : (1 + r) ^ (-1 : ℝ) ≤ (1 + r) ^ (-(5 / 8) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  rw [Real.rpow_neg_one] at h1
  have h2 : 0 ≤ 1 + b := by linarith
  calc (1 : ℝ) = (1 + r) * (1 + r)⁻¹ := by field_simp
    _ ≤ (1 + b) * (1 + r) ^ (-(5 / 8) : ℝ) := by gcongr

namespace LongTail

variable {L : LongTail} {D R k₁ k₂ : ℝ} (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6)
  (hk₁ : 0 < k₁) (hk₂ : k₁ ≤ k₂)

section
include hR hD hk₁ hk₂

/-- **One set of bounds for all energies of a range**: `b_l` bounds the amplitude of the wave `l`, and
`b_l (1+r)^{-5/8}` its distance to the final form, and `Σ (2l+1) b_l < ∞`. -/
theorem exists_wave_bounds : ∃ b : ℕ → ℝ, (∀ l, 0 ≤ b l) ∧
    (∀ l, ∀ k ∈ Icc k₁ k₂, ‖L.partialAmplitude l k‖ ≤ b l ∧ ∀ r, L.core < r →
      ‖L.scatteredPart l k r - L.partialAmplitude l k‖ ≤ b l * (1 + r) ^ (-(5 / 8) : ℝ)) ∧
    Summable fun l : ℕ => (2 * (l : ℝ) + 1) * b l := by
  have hc0 := L.core_nonneg
  have hr₁ : L.core < L.core + 1 := lt_add_one _
  obtain ⟨K, hK0, hK⟩ := exists_high_rate hR hD hk₁ hk₂ hr₁
  obtain ⟨K', hK'0, hK'⟩ := exists_high_near hR hD hk₁ hk₂ hr₁
  obtain ⟨C, hC⟩ : ∃ C, C = 2 * K + (K + 2 * K') * (1 + (L.core + 1)) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  have hKC : K + K' ≤ C := by
    rw [hC]; nlinarith [mul_nonneg hK0 hc0, mul_nonneg hK'0 hc0]
  refine exists_bounds (P := fun l b => ∀ k ∈ Icc k₁ k₂, ‖L.partialAmplitude l k‖ ≤ b ∧ ∀ r, L.core < r →
      ‖L.scatteredPart l k r - L.partialAmplitude l k‖ ≤ b * (1 + r) ^ (-(5 / 8) : ℝ))
    (g := fun l => C * rootL l ^ (-(9 / 2) : ℝ)) (fun l => ?_)
    (fun l => mul_nonneg hC0 (Real.rpow_nonneg (Real.sqrt_nonneg _) _)) ?_
    ((summable_rootL.mul_left C).congr fun l => by ring)
  · obtain ⟨M, hM0, hM⟩ := exists_low_rate hR hD hk₁ hk₂ l hr₁
    obtain ⟨F, hF⟩ := (isCompact_Icc (a := k₁) (b := k₂)).exists_bound_of_continuousOn
      ((continuousOn_partialAmplitude hR hD l).mono fun k hk => hk₁.trans_le hk.1)
    have hF0 : 0 ≤ F := (norm_nonneg _).trans (hF k₁ (left_mem_Icc.2 hk₂))
    refine ⟨F + (2 * M + M * (1 + (L.core + 1))), by positivity, fun k hk => ⟨(hF k hk).trans ?_, fun r hr => ?_⟩⟩
    · have : 0 ≤ 2 * M + M * (1 + (L.core + 1)) := by positivity
      linarith
    · have hr0 := hc0.trans_lt hr
      obtain ⟨h1, h2⟩ := hM k hk
      have hp : 0 ≤ (1 + r) ^ (-(5 / 8) : ℝ) := by positivity
      have hF' : 0 ≤ F * (1 + r) ^ (-(5 / 8) : ℝ) := by positivity
      rcases le_total r (L.core + 1) with h | h
      · have h3 := mul_le_mul_of_nonneg_left (one_le_shift hr0 h) hM0
        have h4 := mul_nonneg hM0 hp
        have h5 := h1 r hr
        linarith
      · have hr1 : 1 ≤ r := by linarith
        have h3 : M / r ≤ M * r ^ (-(5 / 8) : ℝ) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)) hM0
        have h4 := mul_le_mul_of_nonneg_left (rpow_shift hr1) hM0
        have h5 := h2 r h
        have h6 : 0 ≤ M * (1 + (L.core + 1)) * (1 + r) ^ (-(5 / 8) : ℝ) := by positivity
        linarith
  · filter_upwards [hK, hK', eventually_ge_atTop 1] with l h1 h2 hl k hk
    obtain ⟨g1, -, -, g4, g5⟩ := rootL_facts hl
    obtain ⟨s, hs⟩ : ∃ s, s = rootL l ^ (-(9 / 2) : ℝ) := ⟨_, rfl⟩
    have hs0 : 0 ≤ s := by rw [hs]; positivity
    have q7 : (rootL l ^ 7)⁻¹ ≤ s := by
      rw [hs, ← Real.rpow_natCast, ← Real.rpow_neg g1.le]
      exact Real.rpow_le_rpow_of_exponent_le g4 (by norm_num)
    have q9 : (((l : ℝ) + 1) ^ 9)⁻¹ ≤ s := by
      refine (inv_anti₀ (by positivity) ((pow_le_pow_right₀ g4 (by norm_num : 7 ≤ 9)).trans
        (pow_le_pow_left₀ g1.le g5 9))).trans q7
    have hf : ‖L.partialAmplitude l k‖ ≤ (K + K') * s := by
      have h3 := (h1 k hk _ le_rfl).1
      have h4 := h2 k hk _ hr₁ le_rfl
      have h5 := norm_sub_norm_le (L.partialAmplitude l k) (L.scatteredPart l k (L.core + 1))
      rw [norm_sub_rev] at h5
      have h6 := mul_le_mul_of_nonneg_left q7 hK0
      have h7 := mul_le_mul_of_nonneg_left q9 hK'0
      linarith
    rw [← hs]
    refine ⟨hf.trans (by gcongr), fun r hr => ?_⟩
    have hr0 := hc0.trans_lt hr
    have hp : 0 ≤ (1 + r) ^ (-(5 / 8) : ℝ) := by positivity
    rcases le_total r (L.core + 1) with h | h
    · have h3 : ‖L.scatteredPart l k r - L.partialAmplitude l k‖ ≤ (K + 2 * K') * s := by
        have h4 := mul_le_mul_of_nonneg_left q9 hK'0
        have h5 := h2 k hk r hr h
        have h6 := norm_sub_le (L.scatteredPart l k r) (L.partialAmplitude l k)
        linarith
      calc _ ≤ (K + 2 * K') * s * 1 := by rw [mul_one]; exact h3
        _ ≤ (K + 2 * K') * s * ((1 + (L.core + 1)) * (1 + r) ^ (-(5 / 8) : ℝ)) := by
            gcongr; exact one_le_shift hr0 h
        _ = (K + 2 * K') * (1 + (L.core + 1)) * s * (1 + r) ^ (-(5 / 8) : ℝ) := by ring
        _ ≤ _ := by gcongr; rw [hC]; linarith
    · have hr1 : 1 ≤ r := by linarith
      obtain ⟨h3, h4⟩ := h1 k hk r h
      refine (le_between (norm_nonneg _) hK0 g1 hr0 h3 h4).trans ?_
      rw [← hs]
      calc K * s * r ^ (-(5 / 8) : ℝ) ≤ K * s * (2 * (1 + r) ^ (-(5 / 8) : ℝ)) := by
            gcongr; exact rpow_shift hr1
        _ = 2 * K * s * (1 + r) ^ (-(5 / 8) : ℝ) := by ring
        _ ≤ _ := by
          have : 0 ≤ (K + 2 * K') * (1 + (L.core + 1)) := by positivity
          gcongr; rw [hC]; linarith

end

/-! ## B. The three parts of the wave -/

variable (L) in
/-- The amplitude `f` in the direction of `x`. -/
noncomputable def ampAt (k : ℝ) (e x : Space3) : ℂ :=
  ∑' l : ℕ, (2 * l + 1) * L.partialAmplitude l k * (legendre l (cosAngle e x) : ℝ)

variable (L) in
/-- **The outgoing wave** `f e^{ikr}/r`. -/
noncomputable def outgoing (k : ℝ) (e x : Space3) : ℂ :=
  L.ampAt k e x * Complex.exp (Complex.I * (k * ‖x‖ : ℝ)) / ‖x‖

variable (L) in
/-- What is left of the exact wave after the plane wave and the outgoing one. -/
noncomputable def rest (k : ℝ) (e x : Space3) : ℂ :=
  L.waveInSpace k e x - Complex.exp (Complex.I * (inner ℝ (k • e) x : ℝ)) - L.outgoing k e x

lemma ampAt_smul (k : ℝ) (e : Space3) (n : Direction) {r : ℝ} (hr : 0 < r) :
    L.ampAt k e (r • (n : Space3)) = L.fullAmplitude k e n := by
  have h : cosAngle e (r • (n : Space3)) = inner ℝ (n : Space3) e := by
    rw [cosAngle, norm_smul, norm_direction, mul_one, Real.norm_of_nonneg hr.le, inner_smul_right,
      real_inner_comm]
    field_simp
  rw [ampAt, fullAmplitude, h]
  rfl

private lemma norm_two (l : ℕ) : ‖(2 * (l : ℂ) + 1)‖ = 2 * l + 1 := by
  rw [show (2 * (l : ℂ) + 1) = ((2 * l + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

private lemma norm_term_le {z : ℂ} {B t : ℝ} (l : ℕ) (hz : ‖z‖ ≤ B) (ht : |t| ≤ 1) :
    ‖(2 * (l : ℂ) + 1) * z * (legendre l t : ℝ)‖ ≤ (2 * (l : ℝ) + 1) * B := by
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_two]
  refine (mul_le_of_le_one_right (by positivity) (abs_legendre_le_one l ht)).trans ?_
  gcongr

/-- The rest as a series. -/
lemma rest_eq {k : ℝ} (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6) (hk : 0 < k)
    {e x : Space3} (he : ‖e‖ = 1) (hx : L.core < ‖x‖) :
    L.rest k e x = Complex.exp (Complex.I * (k * ‖x‖ : ℝ)) / ‖x‖ * ∑' l : ℕ, (2 * l + 1) *
      (L.scatteredPart l k ‖x‖ - L.partialAmplitude l k) * (legendre l (cosAngle e x) : ℝ) := by
  have hr0 := L.core_nonneg.trans_lt hx
  have hr' : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  obtain ⟨n, hn⟩ : ∃ n : Direction, x = ‖x‖ • (n : Space3) :=
    ⟨⟨‖x‖⁻¹ • x, by simp [norm_smul, hr0.ne']⟩, by simp [smul_smul, hr0.ne']⟩
  have hc : cosAngle e x = inner ℝ (n : Space3) e := by
    rw [cosAngle, real_inner_comm]
    nth_rw 1 [hn]
    rw [inner_smul_left]
    simp only [conj_trivial]
    field_simp
  have hin : inner ℝ (k • e) x = k * ‖x‖ * inner ℝ e (n : Space3) := by
    nth_rw 1 [hn]
    rw [inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    ring
  have ht := abs_cosAngle_le he x
  have h := waveInSpace_eq hR hD hk he hx n
  rw [← hn, ← hin, ← hc] at h
  have s1 : Summable fun l : ℕ => (2 * (l : ℂ) + 1) * L.scatteredPart l k ‖x‖ * (legendre l (cosAngle e x) : ℝ) :=
    .of_norm_bounded (summable_scatteredPart hR hD hk hx) fun l => norm_term_le l le_rfl ht
  have s2 : Summable fun l : ℕ => (2 * (l : ℂ) + 1) * L.partialAmplitude l k * (legendre l (cosAngle e x) : ℝ) :=
    .of_norm_bounded (summable_partialAmplitude hR hD hk) fun l => norm_term_le l le_rfl ht
  have e1 : ∑' l : ℕ, (2 * (l : ℂ) + 1) * (L.scatteredPart l k ‖x‖ - L.partialAmplitude l k) *
      (legendre l (cosAngle e x) : ℝ) = (∑' l : ℕ, (2 * (l : ℂ) + 1) * L.scatteredPart l k ‖x‖ *
        (legendre l (cosAngle e x) : ℝ)) - L.ampAt k e x := by
    rw [ampAt, ← s1.tsum_sub s2]
    exact tsum_congr fun l => by ring
  have hE : Complex.exp (Complex.I * (k * ‖x‖ : ℝ)) * Complex.exp (-(Complex.I * (k * ‖x‖ : ℝ))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [e1, ← h, rest, outgoing]
  field_simp
  linear_combination -(‖x‖ * (L.waveInSpace k e x - Complex.exp (Complex.I * (inner ℝ (k • e) x : ℝ)))) * hE

/-- The wave numbers of a range, as vectors. -/
lemma shell_facts {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) {K : Space3} (hK : ‖K‖ ∈ Icc k₁ k₂) :
    0 < ‖K‖ ∧ ‖‖K‖⁻¹ • K‖ = 1 := by
  have h := hk₁.trans_le hK.1
  exact ⟨h, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h.ne']⟩

private lemma continuousOn_cosAngle {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) :
    ContinuousOn (fun y : Space3 × Space3 => cosAngle (‖y.1‖⁻¹ • y.1) y.2)
      ({K | ‖K‖ ∈ Icc k₁ k₂} ×ˢ {x | x ≠ 0}) := by
  have h1 : ContinuousOn (fun y : Space3 × Space3 => ‖y.1‖⁻¹) ({K | ‖K‖ ∈ Icc k₁ k₂} ×ˢ {x | x ≠ 0}) :=
    ContinuousOn.inv₀ (f := fun y : Space3 × Space3 => ‖y.1‖) (continuous_norm.comp continuous_fst).continuousOn
      fun y hy => (hk₁.trans_le hy.1.1).ne'
  have h2 : ContinuousOn (fun y : Space3 × Space3 => ‖y.2‖⁻¹) ({K | ‖K‖ ∈ Icc k₁ k₂} ×ˢ {x | x ≠ 0}) :=
    ContinuousOn.inv₀ (f := fun y : Space3 × Space3 => ‖y.2‖) (continuous_norm.comp continuous_snd).continuousOn
      fun y hy => norm_ne_zero_iff.2 hy.2
  have h3 : Continuous fun y : Space3 × Space3 => (inner ℝ y.1 y.2 : ℝ) := by fun_prop
  refine ((h1.mul h3.continuousOn).mul h2).congr fun y _ => ?_
  simp only [cosAngle, inner_smul_left, conj_trivial, Pi.mul_apply]

section
include hR hD hk₁ hk₂

/-- **The exact wave is the plane wave plus the outgoing wave, up to a rest of the size
`r^{-1}(1+r)^{-5/8}`**, with one constant for all energies of a range, all beams and all directions. -/
theorem exists_range_bound : ∃ H, 0 ≤ H ∧ ∀ k ∈ Icc k₁ k₂, ∀ e : Space3, ‖e‖ = 1 → ∀ x : Space3,
    ‖L.ampAt k e x‖ ≤ H ∧ (L.core < ‖x‖ → ‖L.rest k e x‖ ≤ H * (1 + ‖x‖) ^ (-(5 / 8) : ℝ) / ‖x‖) := by
  obtain ⟨b, hb0, hb, hs⟩ := exists_wave_bounds hR hD hk₁ hk₂
  refine ⟨∑' l : ℕ, (2 * (l : ℝ) + 1) * b l, tsum_nonneg fun l => mul_nonneg (by positivity) (hb0 l),
    fun k hk e he x => ⟨?_, fun hx => ?_⟩⟩
  · exact tsum_of_norm_bounded hs.hasSum fun l => norm_term_le l (hb l k hk).1 (abs_cosAngle_le he x)
  · have hk0 := hk₁.trans_le hk.1
    have hr0 := L.core_nonneg.trans_lt hx
    rw [rest_eq hR hD hk0 he hx, norm_mul, norm_div, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
      Complex.norm_real, norm_norm, one_div, inv_mul_eq_div]
    gcongr
    rw [← tsum_mul_right]
    refine tsum_of_norm_bounded (hs.mul_right _).hasSum fun l => ?_
    exact (norm_term_le l ((hb l k hk).2 _ hx) (abs_cosAngle_le he x)).trans (mul_assoc _ _ _).ge

/-- The amplitude is continuous in the wave vector and the direction together. -/
theorem continuousOn_ampAt : ContinuousOn (fun y : Space3 × Space3 => L.ampAt ‖y.1‖ (‖y.1‖⁻¹ • y.1) y.2)
    ({K | ‖K‖ ∈ Icc k₁ k₂} ×ˢ {x | x ≠ 0}) := by
  obtain ⟨b, hb0, hb, hs⟩ := exists_wave_bounds hR hD hk₁ hk₂
  refine continuousOn_tsum (fun l => ?_) hs fun l y hy => ?_
  · have c1 : ContinuousOn (fun y : Space3 × Space3 => ‖y.1‖) ({K | ‖K‖ ∈ Icc k₁ k₂} ×ˢ {x | x ≠ 0}) :=
      (continuous_norm.comp continuous_fst).continuousOn
    have c2 : ContinuousOn (fun y : Space3 × Space3 => L.partialAmplitude l ‖y.1‖)
        ({K | ‖K‖ ∈ Icc k₁ k₂} ×ˢ {x | x ≠ 0}) :=
      ContinuousOn.comp (g := L.partialAmplitude l) (f := fun y : Space3 × Space3 => ‖y.1‖)
        (continuousOn_partialAmplitude hR hD l) c1 fun y hy => hk₁.trans_le hy.1.1
    have c3 : ContinuousOn (fun y : Space3 × Space3 => ((legendre l (cosAngle (‖y.1‖⁻¹ • y.1) y.2) : ℝ) : ℂ))
        ({K | ‖K‖ ∈ Icc k₁ k₂} ×ˢ {x | x ≠ 0}) :=
      (Complex.continuous_ofReal.comp (continuous_legendre l)).comp_continuousOn (continuousOn_cosAngle hk₁)
    exact (continuousOn_const.mul c2).mul c3
  · obtain ⟨-, he⟩ := shell_facts hk₁ hy.1
    exact norm_term_le l (hb l _ hy.1).1 (abs_cosAngle_le he _)

/-- At any place the rest is continuous in the wave vector. -/
theorem continuousOn_rest {x : Space3} (hx : L.core < ‖x‖) :
    ContinuousOn (fun K : Space3 => L.rest ‖K‖ (‖K‖⁻¹ • K) x) {K | ‖K‖ ∈ Icc k₁ k₂} := by
  obtain ⟨b, hb0, hb, hs⟩ := exists_wave_bounds hR hD hk₁ hk₂
  have hr0 := L.core_nonneg.trans_lt hx
  have hx0 : x ≠ 0 := norm_ne_zero_iff.1 hr0.ne'
  have hpos : ∀ K ∈ {K : Space3 | ‖K‖ ∈ Icc k₁ k₂}, ‖K‖ ∈ Ioi (0 : ℝ) := fun K hK => hk₁.trans_le hK.1
  have h : ContinuousOn (fun K : Space3 => Complex.exp (Complex.I * (‖K‖ * ‖x‖ : ℝ)) / ‖x‖ * ∑' l : ℕ,
      (2 * (l : ℂ) + 1) * (L.scatteredPart l ‖K‖ ‖x‖ - L.partialAmplitude l ‖K‖) *
        (legendre l (cosAngle (‖K‖⁻¹ • K) x) : ℝ)) {K | ‖K‖ ∈ Icc k₁ k₂} := by
    have c1 : ContinuousOn (fun K : Space3 => ‖K‖) {K | ‖K‖ ∈ Icc k₁ k₂} := continuous_norm.continuousOn
    have c0 : Continuous fun K : Space3 => Complex.exp (Complex.I * (‖K‖ * ‖x‖ : ℝ)) / ‖x‖ := by fun_prop
    refine c0.continuousOn.mul ?_
    refine continuousOn_tsum (fun l => ?_) (hs.mul_right ((1 + ‖x‖) ^ (-(5 / 8) : ℝ))) fun l K hK => ?_
    · have c2 : ContinuousOn (fun K : Space3 => L.partialAmplitude l ‖K‖) {K | ‖K‖ ∈ Icc k₁ k₂} :=
        ContinuousOn.comp (g := L.partialAmplitude l) (f := fun K : Space3 => ‖K‖)
          (continuousOn_partialAmplitude hR hD l) c1 hpos
      have c3 : ContinuousOn (fun K : Space3 => L.scatteredPart l ‖K‖ ‖x‖) {K | ‖K‖ ∈ Icc k₁ k₂} :=
        ContinuousOn.comp (g := fun k => L.scatteredPart l k ‖x‖) (f := fun K : Space3 => ‖K‖)
          (continuousOn_scatteredPart_energy hR hD l hx) c1 hpos
      have c4 : ContinuousOn (fun K : Space3 => cosAngle (‖K‖⁻¹ • K) x) {K | ‖K‖ ∈ Icc k₁ k₂} :=
        ContinuousOn.comp (g := fun y : Space3 × Space3 => cosAngle (‖y.1‖⁻¹ • y.1) y.2)
          (f := fun K : Space3 => (K, x)) (continuousOn_cosAngle (k₂ := k₂) hk₁)
          (by fun_prop : Continuous fun K : Space3 => (K, x)).continuousOn fun K hK => ⟨hK, hx0⟩
      have c5 : ContinuousOn (fun K : Space3 => ((legendre l (cosAngle (‖K‖⁻¹ • K) x) : ℝ) : ℂ))
          {K | ‖K‖ ∈ Icc k₁ k₂} :=
        (Complex.continuous_ofReal.comp (continuous_legendre l)).comp_continuousOn c4
      exact (continuousOn_const.mul (c3.sub c2)).mul c5
    · obtain ⟨-, he⟩ := shell_facts hk₁ hK
      exact (norm_term_le l ((hb l _ hK).2 _ hx) (abs_cosAngle_le he _)).trans (mul_assoc _ _ _).ge
  exact h.congr fun K hK => rest_eq hR hD (hpos K hK) (shell_facts hk₁ hK).2 hx

/-- For any wave vector the rest is continuous beyond the core. -/
theorem continuousOn_rest_place {K : Space3} (hK : ‖K‖ ∈ Icc k₁ k₂) :
    ContinuousOn (L.rest ‖K‖ (‖K‖⁻¹ • K)) {x | L.core < ‖x‖} := by
  obtain ⟨h0, he⟩ := shell_facts hk₁ hK
  have hne : ∀ x ∈ {x : Space3 | L.core < ‖x‖}, x ≠ 0 := fun x hx =>
    norm_ne_zero_iff.1 (L.core_nonneg.trans_lt hx).ne'
  refine ((isScatteringWave_waveInSpace hR hD h0 he).continuousOn.sub (by fun_prop)).sub ?_
  refine ContinuousOn.div (ContinuousOn.mul ?_ (by fun_prop)) (by fun_prop) fun x hx => ?_
  · exact (continuousOn_ampAt hR hD hk₁ hk₂).comp (f := fun x : Space3 => (K, x)) (by fun_prop)
      fun x hx => ⟨hK, hne x hx⟩
  · exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne x hx))

end

end LongTail

end PhyslibColdAtoms.Scattering
