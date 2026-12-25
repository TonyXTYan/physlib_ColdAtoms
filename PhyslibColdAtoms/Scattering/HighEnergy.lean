/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.WavesOfARange
import PhyslibColdAtoms.Scattering.OutMomenta

/-!
# The scattering amplitude at high energy

## Overview

A Gaussian packet has all momenta, so its scattered part needs the amplitude `f` at every wave number `k`. For a packet the tail of the Gaussian falls faster than any exponential. It is enough to know that `k f` grows at most like an
exponential of `k`, and that is what this file proves, for the whole potential with its core and its tail.

Only the waves with `l` up to a power of `k` feel the core. Each of them has at most the amplitude `1/k`. All higher waves are small, with explicit bounds.

## Key results

* `ExpBound` : a function of `k > 0` that grows at most like an exponential.
* `LongTail.expBound_amplitude` : **`k f` grows at most like an exponential of `k`**, for all directions at once.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open scoped Topology

/-! ## A. At most an exponential -/

/-- The function grows at most like an exponential, from `k = 0` on. -/
def ExpBound (g : ℝ → ℝ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 0 < k → |g k| ≤ C * Real.exp (C * k)

namespace ExpBound

variable {f g : ℝ → ℝ}

lemma mono (hg : ExpBound g) (h : ∀ k, 0 < k → |f k| ≤ |g k|) : ExpBound f := by
  obtain ⟨C, hC, h1⟩ := hg
  exact ⟨C, hC, fun k hk => (h k hk).trans (h1 k hk)⟩

lemma const (c : ℝ) : ExpBound fun _ => c := ⟨|c|, abs_nonneg c, fun _ hk => le_mul_of_one_le_right (abs_nonneg c) (Real.one_le_exp (by positivity))⟩

lemma id : ExpBound fun k => k := ⟨1, zero_le_one, fun k hk => by rw [abs_of_pos hk, one_mul, one_mul]; linarith [Real.add_one_le_exp k]⟩

lemma exp (c : ℝ) : ExpBound fun k => Real.exp (c * k) := ⟨|c| + 1, by positivity, fun k hk => by
  rw [abs_of_pos (Real.exp_pos _)]
  have h1 : Real.exp (c * k) ≤ Real.exp ((|c| + 1) * k) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith [le_abs_self c]) hk.le)
  exact h1.trans (le_mul_of_one_le_left (Real.exp_pos _).le (by linarith [abs_nonneg c]))⟩

lemma add (hf : ExpBound f) (hg : ExpBound g) : ExpBound fun k => f k + g k := by
  obtain ⟨C, hC, h1⟩ := hf
  obtain ⟨C', hC', h2⟩ := hg
  refine ⟨C + C', by positivity, fun k hk => (abs_add_le _ _).trans ?_⟩
  have e1 : Real.exp (C * k) ≤ Real.exp ((C + C') * k) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) hk.le)
  have e2 : Real.exp (C' * k) ≤ Real.exp ((C + C') * k) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) hk.le)
  rw [add_mul]
  exact add_le_add ((h1 k hk).trans (mul_le_mul_of_nonneg_left e1 hC)) ((h2 k hk).trans (mul_le_mul_of_nonneg_left e2 hC'))

lemma mul (hf : ExpBound f) (hg : ExpBound g) : ExpBound fun k => f k * g k := by
  obtain ⟨C, hC, h1⟩ := hf
  obtain ⟨C', hC', h2⟩ := hg
  refine ⟨C * C' + C + C', by positivity, fun k hk => ?_⟩
  rw [abs_mul]
  calc _ ≤ C * Real.exp (C * k) * (C' * Real.exp (C' * k)) := mul_le_mul (h1 k hk) (h2 k hk) (abs_nonneg _) (by positivity)
    _ = C * C' * Real.exp ((C + C') * k) := by rw [add_mul, Real.exp_add]; ring
    _ ≤ _ := mul_le_mul (by linarith) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hC hC']) hk.le)) (Real.exp_pos _).le (by positivity)

lemma pow (hf : ExpBound f) (n : ℕ) : ExpBound fun k => f k ^ n := by
  induction n with
  | zero => simpa using const 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

lemma const_mul (c : ℝ) (hf : ExpBound f) : ExpBound fun k => c * f k := (const c).mul hf

end ExpBound

/-! ## B. One high wave -/

/-- `(2l+1)‼` grows faster than `l!` times any power. -/
lemma exists_series_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 0 < X → ∀ l : ℕ, X ^ l / ((2 * l + 1).doubleFactorial : ℕ) ≤ C * Real.exp X * (((l : ℝ) + 1) ^ 10)⁻¹ := by
  have h1 : Tendsto (fun l : ℕ => ((l + 1 : ℕ) : ℝ) ^ 10 / 2 ^ (l + 1)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).2 (tendsto_pow_const_div_const_pow_of_one_lt 10 (one_lt_two : (1 : ℝ) < 2))
  obtain ⟨C, hC⟩ := h1.bddAbove_range
  have fac : ∀ l : ℕ, 2 ^ l * l.factorial ≤ (2 * l + 1).doubleFactorial := fun l => by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [show 2 * (l + 1) + 1 = 2 * l + 1 + 2 by ring, Nat.doubleFactorial_add_two, Nat.factorial_succ, pow_succ]
      calc 2 ^ l * 2 * ((l + 1) * l.factorial) = (2 * (l + 1)) * (2 ^ l * l.factorial) := by ring
        _ ≤ _ := Nat.mul_le_mul (by omega) ih
  have C0 : 0 ≤ C := le_trans (by positivity) (hC ⟨0, rfl⟩)
  refine ⟨2 * C, by positivity, fun X hX l => ?_⟩
  have a1 : ((l : ℝ) + 1) ^ 10 ≤ C * (2 ^ l * 2) := by
    have := hC ⟨l, rfl⟩
    simp only at this
    rw [div_le_iff₀ (by positivity)] at this
    push_cast at this; rwa [pow_succ] at this
  have a2 : (2 : ℝ) ^ l * l.factorial ≤ ((2 * l + 1).doubleFactorial : ℕ) := by exact_mod_cast fac l
  have a3 := Real.pow_div_factorial_le_exp X hX.le l
  have f0 : (0 : ℝ) < l.factorial := by exact_mod_cast l.factorial_pos
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc X ^ l / ((2 * l + 1).doubleFactorial : ℕ) * ((l : ℝ) + 1) ^ 10 ≤ X ^ l / (2 ^ l * l.factorial) * (C * (2 ^ l * 2)) := by gcongr
    _ = 2 * C * (X ^ l / l.factorial) := by field_simp
    _ ≤ _ := by gcongr

namespace LongTail

variable {L : LongTail} {D k : ℝ} (hD : ∀ r, L.core < r → |L.U r| ≤ D / r ^ 6) (hk : 0 < k)
include hD hk

/-- **The size of a high wave far away**, with every constant explicit. -/
lemma abs_farCos_le {l : ℕ} (hl : 10 + 2 * (90 + (L.bound + D)) + 64 * D * k ^ 4 + 2 * k * L.core ≤ l) {r₁ E : ℝ} (hr₁ : L.core < r₁) (h2 : 4 * k * r₁ ≤ l) (hE : 0 ≤ E)
    (e0 : |freeS l (k * r₁)| ≤ E * (((l : ℝ) + 1) ^ 9)⁻¹) (e1 : |freeS' l (k * r₁)| ≤ E * (((l : ℝ) + 1) ^ 9)⁻¹) (hl1 : 1 ≤ l) :
    |L.farCos l k| ≤ (3 * (4 * k * r₁) ^ 4 + E + 2304 * D * k ^ 4 + 24 * E * (4 * k * r₁) ^ 3 + 6 * E * (4 * k * r₁) ^ 4) * (rootL l ^ 7)⁻¹ * L.farNorm l k := by
  have hr0 := L.core_nonneg.trans_lt hr₁
  have h := highWave_of_large hD hk hl
  have D0 := h.D_nonneg
  obtain ⟨tA, tB, -⟩ := tendsto_factors hr₁ (fun r hr => hD r (hr₁.trans hr)) hk l
  obtain ⟨g1, g2, g3, g4, g5⟩ := rootL_facts hl1
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = rootL l := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = L.farNorm l k := ⟨_, rfl⟩
  have n0 : 0 ≤ n := by rw [hn]; exact L.farNorm_nonneg l
  rw [← hσ] at g1 g2 g3 g4 g5 h
  obtain ⟨z, hz⟩ : ∃ z, z = 4 * k * r₁ := ⟨_, rfl⟩
  have z0 : 0 < z := by rw [hz]; positivity
  have zσ : z ≤ σ ^ 2 := by rw [hz]; linarith
  have p9 : (((l : ℝ) + 1) ^ 9)⁻¹ ≤ (σ ^ 7)⁻¹ := inv_anti₀ (by positivity) ((pow_le_pow_right₀ g4 (by norm_num : 7 ≤ 9)).trans (pow_le_pow_left₀ g1.le g5 9))
  obtain ⟨ε, hε⟩ : ∃ ε, ε = E * (((l : ℝ) + 1) ^ 9)⁻¹ := ⟨_, rfl⟩
  have ε0 : 0 ≤ ε := by rw [hε]; positivity
  have ε1 : ε ≤ E * (σ ^ 7)⁻¹ := by rw [hε]; gcongr
  have ε2 : ε ≤ E * σ⁻¹ := ε1.trans (mul_le_mul_of_nonneg_left (inv_anti₀ g1 (le_self_pow₀ g4 (by norm_num))) hE)
  obtain ⟨v, hv⟩ : ∃ v, v = (2 * r₁ / (σ ^ 2 / (2 * k))) ^ 10 * (3 * σ * n) := ⟨_, rfl⟩
  have key := fun r hr => (h.abs_sub_free_le tA tB (L.farNorm_nonneg l) (L.farNorm_sq l) hr₁ (by rw [le_div_iff₀ (by positivity)]; rw [hz] at zσ; linarith) ε0 (by rw [hε]; exact e0) (by rw [hε]; exact e1)
    (v := v) (by rw [hv, hn]) rfl (r := r) hr).2
  -- the bound at the start
  have w : 2 * r₁ / (σ ^ 2 / (2 * k)) = z / σ ^ 2 := by rw [hz]; field_simp; ring
  have w1 : z / σ ^ 2 ≤ 1 := (div_le_one (by positivity)).2 zσ
  have w0 : 0 ≤ z / σ ^ 2 := by positivity
  have small : ∀ m ≤ 10, v ≤ z ^ m / σ ^ (2 * m) * (3 * σ * n) := fun m hm => by
    rw [hv, w, pow_mul, ← div_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one w0 w1 hm) (by positivity)
  have v4 : v ≤ 3 * z ^ 4 * (σ ^ 7)⁻¹ * n := (small 4 (by norm_num)).trans_eq (by field_simp)
  have v3 : v ≤ 3 * z ^ 4 * (σ ^ 7)⁻¹ * n := v4
  have vq : v * (1 / (k * r₁) + 1) ≤ (12 * z ^ 3 + 3 * z ^ 4) * (σ ^ 7)⁻¹ * n := by
    have : 1 / (k * r₁) = 4 / z := by rw [hz]; field_simp
    rw [this]
    calc _ ≤ 3 * z ^ 4 * (σ ^ 7)⁻¹ * n * (4 / z + 1) := by gcongr
      _ = _ := by field_simp; ring
  have v0 : 0 ≤ v := by rw [hv]; positivity
  have total : v + n * ε + 2 * σ * (3 * (384 * D * k ^ 4 * n / σ ^ 8) + v * ε * (1 / (k * r₁) + 1)) ≤
      (3 * z ^ 4 + E + 2304 * D * k ^ 4 + 24 * E * z ^ 3 + 6 * E * z ^ 4) * (σ ^ 7)⁻¹ * n := by
    have t1 : n * ε ≤ E * (σ ^ 7)⁻¹ * n := by rw [mul_comm]; gcongr
    have t2 : 2 * σ * (3 * (384 * D * k ^ 4 * n / σ ^ 8)) = 2304 * D * k ^ 4 * (σ ^ 7)⁻¹ * n := by field_simp; ring
    have t3 : 2 * σ * (v * ε * (1 / (k * r₁) + 1)) ≤ (24 * E * z ^ 3 + 6 * E * z ^ 4) * (σ ^ 7)⁻¹ * n := by
      calc _ = 2 * σ * ε * (v * (1 / (k * r₁) + 1)) := by ring
        _ ≤ 2 * σ * (E * σ⁻¹) * ((12 * z ^ 3 + 3 * z ^ 4) * (σ ^ 7)⁻¹ * n) := by gcongr
        _ = _ := by field_simp; ring
    rw [mul_add, t2]
    linarith
  rw [← hz, ← hσ, ← hn]
  obtain ⟨T, hT⟩ : ∃ T, T = (3 * z ^ 4 + E + 2304 * D * k ^ 4 + 24 * E * z ^ 3 + 6 * E * z ^ 4) * (σ ^ 7)⁻¹ * n := ⟨_, rfl⟩
  rw [← hT] at total ⊢
  -- where the free wave has its full height
  obtain ⟨x, hx⟩ : ∃ x : ℕ → ℝ, x = fun m : ℕ => l * (Real.pi / 2) + Real.pi / 2 + m * (2 * Real.pi) := ⟨_, rfl⟩
  have hπ := Real.pi_pos
  have xt : Tendsto x atTop atTop := by
    rw [hx]; exact tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
  have f1 : Tendsto (fun m => freeS l (x m)) atTop (𝓝 1) := by
    have k1 := (tendsto_freeS l).comp xt
    have : ∀ m, Real.sin (x m - l * (Real.pi / 2)) = 1 := fun m => by
      rw [hx]; simp only
      rw [show l * (Real.pi / 2) + Real.pi / 2 + m * (2 * Real.pi) - l * (Real.pi / 2) = Real.pi / 2 + m * (2 * Real.pi) by ring, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
    have k2 := k1.add_const 1
    refine (k2.congr fun m => ?_).trans (by rw [zero_add])
    simp only [Function.comp, this]; ring
  have lim : Tendsto (fun m => |L.farCos l k * freeS l (x m)|) atTop (𝓝 |L.farCos l k * 1|) := (f1.const_mul _).abs
  rw [mul_one] at lim
  refine le_of_tendsto lim ?_
  filter_upwards [xt.eventually_ge_atTop (k * r₁)] with m hm
  have := key (x m / k) (by rw [le_div_iff₀ hk]; linarith)
  rw [mul_div_cancel₀ _ hk.ne', ← hn] at this
  exact this.trans total

omit hD hk in
/-- No partial amplitude is larger than `1/k`. -/
lemma mul_norm_partialAmplitude (hk : 0 < k) (l : ℕ) : k * ‖L.partialAmplitude l k‖ = |L.farCos l k| / L.farNorm l k := by
  rw [partialAmplitude, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hk]
  have : ‖(L.farSin l k : ℂ) - Complex.I * L.farCos l k‖ = L.farNorm l k := L.norm_farFactor l k
  rw [this]; field_simp

omit hk in
/-- **`k f` grows at most like an exponential of `k`**, for all directions at once. -/
theorem expBound_amplitude : ∃ g : ℝ → ℝ, ExpBound g ∧ ∀ k, 0 < k → 0 ≤ g k ∧ ∀ e : Space3, ‖e‖ = 1 → ∀ n : Direction, k * ‖L.fullAmplitude k e n‖ ≤ g k := by
  obtain ⟨C, C0, hC⟩ := exists_series_bound
  obtain ⟨r₁, hr⟩ : ∃ r₁, r₁ = L.core + 1 := ⟨_, rfl⟩
  have hr₁ : L.core < r₁ := by rw [hr]; exact lt_add_one _
  have hr0 := L.core_nonneg.trans_lt hr₁
  have D0 : 0 ≤ D := by
    have h1 := (abs_nonneg _).trans (hD r₁ hr₁)
    exact (div_nonneg_iff.1 h1).elim (·.1) fun h => absurd h.2 (not_le.2 (by positivity))
  have B0 := L.boundedBy.nonneg
  obtain ⟨E, hE⟩ : ∃ E : ℝ → ℝ, E = fun k => (1 + k * r₁ + (k * r₁) ^ 2) * (C * Real.exp (k * r₁)) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ → ℝ, P = fun k => 3 * (4 * k * r₁) ^ 4 + E k + 2304 * D * k ^ 4 + 24 * E k * (4 * k * r₁) ^ 3 + 6 * E k * (4 * k * r₁) ^ 4 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ → ℝ, N = fun k => 12 + 2 * (90 + (L.bound + D)) + 64 * D * k ^ 4 + 2 * k * L.core + 4 * k * r₁ := ⟨_, rfl⟩
  have core0 := L.core_nonneg
  have s2 : Summable fun l : ℕ => 3 * (((l : ℝ) + 1) ^ 2)⁻¹ := by
    have := (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 (one_lt_two : 1 < 2))
    exact (this.congr fun l => by push_cast; rfl).mul_left 3
  obtain ⟨A, hA⟩ : ∃ s, s = ∑' l : ℕ, 3 * (((l : ℝ) + 1) ^ 2)⁻¹ := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; exact tsum_nonneg fun _ => by positivity
  have xk : ExpBound fun k => k * r₁ := ExpBound.id.mul (.const _)
  have xz : ExpBound fun k => 4 * k * r₁ := (ExpBound.id.const_mul 4).mul (.const _)
  have xE : ExpBound E := by
    rw [hE]; exact (((ExpBound.const 1).add xk).add (xk.pow 2)).mul (((ExpBound.exp r₁).mono fun k _ => by rw [mul_comm]).const_mul C)
  have xP : ExpBound P := by
    rw [hP]
    exact (((((xz.pow 4).const_mul 3).add xE).add ((ExpBound.id.pow 4).const_mul (2304 * D))).add ((xE.const_mul 24).mul (xz.pow 3))).add ((xE.const_mul 6).mul (xz.pow 4))
  have xN : ExpBound N := by
    rw [hN]
    exact ((((ExpBound.const _).add ((ExpBound.id.pow 4).const_mul (64 * D)))).add ((ExpBound.id.const_mul 2).mul (.const _))).add xz
  refine ⟨fun k => (N k + 1) * (2 * (N k + 1) + 1) + P k * A, ((xN.add (.const 1)).mul (((xN.add (.const 1)).const_mul 2).add (.const 1))).add (xP.mul (.const _)), fun k hk => ?_⟩
  have E0 : 0 ≤ E k := by rw [hE]; positivity
  have P0 : 0 ≤ P k := by rw [hP]; positivity
  have N0 : 0 ≤ N k := by rw [hN]; positivity
  refine ⟨by positivity, fun e he n => ?_⟩
  -- one wave
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈N k⌉₊ := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ → ℝ, M = fun l => (if l < m then 2 * (l : ℝ) + 1 else 0) + P k * (3 * (((l : ℝ) + 1) ^ 2)⁻¹) := ⟨_, rfl⟩
  have one : ∀ l, k * ‖L.waveOf k e l n‖ ≤ M l := fun l => by
    have n0 := farNorm_pos hr₁ (fun r hr => hD r (hr₁.trans hr)) hk l
    have h2 := abs_legendre_le_one l (abs_inner_direction_le he n)
    have h3 : ‖(2 * (l : ℂ) + 1)‖ = 2 * l + 1 := by
      rw [show (2 * (l : ℂ) + 1) = ((2 * l + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h4 : k * ‖L.waveOf k e l n‖ ≤ (2 * l + 1) * (|L.farCos l k| / L.farNorm l k) := by
      rw [waveOf, norm_mul, norm_mul, h3, Complex.norm_real, Real.norm_eq_abs, ← mul_norm_partialAmplitude hk]
      calc _ ≤ k * ((2 * l + 1) * ‖L.partialAmplitude l k‖ * 1) := by gcongr
        _ = _ := by ring
    refine h4.trans ?_
    rw [hM]; simp only
    have tail0 : 0 ≤ P k * (3 * (((l : ℝ) + 1) ^ 2)⁻¹) := by positivity
    split_ifs with hlm
    · have : |L.farCos l k| / L.farNorm l k ≤ 1 := (div_le_one n0).2 (abs_le_of_sq_le_sq (by rw [L.farNorm_sq]; nlinarith [sq_nonneg (L.farSin l k)]) n0.le)
      nlinarith
    · have hl : N k ≤ l := (Nat.le_ceil _).trans (by rw [← hm]; exact_mod_cast not_lt.1 hlm)
      rw [hN] at hl; simp only at hl
      have a1 : 0 ≤ 64 * D * k ^ 4 := by positivity
      have a2 : 0 ≤ 2 * k * L.core := by positivity
      have a3 : 0 ≤ 4 * k * r₁ := by positivity
      have hl1 : 1 ≤ l := by have : (1 : ℝ) ≤ l := by linarith
                             exact_mod_cast this
      obtain ⟨c0, c1⟩ := freeS_bound_of (C := C * Real.exp (k * r₁)) (X := k * r₁) (by positivity) (hC _ (by positivity))
      obtain ⟨d0, d1⟩ := c1 (k * r₁) (by positivity) le_rfl l
      have big := abs_farCos_le hD hk (l := l) (by linarith) hr₁ (E := E k) (by linarith) E0 (by rw [hE]; exact d0) (by rw [hE]; exact d1) hl1
      have hPk : P k = 3 * (4 * k * r₁) ^ 4 + E k + 2304 * D * k ^ 4 + 24 * E k * (4 * k * r₁) ^ 3 + 6 * E k * (4 * k * r₁) ^ 4 := by rw [hP]
      rw [← hPk] at big
      have q1 : |L.farCos l k| / L.farNorm l k ≤ P k * (rootL l ^ 7)⁻¹ := (div_le_iff₀ n0).2 big
      obtain ⟨g1, g2, g3, g4, g5⟩ := rootL_facts hl1
      have l1 : (1 : ℝ) ≤ l := by exact_mod_cast hl1
      have q2 : (2 * (l : ℝ) + 1) * (rootL l ^ 7)⁻¹ ≤ 3 * (((l : ℝ) + 1) ^ 2)⁻¹ := by
        have c1 : (l : ℝ) ^ 3 ≤ rootL l ^ 7 := by
          calc (l : ℝ) ^ 3 ≤ (rootL l ^ 2) ^ 3 := by gcongr
            _ = rootL l ^ 6 := by ring
            _ ≤ _ := pow_le_pow_right₀ g4 (by norm_num)
        have l10 : (10 : ℝ) ≤ l := by linarith
        rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
        calc _ ≤ 3 * (l : ℝ) ^ 3 := by nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ l) (sq_nonneg ((l:ℝ) - 10))]
          _ ≤ _ := by gcongr
      calc _ ≤ (2 * (l : ℝ) + 1) * (P k * (rootL l ^ 7)⁻¹) := by gcongr
        _ = P k * ((2 * (l : ℝ) + 1) * (rootL l ^ 7)⁻¹) := by ring
        _ ≤ _ := by rw [zero_add]; gcongr
  have s1 : Summable fun l : ℕ => if l < m then 2 * (l : ℝ) + 1 else 0 := summable_of_ne_finset_zero (s := Finset.range m) fun l hl => by simp at hl; simp [not_lt.2 hl]
  have sM : Summable M := by rw [hM]; exact s1.add (s2.mul_left _)
  have sW : Summable fun l => ‖L.waveOf k e l n‖ := (sM.mul_left k⁻¹).of_nonneg_of_le (fun _ => norm_nonneg _) fun l => by
    rw [← div_eq_inv_mul, le_div_iff₀ hk]; linarith [one l]
  have total : ∑' l, M l ≤ (N k + 1) * (2 * (N k + 1) + 1) + P k * A := by
    rw [hM, s1.tsum_add (s2.mul_left _), tsum_mul_left, ← hA]
    refine add_le_add_left ?_ _
    rw [tsum_eq_sum (s := Finset.range m) fun l hl => by simp at hl; simp [not_lt.2 hl]]
    have mN : (m : ℝ) ≤ N k + 1 := by rw [hm]; exact (Nat.ceil_lt_add_one N0).le
    calc _ ≤ ∑ l ∈ Finset.range m, (2 * (N k + 1) + 1) := Finset.sum_le_sum fun l hl => by
          have := Finset.mem_range.1 hl
          have : (l : ℝ) ≤ m := by exact_mod_cast this.le
          rw [ite_eq_left (Finset.mem_range.1 hl)]; linarith
      _ = m * (2 * (N k + 1) + 1) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ _ := by gcongr
  calc k * ‖L.fullAmplitude k e n‖ ≤ k * ∑' l, ‖L.waveOf k e l n‖ := mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm sW) hk.le
    _ = ∑' l, k * ‖L.waveOf k e l n‖ := tsum_mul_left.symm
    _ ≤ ∑' l, M l := (sW.mul_left k).tsum_le_tsum one sM
    _ ≤ _ := total

end LongTail

end PhyslibColdAtoms.Scattering
