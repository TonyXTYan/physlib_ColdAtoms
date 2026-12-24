/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds
import PhyslibColdAtoms.BoseGas.TrapCondensation

/-!
# The saturated number of excited atoms beyond the leading term

## Overview

`excited x 1` is the largest number of atoms that the excited levels of a harmonic trap can hold,
with `xᵢ = ħωᵢ/kT`. For small `xᵢ` it is `ζ(d)/∏ xᵢ` to leading order (`tendsto_excited`). Here is
the next term, `ζ(d-1) ∑ xᵢ / (2 ∏ xᵢ)`, which comes from the spacing of the levels: each
Boltzmann sum `1/(1 - e^{-y})` is `1/y + 1/2 + …` and not only `1/y`.

## Key results

* `tendsto_excited_second` : in `d ≥ 3` dimensions, with `xᵢ = s wᵢ` and `s → 0`,
  `s^{d-1} (excited x 1 - ζ(d)/∏ xᵢ) → ζ(d-1) ∑ wᵢ / (2 ∏ wᵢ)`.
* `excited_three_ge`, `excited_three_le` : in space, for **every** `x`, the two terms are correct up
  to `(∑ xᵢ)²/∏ xᵢ` from below and `(∑ xᵢ)²/∏ xᵢ · (3/4 + log(1 + 1/min xᵢ)/4)` from above.

In the plane the next term contains a logarithm and is not treated. The sum over levels is not
replaced by an integral anywhere.
-/

namespace PhyslibColdAtoms

open Filter Topology Finset
open Real (exp)

/-! ## A. One Boltzmann sum -/

theorem inv_one_sub_exp {y : ℝ} (hy : 0 < y) : (1 - exp (-y))⁻¹ = 1 + bose y := by
  have h : 1 - exp (-y) ≠ 0 := (sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))).ne'
  rw [bose_eq]; field_simp; ring

/-- `bose y ≤ 1/(y + y²/2)`. -/
theorem bose_le_quadratic {y : ℝ} (hy : 0 < y) : bose y ≤ 1 / (y + y ^ 2 / 2) :=
  one_div_le_one_div_of_le (by positivity) (by linarith [Real.quadratic_le_exp_of_nonneg hy.le])

theorem bose_le_inv_sq {y : ℝ} (hy : 0 < y) : bose y ≤ 1 / y ^ 2 := by
  refine one_div_le_one_div_of_le (by positivity) ?_
  have h := Real.sum_le_exp_of_nonneg hy.le 4
  norm_num [sum_range_succ, Nat.factorial] at h
  nlinarith [mul_nonneg hy.le (sq_nonneg (y - 3 / 2)), hy]

/-- `1/(1 - e^{-y}) = 1/y + 1/2 + …` as `y → 0`. -/
theorem tendsto_bose_sub_inv : Tendsto (fun y => 1 + bose y - 1 / y) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have h : Tendsto (fun y : ℝ => 1 - 1 / (2 + y)) (𝓝[>] 0) (𝓝 (1 / 2)) := by
    have hc : ContinuousAt (fun y : ℝ => 1 - 1 / (2 + y)) 0 := by
      fun_prop (disch := norm_num)
    have h1 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    norm_num at h1 ⊢
    exact h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    linarith [inv_sub_half_lt_bose hy]
  · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    have h1 := bose_le_quadratic hy
    have e : 1 / (y + y ^ 2 / 2) = 1 / y - 1 / (2 + y) := by field_simp; ring
    linarith

/-! ## B. The next term in any dimension `d ≥ 3` -/

/-- Derivative at `0` of a product of factors `αᵢ + s hᵢ(s)`. -/
private theorem tendsto_prod_slope {ι : Type*} (A : Finset ι) {α η : ι → ℝ} {h : ι → ℝ → ℝ}
    (hα : ∀ i, α i ≠ 0) (hh : ∀ i, Tendsto (h i) (𝓝[>] 0) (𝓝 (η i))) :
    Tendsto (fun s : ℝ => (∏ i ∈ A, (α i + s * h i s) - ∏ i ∈ A, α i) / s) (𝓝[>] 0)
      (𝓝 ((∏ i ∈ A, α i) * ∑ i ∈ A, η i / α i)) := by
  classical
  have hs : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  induction A using Finset.induction_on with
  | empty => simp
  | insert i A hi ih =>
    have hp : Tendsto (fun s : ℝ => ∏ i ∈ A, (α i + s * h i s)) (𝓝[>] 0) (𝓝 (∏ i ∈ A, α i)) := by
      refine tendsto_finsetProd _ fun j _ => ?_
      simpa using (hs.mul (hh j)).const_add (α j)
    have h1 := (ih.const_mul (α i)).add ((hh i).mul hp)
    have e : α i * ((∏ i ∈ A, α i) * ∑ i ∈ A, η i / α i) + η i * ∏ i ∈ A, α i =
        (∏ j ∈ insert i A, α j) * ∑ j ∈ insert i A, η j / α j := by
      rw [prod_insert hi, sum_insert hi]
      have := hα i
      field_simp
      ring
    rw [e] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    rw [prod_insert hi, prod_insert hi]
    have := hs.ne'
    field_simp
    ring

private theorem prod_one_add_sub_le {ι : Type*} (S : Finset ι) {a : ι → ℝ} {A : ℝ} (hA : 1 ≤ A)
    (h0 : ∀ i, 0 ≤ a i) (h1 : ∀ i, a i ≤ A) :
    A * (∏ i ∈ S, (1 + a i) - ∏ i ∈ S, a i) ≤ (2 * A) ^ #S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [prod_insert hi, prod_insert hi, card_insert_of_notMem hi]
    have hP : ∏ j ∈ S, (1 + a j) ≤ (2 * A) ^ #S := by
      rw [← prod_const]
      exact prod_le_prod₀ (fun j _ => by linarith [h0 j]) fun j _ => by linarith [h1 j]
    have hD : 0 ≤ ∏ j ∈ S, (1 + a j) - ∏ j ∈ S, a j :=
      sub_nonneg.2 (prod_le_prod₀ (fun j _ => h0 j) fun j _ => by linarith)
    have h2 : a i * (∏ j ∈ S, (1 + a j) - ∏ j ∈ S, a j) ≤
        A * (∏ j ∈ S, (1 + a j) - ∏ j ∈ S, a j) := mul_le_mul_of_nonneg_right (h1 i) hD
    calc A * ((1 + a i) * ∏ j ∈ S, (1 + a j) - a i * ∏ j ∈ S, a j)
        = A * (∏ j ∈ S, (1 + a j) + a i * (∏ j ∈ S, (1 + a j) - ∏ j ∈ S, a j)) := by ring
      _ ≤ A * ((2 * A) ^ #S + (2 * A) ^ #S) := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          linarith
      _ = _ := by ring

variable {d : ℕ}

theorem boltz_eq_prod {x : Fin d → ℝ} (hx : ∀ i, 0 < x i) {k : ℝ} (hk : 0 < k) :
    boltz x k = ∏ i, (1 + bose (k * x i)) :=
  prod_congr rfl fun i _ => inv_one_sub_exp (mul_pos hk (hx i))

/-- One term of the series minus its leading part, with a bound that can be summed over `k`. -/
private theorem abs_boltz_sub_le (hd : 1 ≤ d) {x : Fin d → ℝ} {c k : ℝ} (hc : 0 < c)
    (hcx : ∀ i, c ≤ x i) (hk : 0 < k) :
    |boltz x k - 1 - 1 / ∏ i, (k * x i)| ≤ (2 ^ d + boundConst d + 1) / (k * c) ^ (d - 1) := by
  have hx : ∀ i, 0 < x i := fun i => hc.trans_le (hcx i)
  have hkx : ∀ i, 0 < k * x i := fun i => mul_pos hk (hx i)
  set y := k * c with hy
  have hy0 : 0 < y := mul_pos hk hc
  have hyx : ∀ i, y ≤ k * x i := fun i => mul_le_mul_of_nonneg_left (hcx i) hk.le
  have hb0 : 0 ≤ boundConst d := by unfold boundConst; positivity
  have hP : 0 < ∏ i, (k * x i) := prod_pos fun i _ => hkx i
  have hpow : y ^ d = y ^ (d - 1) * y := by rw [← pow_succ]; congr 1; omega
  have hq : 0 < y ^ (d - 1) := pow_pos hy0 _
  have hinv : 1 / ∏ i, (k * x i) = ∏ i, 1 / (k * x i) := by
    simp only [one_div, prod_inv_distrib]
  have hbig : y ^ d ≤ ∏ i, (k * x i) := by
    have := prod_le_prod₀ (s := univ) (fun (_ : Fin d) _ => hy0.le) fun i _ => hyx i
    simpa using this
  rcases le_total y 1 with h1 | h1
  · have hq1 : 1 ≤ 1 / y ^ (d - 1) := by
      rw [le_div_iff₀ hq, one_mul]; exact pow_le_one₀ hy0.le h1
    have hlow : ∏ i, 1 / (k * x i) ≤ boltz x k := by
      rw [boltz_eq_prod hx hk]
      exact prod_le_prod₀ (fun i _ => (one_div_pos.2 (hkx i)).le)
        fun i _ => by linarith [inv_sub_half_lt_bose (hkx i)]
    have hup : boltz x k - ∏ i, 1 / (k * x i) ≤ 2 ^ d / y ^ (d - 1) := by
      have h2 := prod_one_add_sub_le (univ : Finset (Fin d)) (a := fun i => 1 / (k * x i))
        (A := 1 / y) ((one_le_div hy0).2 h1) (fun i => (one_div_pos.2 (hkx i)).le)
        fun i => one_div_le_one_div_of_le hy0 (hyx i)
      have h3 : boltz x k ≤ ∏ i, (1 + 1 / (k * x i)) := by
        rw [boltz_eq_prod hx hk]
        exact prod_le_prod₀ (fun i _ => by linarith [bose_pos (hkx i)])
          fun i _ => by linarith [bose_lt_inv (hkx i)]
      have h4 : (2 * (1 / y)) ^ #(univ : Finset (Fin d)) = 2 ^ d / y ^ (d - 1) * (1 / y) := by
        rw [card_univ, Fintype.card_fin, mul_pow, div_pow, one_pow, hpow]; field_simp
      rw [h4, mul_comm (1 / y)] at h2
      have h5 := le_of_mul_le_mul_right h2 (one_div_pos.2 hy0)
      linarith
    have e : (2 ^ d + boundConst d + 1) / y ^ (d - 1) =
        2 ^ d / y ^ (d - 1) + boundConst d / y ^ (d - 1) + 1 / y ^ (d - 1) := by ring
    have h6 : 0 ≤ boundConst d / y ^ (d - 1) := by positivity
    have h7 : (0 : ℝ) ≤ 2 ^ d / y ^ (d - 1) := by positivity
    rw [hinv, e, abs_le]
    constructor <;> linarith
  · have hyd : y ^ (d - 1) ≤ y ^ d := by rw [hpow]; exact le_mul_of_one_le_right hq.le h1
    have h2 := boltz_sub_one_le hc hcx hk
    have h3 : boundConst d / (k * c) ^ d ≤ boundConst d / y ^ (d - 1) :=
      div_le_div_of_nonneg_left hb0 hq hyd
    have h4 : 1 / ∏ i, (k * x i) ≤ 1 / y ^ (d - 1) :=
      one_div_le_one_div_of_le hq (hyd.trans hbig)
    have h5 := one_le_boltz hx hk
    have h6 : 0 < 1 / ∏ i, (k * x i) := one_div_pos.2 hP
    have h7 : (0 : ℝ) ≤ 2 ^ d / y ^ (d - 1) := by positivity
    have h8 : 0 ≤ boundConst d / y ^ (d - 1) := by positivity
    have e : (2 ^ d + boundConst d + 1) / y ^ (d - 1) =
        2 ^ d / y ^ (d - 1) + boundConst d / y ^ (d - 1) + 1 / y ^ (d - 1) := by ring
    rw [e, abs_le]
    constructor <;> linarith

private theorem tendsto_boltz_second (hd : 2 ≤ d) {w : Fin d → ℝ} (hw : ∀ i, 0 < w i) {k : ℝ}
    (hk : 0 < k) :
    Tendsto (fun s : ℝ => s ^ (d - 1) *
        (boltz (fun i => s * w i) k - 1 - 1 / ∏ i, (k * (s * w i)))) (𝓝[>] 0)
      (𝓝 ((∑ i, w i) / (2 * ∏ i, w i) * (1 / k ^ (d - 1)))) := by
  have hkw : ∀ i, 0 < k * w i := fun i => mul_pos hk (hw i)
  have hh : ∀ i, Tendsto (fun s : ℝ => 1 + bose (k * (s * w i)) - 1 / (k * (s * w i))) (𝓝[>] 0)
      (𝓝 (1 / 2)) := fun i => by
    refine tendsto_bose_sub_inv.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have : ContinuousAt (fun s : ℝ => k * (s * w i)) 0 := by fun_prop
      simpa using this.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      exact mul_pos hk (mul_pos hs (hw i))
  have h1 := tendsto_prod_slope (univ : Finset (Fin d)) (α := fun i => 1 / (k * w i))
    (fun i => (one_div_pos.2 (hkw i)).ne') hh
  have h2 : Tendsto (fun s : ℝ => s ^ (d - 1)) (𝓝[>] 0) (𝓝 0) := by
    have : ContinuousAt (fun s : ℝ => s ^ (d - 1)) 0 := by fun_prop
    simpa [show d - 1 ≠ 0 by omega] using this.tendsto.mono_left nhdsWithin_le_nhds
  have h := h1.sub h2
  have hkd : k ^ d = k ^ (d - 1) * k := by rw [← pow_succ]; congr 1; omega
  have hPw : 0 < ∏ i, w i := prod_pos fun i _ => hw i
  have e : (∏ i, 1 / (k * w i)) * ∑ i, 1 / 2 / (1 / (k * w i)) - 0 =
      (∑ i, w i) / (2 * ∏ i, w i) * (1 / k ^ (d - 1)) := by
    have e1 : ∑ i, 1 / 2 / (1 / (k * w i)) = k / 2 * ∑ i, w i := by
      rw [mul_sum]; refine sum_congr rfl fun i _ => ?_
      have := (hw i).ne'
      field_simp
    have e2 : ∏ i, 1 / (k * w i) = 1 / (k ^ d * ∏ i, w i) := by
      simp [prod_mul_distrib, prod_inv_distrib]
    rw [e1, e2, hkd]
    field_simp
    ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  have hsd : s ^ d = s ^ (d - 1) * s := by rw [← pow_succ]; congr 1; omega
  have e3 : ∏ i, (1 / (k * w i) + s * (1 + bose (k * (s * w i)) - 1 / (k * (s * w i)))) =
      s ^ d * boltz (fun i => s * w i) k := by
    rw [boltz_eq_prod (fun i => mul_pos hs (hw i)) hk]
    have : s ^ d = ∏ _i : Fin d, s := by simp
    rw [this, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    have := (hw i).ne'
    field_simp
    ring
  have e4 : ∏ i, 1 / (k * w i) = s ^ d * (1 / ∏ i, (k * (s * w i))) := by
    have : ∏ i, (k * (s * w i)) = s ^ d * ∏ i, (k * w i) := by
      have h5 : s ^ d = ∏ _i : Fin d, s := by simp
      rw [h5, ← prod_mul_distrib]; exact prod_congr rfl fun i _ => by ring
    rw [this]
    have h6 : 0 < ∏ i, (k * w i) := prod_pos fun i _ => hkw i
    simp only [one_div, prod_inv_distrib]
    field_simp
  rw [e3, e4, hsd]
  field_simp
  ring

/-- The saturated number minus its leading term, as one series. -/
private theorem hasSum_excited_sub (hd : 2 ≤ d) {x : Fin d → ℝ} (hx : ∀ i, 0 < x i) :
    HasSum (fun k : ℕ => boltz x (k + 1) - 1 - 1 / ∏ i, (((k : ℝ) + 1) * x i))
      (excited x 1 - zetaSum d / ∏ i, x i) := by
  have h1 := (summable_series hd hx zero_le_one le_rfl).hasSum
  rw [← series, ← excited_eq_series hd hx zero_le_one le_rfl] at h1
  have h2 := (summable_zeta hd).hasSum.mul_right (1 / ∏ i, x i)
  rw [← zetaSum, mul_one_div] at h2
  refine hasSum_of_eq (h1.sub h2) fun k => ?_
  simp only [one_pow, one_mul, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  field_simp

/-- **Second term of the saturated number**, `d ≥ 3`: with `xᵢ = s wᵢ` and `s → 0`,
`N_sat = ζ(d)/∏ xᵢ + ζ(d-1) ∑ xᵢ / (2 ∏ xᵢ) + o(s^{1-d})`. -/
theorem tendsto_excited_second (hd : 3 ≤ d) {w : Fin d → ℝ} (hw : ∀ i, 0 < w i) :
    Tendsto (fun s : ℝ => s ^ (d - 1) *
        (excited (fun i => s * w i) 1 - zetaSum d / ∏ i, (s * w i))) (𝓝[>] 0)
      (𝓝 (zetaSum (d - 1) * (∑ i, w i) / (2 * ∏ i, w i))) := by
  obtain ⟨c, hc, hcw⟩ := exists_lower_bound hw
  have key : Tendsto (fun s : ℝ => ∑' k : ℕ, s ^ (d - 1) *
      (boltz (fun i => s * w i) (k + 1) - 1 - 1 / ∏ i, (((k : ℝ) + 1) * (s * w i)))) (𝓝[>] 0)
      (𝓝 (∑' k : ℕ, (∑ i, w i) / (2 * ∏ i, w i) * (1 / ((k : ℝ) + 1) ^ (d - 1)))) := by
    refine tendsto_tsum_of_dominated_convergence
      ((summable_zeta (d := d - 1) (by omega)).mul_left
        ((2 ^ d + boundConst d + 1) / c ^ (d - 1))) (fun k => ?_) ?_
    · exact tendsto_boltz_second (by omega) hw (by positivity)
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s) k
      have hsd : 0 < s ^ (d - 1) := pow_pos hs _
      have h := abs_boltz_sub_le (by omega) (mul_pos hs hc)
        (fun j => mul_le_mul_of_nonneg_left (hcw j) hs.le) (show (0 : ℝ) < (k : ℝ) + 1 by positivity)
      rw [norm_mul, Real.norm_of_nonneg hsd.le, Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_left h hsd.le).trans_eq ?_
      rw [mul_pow, mul_pow]
      field_simp
  rw [tsum_mul_left, ← zetaSum] at key
  have e : (∑ i, w i) / (2 * ∏ i, w i) * zetaSum (d - 1) =
      zetaSum (d - 1) * (∑ i, w i) / (2 * ∏ i, w i) := by ring
  rw [e] at key
  refine key.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  rw [tsum_mul_left, (hasSum_excited_sub (by omega) fun i => mul_pos hs (hw i)).tsum_eq]

/-! ## C. Bounds in space for one term of the series -/

/-- One term of the series in space, minus its first two parts. -/
noncomputable def remainder (a b c : ℝ) : ℝ :=
  (1 + bose a) * (1 + bose b) * (1 + bose c) - 1 - 1 / (a * b * c) - (a + b + c) / (2 * (a * b * c))

variable {a b c : ℝ}

theorem remainder_ge (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    -((1 + (a + b + c) / 2) / (a * b * c)) ≤ remainder a b c := by
  have h1 := bose_pos ha
  have h2 := bose_pos hb
  have h3 := bose_pos hc
  have h4 : 1 ≤ (1 + bose a) * (1 + bose b) * (1 + bose c) :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)) (by linarith)
  have e : (1 + (a + b + c) / 2) / (a * b * c) =
      1 / (a * b * c) + (a + b + c) / (2 * (a * b * c)) := by field_simp
  rw [remainder, e]
  linarith

theorem remainder_nonneg (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a + b + c ≤ 18 / 7) :
    0 ≤ remainder a b c := by
  have h1 := inv_sub_half_lt_bose ha
  have h2 := inv_sub_half_lt_bose hb
  have h3 := inv_sub_half_lt_bose hc
  have h4 : (1 / a + 1 / 2) * (1 / b + 1 / 2) * (1 / c + 1 / 2) ≤
      (1 + bose a) * (1 + bose b) * (1 + bose c) := by
    refine mul_le_mul (mul_le_mul (by linarith) (by linarith) (by positivity) ?_) (by linarith)
      (by positivity) (mul_nonneg ?_ ?_)
    · linarith [bose_pos ha]
    · linarith [bose_pos ha]
    · linarith [bose_pos hb]
  have hp : 0 < a * b * c := by positivity
  have h5 : 7 * (a * b * c) ≤ 2 * (a * b + b * c + c * a) := by
    have h6 : 9 * (a * b * c) ≤ (a + b + c) * (a * b + b * c + c * a) := by
      nlinarith [mul_nonneg ha.le (sq_nonneg (b - c)), mul_nonneg hb.le (sq_nonneg (c - a)),
        mul_nonneg hc.le (sq_nonneg (a - b))]
    have h7 : (a + b + c) * (a * b + b * c + c * a) ≤ 18 / 7 * (a * b + b * c + c * a) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    linarith
  have e : (1 / a + 1 / 2) * (1 / b + 1 / 2) * (1 / c + 1 / 2) - 1 - 1 / (a * b * c) -
      (a + b + c) / (2 * (a * b * c)) =
      (2 * (a * b + b * c + c * a) - 7 * (a * b * c)) / (8 * (a * b * c)) := by
    field_simp; ring
  have h8 : 0 ≤ (2 * (a * b + b * c + c * a) - 7 * (a * b * c)) / (8 * (a * b * c)) :=
    div_nonneg (by linarith) (by positivity)
  rw [remainder]
  linarith

theorem remainder_le (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    remainder a b c ≤ (a + b + c) ^ 2 / (4 * (a * b * c)) := by
  have f : ∀ {y : ℝ}, 0 < y → 1 + bose y ≤ (y ^ 2 + 2 * y + 2) / (y * (y + 2)) := fun {y} hy => by
    have h := bose_le_quadratic hy
    have e : 1 + 1 / (y + y ^ 2 / 2) = (y ^ 2 + 2 * y + 2) / (y * (y + 2)) := by
      field_simp; ring
    linarith
  have h4 : (1 + bose a) * (1 + bose b) * (1 + bose c) ≤
      (a ^ 2 + 2 * a + 2) / (a * (a + 2)) * ((b ^ 2 + 2 * b + 2) / (b * (b + 2))) *
        ((c ^ 2 + 2 * c + 2) / (c * (c + 2))) := by
    have h1 := bose_pos ha
    have h2 := bose_pos hb
    have h3 := bose_pos hc
    exact mul_le_mul (mul_le_mul (f ha) (f hb) (by positivity) (by positivity)) (f hc)
      (by positivity) (by positivity)
  have key : (a ^ 2 + 2 * a + 2) * (b ^ 2 + 2 * b + 2) * (c ^ 2 + 2 * c + 2) ≤
      ((a + b + c) ^ 2 / 4 + (a + b + c) / 2 + 1 + a * b * c) *
        ((a + 2) * (b + 2) * (c + 2)) := by
    have e : ((a + b + c) ^ 2 / 4 + (a + b + c) / 2 + 1 + a * b * c) *
        ((a + 2) * (b + 2) * (c + 2)) -
        (a ^ 2 + 2 * a + 2) * (b ^ 2 + 2 * b + 2) * (c ^ 2 + 2 * c + 2) =
        a * b * (a - b) ^ 2 / 2 + b * c * (b - c) ^ 2 / 2 + a * c * (a - c) ^ 2 / 2 +
        (a ^ 3 + b ^ 3 + c ^ 3) + 2 * (a * b + b * c + a * c) +
        a * b * c * ((a ^ 2 + b ^ 2 + c ^ 2) / 4 + (a * b + b * c + a * c) / 2 +
          3 * (a + b + c) + 10) := by ring
    have h5 : 0 ≤ a * b * (a - b) ^ 2 / 2 + b * c * (b - c) ^ 2 / 2 + a * c * (a - c) ^ 2 / 2 +
        (a ^ 3 + b ^ 3 + c ^ 3) + 2 * (a * b + b * c + a * c) +
        a * b * c * ((a ^ 2 + b ^ 2 + c ^ 2) / 4 + (a * b + b * c + a * c) / 2 +
          3 * (a + b + c) + 10) := by positivity
    linarith
  have h6 : (a ^ 2 + 2 * a + 2) / (a * (a + 2)) * ((b ^ 2 + 2 * b + 2) / (b * (b + 2))) *
        ((c ^ 2 + 2 * c + 2) / (c * (c + 2))) ≤
      ((a + b + c) ^ 2 / 4 + (a + b + c) / 2 + 1 + a * b * c) / (a * b * c) := by
    rw [div_mul_div_comm, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    calc _ ≤ ((a + b + c) ^ 2 / 4 + (a + b + c) / 2 + 1 + a * b * c) *
        ((a + 2) * (b + 2) * (c + 2)) * (a * b * c) :=
          mul_le_mul_of_nonneg_right key (by positivity)
      _ = _ := by ring
  have e2 : ((a + b + c) ^ 2 / 4 + (a + b + c) / 2 + 1 + a * b * c) / (a * b * c) =
      (a + b + c) ^ 2 / (4 * (a * b * c)) + (a + b + c) / (2 * (a * b * c)) + 1 / (a * b * c) + 1 := by
    field_simp
  rw [remainder]
  linarith

theorem remainder_le_inv_sq (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    remainder a b c ≤ 1 / a ^ 2 + 1 / b ^ 2 + 1 / c ^ 2 + (a + b + c) / (2 * (a * b * c)) := by
  have p1 := bose_pos ha
  have p2 := bose_pos hb
  have p3 := bose_pos hc
  have l1 := (bose_lt_inv ha).le
  have l2 := (bose_lt_inv hb).le
  have l3 := (bose_lt_inv hc).le
  have q1 := bose_le_inv_sq ha
  have q2 := bose_le_inv_sq hb
  have q3 := bose_le_inv_sq hc
  have h12 : bose a * bose b ≤ 1 / a * (1 / b) := mul_le_mul l1 l2 p2.le (by positivity)
  have h13 : bose a * bose c ≤ 1 / a * (1 / c) := mul_le_mul l1 l3 p3.le (by positivity)
  have h23 : bose b * bose c ≤ 1 / b * (1 / c) := mul_le_mul l2 l3 p3.le (by positivity)
  have h123 : bose a * bose b * bose c ≤ 1 / a * (1 / b) * (1 / c) :=
    mul_le_mul h12 l3 p3.le (by positivity)
  have e : (a + b + c) / (2 * (a * b * c)) =
      (1 / a * (1 / b) + 1 / a * (1 / c) + 1 / b * (1 / c)) / 2 := by field_simp; ring
  have e2 : 1 / (a * b * c) = 1 / a * (1 / b) * (1 / c) := by field_simp
  have e3 : (1 + bose a) * (1 + bose b) * (1 + bose c) = 1 + bose a + bose b + bose c +
      bose a * bose b + bose a * bose c + bose b * bose c + bose a * bose b * bose c := by ring
  rw [remainder, e, e2, e3]
  linarith

/-! ## D. Tails of the sums over `k` -/

private theorem tsum_tail_le {f g : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n)
    (h : ∀ n, f n ≤ g n - g (n + 1)) : ∑' n, f n ≤ g 0 := by
  refine Real.tsum_le_of_sum_range_le hf fun n => ?_
  have h1 : ∑ i ∈ range n, f i ≤ ∑ i ∈ range n, (g i - g (i + 1)) := sum_le_sum fun i _ => h i
  rw [sum_range_sub'] at h1
  linarith [hg n]

private theorem tail_two {K : ℕ} (hK : 1 ≤ K) :
    ∑' k : ℕ, 1 / (((k + K : ℕ) : ℝ) + 1) ^ 2 ≤ 1 / (K : ℝ) := by
  have hK' : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have h := tsum_tail_le (f := fun k : ℕ => 1 / (((k + K : ℕ) : ℝ) + 1) ^ 2)
    (g := fun k : ℕ => 1 / ((k : ℝ) + K)) (fun n => by positivity) (fun n => by positivity)
    fun n => by
      push_cast
      have hy : (0 : ℝ) < n + K := by positivity
      have e : (n : ℝ) + 1 + K = n + K + 1 := by ring
      rw [e]
      generalize (n : ℝ) + K = y at hy
      rw [div_sub_div _ _ hy.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
  simp only [Nat.cast_zero, zero_add] at h
  exact h

private theorem tail_three {K : ℕ} (hK : 1 ≤ K) :
    ∑' k : ℕ, 1 / (((k + K : ℕ) : ℝ) + 1) ^ 3 ≤ 1 / (2 * (K : ℝ) ^ 2) := by
  have hK' : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have h := tsum_tail_le (f := fun k : ℕ => 1 / (((k + K : ℕ) : ℝ) + 1) ^ 3)
    (g := fun k : ℕ => 1 / (2 * ((k : ℝ) + K) ^ 2)) (fun n => by positivity)
    (fun n => by positivity) fun n => by
      push_cast
      have hy : (0 : ℝ) < n + K := by positivity
      have e : (n : ℝ) + 1 + K = n + K + 1 := by ring
      rw [e]
      generalize (n : ℝ) + K = y at hy
      have e2 : 1 / (2 * y ^ 2) - 1 / (2 * (y + 1) ^ 2) - 1 / (y + 1) ^ 3 =
          (3 * y + 1) / (2 * y ^ 2 * (y + 1) ^ 3) := by field_simp; ring
      have : 0 ≤ (3 * y + 1) / (2 * y ^ 2 * (y + 1) ^ 3) := by positivity
      linarith
  simp only [Nat.cast_zero, zero_add] at h
  exact h

private theorem sum_inv_le_log (K : ℕ) :
    ∑ k ∈ range K, 1 / ((k : ℝ) + 1) ≤ 1 + Real.log K := by
  have h := harmonic_le_one_add_log K
  simpa [harmonic] using h

/-! ## E. The saturated number in space, with error bounds -/

/-- The `k`-th term of the series minus its first two parts. -/
private noncomputable def rest (x : Fin 3 → ℝ) (k : ℕ) : ℝ :=
  remainder (((k : ℝ) + 1) * x 0) ((k + 1) * x 1) ((k + 1) * x 2)

/-- In space: the saturated number minus its first two terms, as one series. -/
private theorem hasSum_remainder {x : Fin 3 → ℝ} (hx : ∀ i, 0 < x i) :
    HasSum (rest x)
      (excited x 1 - zetaSum 3 / ∏ i, x i - zetaSum 2 * (∑ i, x i) / (2 * ∏ i, x i)) := by
  have h1 := hasSum_excited_sub (by norm_num) hx
  have h2 := (summable_zeta (d := 2) le_rfl).hasSum.mul_right ((∑ i, x i) / (2 * ∏ i, x i))
  rw [← zetaSum, ← mul_div_assoc] at h2
  refine hasSum_of_eq (h1.sub h2) fun k => ?_
  have hk : (0 : ℝ) < k + 1 := by positivity
  have p0 := hx 0
  have p1 := hx 1
  have p2 := hx 2
  rw [boltz_eq_prod hx hk]
  simp only [Fin.prod_univ_three, Fin.sum_univ_three, rest, remainder]
  field_simp

/-- **Lower bound**, for every trap and temperature: the excited levels can hold at least
`ζ(3)/∏ xᵢ + ζ(2) ∑ xᵢ / (2 ∏ xᵢ) - (∑ xᵢ)²/∏ xᵢ` atoms. -/
theorem excited_three_ge {x : Fin 3 → ℝ} (hx : ∀ i, 0 < x i) :
    zetaSum 3 / ∏ i, x i + zetaSum 2 * (∑ i, x i) / (2 * ∏ i, x i) - (∑ i, x i) ^ 2 / ∏ i, x i ≤
      excited x 1 := by
  have p0 := hx 0
  have p1 := hx 1
  have p2 := hx 2
  have hR := hasSum_remainder hx
  set σ := ∑ i, x i with hσ
  set P := ∏ i, x i with hP
  have eσ : σ = x 0 + x 1 + x 2 := by rw [hσ, Fin.sum_univ_three]
  have eP : P = x 0 * x 1 * x 2 := by rw [hP, Fin.prod_univ_three]
  have hσ0 : 0 < σ := by rw [eσ]; positivity
  have hP0 : 0 < P := by rw [eP]; positivity
  rcases le_or_gt σ (18 / 7) with hs | hs
  · set K := ⌈1 / σ⌉₊ with hK
    have hK1 : 1 ≤ K := Nat.one_le_ceil_iff.2 (by positivity)
    have hK0 : (0 : ℝ) < K := Nat.cast_pos.2 hK1
    have hKσ : 1 / (K : ℝ) ≤ σ := by
      rw [div_le_iff₀ hK0]
      have := (div_le_iff₀ hσ0).1 (Nat.le_ceil (1 / σ))
      linarith
    have hsplit := hR.summable.sum_add_tsum_nat_add K
    rw [hR.tsum_eq] at hsplit
    have hhead : 0 ≤ ∑ k ∈ range K, rest x k := by
      refine sum_nonneg fun k hk => remainder_nonneg (by positivity) (by positivity)
        (by positivity) ?_
      have hk1 : (k : ℝ) * σ < 1 := by
        have := Nat.lt_ceil.1 (mem_range.1 hk)
        rwa [lt_div_iff₀ hσ0] at this
      have e : ((k : ℝ) + 1) * x 0 + (k + 1) * x 1 + (k + 1) * x 2 = k * σ + σ := by
        rw [eσ]; ring
      rw [e]
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · simp [h0, hs]
      · have h1 : (1 : ℝ) ≤ k := by exact_mod_cast h0
        nlinarith
    have hs3 : Summable fun k : ℕ => 1 / (((k + K : ℕ) : ℝ) + 1) ^ 3 :=
      (summable_nat_add_iff (f := fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 3) K).2
        (summable_zeta (by norm_num))
    have hs2 : Summable fun k : ℕ => 1 / (((k + K : ℕ) : ℝ) + 1) ^ 2 :=
      (summable_nat_add_iff (f := fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) K).2
        (summable_zeta le_rfl)
    have hrs : Summable fun k : ℕ => rest x (k + K) := (summable_nat_add_iff K).2 hR.summable
    have htail : -(1 / P * (1 / (2 * (K : ℝ) ^ 2)) + σ / (2 * P) * (1 / K)) ≤
        ∑' k : ℕ, rest x (k + K) := by
      have hsum := (hs3.mul_left (1 / P)).add (hs2.mul_left (σ / (2 * P)))
      have h1 : -(∑' k : ℕ, (1 / P * (1 / (((k + K : ℕ) : ℝ) + 1) ^ 3) +
          σ / (2 * P) * (1 / (((k + K : ℕ) : ℝ) + 1) ^ 2))) ≤
          ∑' k : ℕ, rest x (k + K) := by
        rw [← tsum_neg]
        refine hsum.neg.tsum_le_tsum (fun k => ?_) hrs
        have hk : (0 : ℝ) < ((k + K : ℕ) : ℝ) + 1 := by positivity
        refine le_trans (le_of_eq ?_) (remainder_ge (mul_pos hk p0) (mul_pos hk p1) (mul_pos hk p2))
        rw [eσ, eP]
        field_simp
      rw [(hs3.mul_left (1 / P)).tsum_add (hs2.mul_left (σ / (2 * P))), tsum_mul_left,
        tsum_mul_left] at h1
      have h2 := mul_le_mul_of_nonneg_left (tail_three hK1) (show 0 ≤ 1 / P by positivity)
      have h3 := mul_le_mul_of_nonneg_left (tail_two hK1) (show 0 ≤ σ / (2 * P) by positivity)
      linarith
    have h4 : 1 / P * (1 / (2 * (K : ℝ) ^ 2)) + σ / (2 * P) * (1 / K) ≤ σ ^ 2 / P := by
      have h5 : (1 / (K : ℝ)) ^ 2 ≤ σ ^ 2 := pow_le_pow_left₀ (by positivity) hKσ 2
      have e : 1 / P * (1 / (2 * (K : ℝ) ^ 2)) + σ / (2 * P) * (1 / K) =
          ((1 / (K : ℝ)) ^ 2 / 2 + σ * (1 / K) / 2) / P := by field_simp
      rw [e]
      refine div_le_div_of_nonneg_right ?_ hP0.le
      nlinarith
    linarith
  · have h0 := excited_nonneg (by norm_num) hx zero_le_one le_rfl
    have hz3 := zetaSum_three_bounds.2
    have hz2 : zetaSum 2 < 1.66 := by
      rw [zetaSum_two]
      have h1 := Real.pi_lt_d2
      have h2 := Real.pi_pos
      nlinarith
    have e : zetaSum 3 / P + zetaSum 2 * σ / (2 * P) - σ ^ 2 / P =
        (zetaSum 3 + zetaSum 2 * σ / 2 - σ ^ 2) / P := by field_simp
    rw [e]
    refine (div_nonpos_of_nonpos_of_nonneg ?_ hP0.le).trans h0
    nlinarith

/-- **Upper bound**, for every trap and temperature: the excited levels can hold at most
`ζ(3)/∏ xᵢ + ζ(2) ∑ xᵢ / (2 ∏ xᵢ) + (∑ xᵢ)²/∏ xᵢ · (3/4 + log(1 + 1/m)/4)` atoms, where `m` is the
smallest `xᵢ` or anything below it. -/
theorem excited_three_le {x : Fin 3 → ℝ} {m : ℝ} (hm : 0 < m) (hmx : ∀ i, m ≤ x i) :
    excited x 1 ≤ zetaSum 3 / ∏ i, x i + zetaSum 2 * (∑ i, x i) / (2 * ∏ i, x i) +
      (∑ i, x i) ^ 2 / (∏ i, x i) * (3 / 4 + Real.log (1 + 1 / m) / 4) := by
  have hx : ∀ i, 0 < x i := fun i => hm.trans_le (hmx i)
  have p0 := hx 0
  have p1 := hx 1
  have p2 := hx 2
  have m0 := hmx 0
  have m1 := hmx 1
  have m2 := hmx 2
  have hR := hasSum_remainder hx
  set σ := ∑ i, x i with hσ
  set P := ∏ i, x i with hP
  have eσ : σ = x 0 + x 1 + x 2 := by rw [hσ, Fin.sum_univ_three]
  have eP : P = x 0 * x 1 * x 2 := by rw [hP, Fin.prod_univ_three]
  have hσ0 : 0 < σ := by rw [eσ]; positivity
  have hP0 : 0 < P := by rw [eP]; positivity
  set K := ⌈1 / m⌉₊ with hK
  have hK1 : 1 ≤ K := Nat.one_le_ceil_iff.2 (by positivity)
  have hK0 : (0 : ℝ) < K := Nat.cast_pos.2 hK1
  have hKm : 1 / (K : ℝ) ≤ m := by
    rw [div_le_iff₀ hK0]
    have := (div_le_iff₀ hm).1 (Nat.le_ceil (1 / m))
    linarith
  have hsplit := hR.summable.sum_add_tsum_nat_add K
  rw [hR.tsum_eq] at hsplit
  have hhead : ∑ k ∈ range K, rest x k ≤
      σ ^ 2 / P * (1 / 4 + Real.log (1 + 1 / m) / 4) := by
    have h1 : ∑ k ∈ range K, rest x k ≤
        ∑ k ∈ range K, σ ^ 2 / (4 * P) * (1 / ((k : ℝ) + 1)) := by
      refine sum_le_sum fun k _ => ?_
      have hk : (0 : ℝ) < k + 1 := by positivity
      refine (remainder_le (mul_pos hk p0) (mul_pos hk p1) (mul_pos hk p2)).trans_eq ?_
      rw [eσ, eP]
      field_simp
    have h2 : Real.log K ≤ Real.log (1 + 1 / m) := by
      refine Real.log_le_log hK0 ?_
      have := (Nat.ceil_lt_add_one (show 0 ≤ 1 / m by positivity)).le
      linarith
    rw [← mul_sum] at h1
    have h3 : ∑ k ∈ range K, 1 / ((k : ℝ) + 1) ≤ 1 + Real.log (1 + 1 / m) :=
      (sum_inv_le_log K).trans (by linarith)
    refine h1.trans ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_)
    field_simp
  have hs2 : Summable fun k : ℕ => 1 / (((k + K : ℕ) : ℝ) + 1) ^ 2 :=
    (summable_nat_add_iff (f := fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) K).2 (summable_zeta le_rfl)
  set C := 1 / x 0 ^ 2 + 1 / x 1 ^ 2 + 1 / x 2 ^ 2 + σ / (2 * P) with hC
  have hC0 : 0 ≤ C := by positivity
  have hrs : Summable fun k : ℕ => rest x (k + K) := (summable_nat_add_iff K).2 hR.summable
  have htail : ∑' k : ℕ, rest x (k + K) ≤ C * m := by
    have h1 : ∑' k : ℕ, rest x (k + K) ≤ ∑' k : ℕ, C * (1 / (((k + K : ℕ) : ℝ) + 1) ^ 2) := by
      refine hrs.tsum_le_tsum (fun k => ?_) (hs2.mul_left C)
      have hk : (0 : ℝ) < ((k + K : ℕ) : ℝ) + 1 := by positivity
      refine (remainder_le_inv_sq (mul_pos hk p0) (mul_pos hk p1) (mul_pos hk p2)).trans_eq ?_
      rw [hC, eσ, eP]
      field_simp
    rw [tsum_mul_left] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left ((tail_two hK1).trans hKm) hC0)
  have hCm : C * m ≤ σ ^ 2 / P * (1 / 2) := by
    have i : ∀ {y : ℝ}, 0 < y → m ≤ y → 1 / y ^ 2 * m ≤ 1 / y := fun {y} hy h => by
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) hy]; nlinarith
    have h1 := i p0 m0
    have h2 := i p1 m1
    have h3 := i p2 m2
    have h4 : 3 * m ≤ σ := by rw [eσ]; linarith
    have h5 : σ / (2 * P) * m ≤ σ ^ 2 / P * (1 / 6) := by
      have e : σ ^ 2 / P * (1 / 6) = σ / (2 * P) * (σ / 3) := by field_simp; norm_num
      rw [e]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h6 : 1 / x 0 + 1 / x 1 + 1 / x 2 ≤ σ ^ 2 / P * (1 / 3) := by
      have e : 1 / x 0 + 1 / x 1 + 1 / x 2 = (x 0 * x 1 + x 1 * x 2 + x 0 * x 2) / P := by
        rw [eP]; field_simp; ring
      rw [e, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hP0.le
      rw [eσ]
      nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 1 - x 2), sq_nonneg (x 0 - x 2)]
    have e : C * m = 1 / x 0 ^ 2 * m + 1 / x 1 ^ 2 * m + 1 / x 2 ^ 2 * m + σ / (2 * P) * m := by
      rw [hC]; ring
    rw [e]
    linarith
  have e : σ ^ 2 / P * (3 / 4 + Real.log (1 + 1 / m) / 4) =
      σ ^ 2 / P * (1 / 4 + Real.log (1 + 1 / m) / 4) + σ ^ 2 / P * (1 / 2) := by ring
  rw [e]
  linarith

end PhyslibColdAtoms
