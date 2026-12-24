/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Set.Card
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Counting points under a sloping plane

## Overview

The levels of a harmonic trap in `d` dimensions are labelled by `n : Fin d → ℕ`, and lie
`∑ εᵢ nᵢ` above the lowest one. This file counts the labels with `∑ εᵢ nᵢ ≤ E`. It is plain
arithmetic: no volumes and no integrals are used.

## Key results

* `sum_pow_ge`, `sum_pow_le` : a sum of powers against the matching integral.
* `count_ge`, `count_le` : `Eᵈ / (d! ∏ εᵢ) ≤ count ≤ (E + ∑ εᵢ)ᵈ / (d! ∏ εᵢ)` for every `E ≥ 0`.
* `tendsto_count` : `count / Eᵈ → 1 / (d! ∏ εᵢ)` as `E → ∞`.
-/

namespace PhyslibColdAtoms

open Filter Topology Finset
open scoped Nat

variable {d : ℕ}

/-! ## A. Sums of powers -/

/-- `a^(p+1) - b^(p+1) ≤ (p+1)(a-b) a^p` for `0 ≤ b ≤ a`. -/
theorem pow_succ_sub_le (p : ℕ) {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) :
    a ^ (p + 1) - b ^ (p + 1) ≤ (p + 1) * (a - b) * a ^ p := by
  induction p with
  | zero => simp
  | succ p ih =>
    have ha : 0 ≤ a := hb.trans hab
    have h1 := mul_le_mul_of_nonneg_left ih ha
    have h2 : b ^ (p + 1) * (a - b) ≤ a ^ (p + 1) * (a - b) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb hab _) (sub_nonneg.2 hab)
    push_cast
    calc a ^ (p + 1 + 1) - b ^ (p + 1 + 1)
        = a * (a ^ (p + 1) - b ^ (p + 1)) + b ^ (p + 1) * (a - b) := by ring
      _ ≤ a * ((p + 1) * (a - b) * a ^ p) + a ^ (p + 1) * (a - b) := add_le_add h1 h2
      _ = _ := by ring

/-- `(p+1)(a-b) b^p ≤ a^(p+1) - b^(p+1)` for `0 ≤ b ≤ a`. -/
theorem le_pow_succ_sub (p : ℕ) {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) :
    (p + 1) * (a - b) * b ^ p ≤ a ^ (p + 1) - b ^ (p + 1) := by
  induction p with
  | zero => simp
  | succ p ih =>
    have h1 := mul_le_mul_of_nonneg_left ih hb
    have h2 : b ^ (p + 1) * (a - b) ≤ a ^ (p + 1) * (a - b) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb hab _) (sub_nonneg.2 hab)
    push_cast
    calc ((p : ℝ) + 1 + 1) * (a - b) * b ^ (p + 1)
        = b * ((p + 1) * (a - b) * b ^ p) + b ^ (p + 1) * (a - b) := by ring
      _ ≤ b * (a ^ (p + 1) - b ^ (p + 1)) + a ^ (p + 1) * (a - b) := add_le_add h1 h2
      _ = _ := by ring

private theorem sum_pow_ge_aux (p m : ℕ) : ∀ t : ℝ, m ≤ t → t < m + 1 →
    t ^ (p + 1) / (p + 1) ≤ ∑ a ∈ range (m + 1), (t - a) ^ p := by
  have hp : (0 : ℝ) < p + 1 := by positivity
  induction m with
  | zero =>
    intro t h0 h1
    simp only [Nat.cast_zero, zero_add] at h0 h1
    have h := pow_succ_sub_le p le_rfl h0
    have h2 : (0 : ℝ) ≤ t ^ p := pow_nonneg h0 p
    simp only [zero_add, range_one, sum_singleton, Nat.cast_zero, sub_zero]
    rw [div_le_iff₀ hp]
    simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow,
      sub_zero] at h
    nlinarith [mul_nonneg hp.le h2]
  | succ m ih =>
    intro t h0 h1
    push_cast at h0 h1
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h := ih (t - 1) (by linarith) (by linarith)
    have h2 := pow_succ_sub_le p (show (0 : ℝ) ≤ t - 1 by linarith) (show t - 1 ≤ t by linarith)
    rw [sum_range_succ']
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, sub_zero]
    have h3 : ∑ k ∈ range (m + 1), (t - (k + 1)) ^ p = ∑ k ∈ range (m + 1), (t - 1 - k) ^ p :=
      sum_congr rfl fun k _ => by ring_nf
    rw [h3]
    have h4 : t ^ (p + 1) / (p + 1) ≤ (t - 1) ^ (p + 1) / (p + 1) + t ^ p := by
      rw [div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
      linarith [show ((p : ℝ) + 1) * (t - (t - 1)) * t ^ p = t ^ p * (p + 1) by ring]
    linarith

private theorem sum_pow_le_aux (p m : ℕ) : ∀ t c : ℝ, m ≤ t → 0 ≤ c →
    ∑ a ∈ range (m + 1), (t - a + c) ^ p ≤ (t + c + 1) ^ (p + 1) / (p + 1) := by
  have hp : (0 : ℝ) < p + 1 := by positivity
  have key : ∀ y : ℝ, 0 ≤ y → y ^ (p + 1) / (p + 1) + y ^ p ≤ (y + 1) ^ (p + 1) / (p + 1) := by
    intro y hy
    have h := le_pow_succ_sub p hy (show y ≤ y + 1 by linarith)
    rw [le_div_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
    linarith [show ((p : ℝ) + 1) * (y + 1 - y) * y ^ p = y ^ p * (p + 1) by ring]
  induction m with
  | zero =>
    intro t c h0 hc
    simp only [Nat.cast_zero] at h0
    have h := key (t + c) (by linarith)
    have h2 : 0 ≤ (t + c) ^ (p + 1) / ((p : ℝ) + 1) := by positivity
    simp only [zero_add, range_one, sum_singleton, Nat.cast_zero, sub_zero]
    linarith
  | succ m ih =>
    intro t c h0 hc
    push_cast at h0
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h := ih (t - 1) c (by linarith) hc
    rw [sum_range_succ']
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, sub_zero]
    have h3 : ∑ k ∈ range (m + 1), (t - (k + 1) + c) ^ p =
        ∑ k ∈ range (m + 1), (t - 1 - k + c) ^ p := sum_congr rfl fun k _ => by ring_nf
    rw [h3]
    have h4 := key (t + c) (by linarith)
    rw [show t - 1 + c + 1 = t + c by ring] at h
    linarith

/-- The sum of `(t - a)ᵖ` over whole `a ≤ t` is at least `∫₀ᵗ xᵖ dx`. -/
theorem sum_pow_ge (p : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    t ^ (p + 1) / (p + 1) ≤ ∑ a ∈ range (⌊t⌋₊ + 1), (t - a) ^ p :=
  sum_pow_ge_aux p _ t (Nat.floor_le ht) (Nat.lt_floor_add_one t)

/-- The sum of `(t - a + c)ᵖ` over whole `a ≤ t` is at most `(t + c + 1)ᵖ⁺¹ / (p+1)`. -/
theorem sum_pow_le (p : ℕ) {t c : ℝ} (ht : 0 ≤ t) (hc : 0 ≤ c) :
    ∑ a ∈ range (⌊t⌋₊ + 1), (t - a + c) ^ p ≤ (t + c + 1) ^ (p + 1) / (p + 1) :=
  sum_pow_le_aux p _ t c (Nat.floor_le ht) hc

/-! ## B. The count -/

/-- Energy of the label `n` above the lowest level, for quanta `εᵢ`. -/
def excitation (ε : Fin d → ℝ) (n : Fin d → ℕ) : ℝ := ∑ i, ε i * n i

@[simp] theorem excitation_zero (ε : Fin d → ℝ) : excitation ε 0 = 0 := by simp [excitation]

theorem excitation_nonneg {ε : Fin d → ℝ} (hε : ∀ i, 0 < ε i) (n : Fin d → ℕ) :
    0 ≤ excitation ε n :=
  sum_nonneg fun i _ => mul_nonneg (hε i).le (Nat.cast_nonneg _)

theorem single_le_excitation {ε : Fin d → ℝ} (hε : ∀ i, 0 < ε i) (n : Fin d → ℕ) (i : Fin d) :
    ε i * n i ≤ excitation ε n :=
  single_le_sum (f := fun i => ε i * (n i : ℝ))
    (fun i _ => mul_nonneg (hε i).le (Nat.cast_nonneg _)) (mem_univ i)

/-- Only the label `0` has no excitation energy. -/
theorem excitation_pos {ε : Fin d → ℝ} (hε : ∀ i, 0 < ε i) {n : Fin d → ℕ} (hn : n ≠ 0) :
    0 < excitation ε n := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hn
  have h1 : (0 : ℝ) < n i := Nat.cast_pos.2 (Nat.pos_of_ne_zero hi)
  exact (mul_pos (hε i) h1).trans_le (single_le_excitation hε n i)

theorem excitation_cons (ε : Fin (d + 1) → ℝ) (n : Fin (d + 1) → ℕ) :
    excitation ε n = ε 0 * n 0 + excitation (Fin.tail ε) (Fin.tail n) := by
  simp [excitation, Fin.sum_univ_succ, Fin.tail]

theorem finite_excitation_le {ε : Fin d → ℝ} (hε : ∀ i, 0 < ε i) (E : ℝ) :
    {n | excitation ε n ≤ E}.Finite := by
  refine (Set.Finite.pi' fun i => Set.finite_Iic ⌊E / ε i⌋₊).subset fun n hn i => ?_
  have h := (single_le_excitation hε n i).trans hn
  exact Nat.le_floor ((le_div_iff₀' (hε i)).2 h)

/-- Number of labels with excitation energy at most `E`. -/
noncomputable def count (ε : Fin d → ℝ) (E : ℝ) : ℕ := {n | excitation ε n ≤ E}.ncard

theorem count_dim_zero (ε : Fin 0 → ℝ) {E : ℝ} (hE : 0 ≤ E) : count ε E = 1 := by
  have h : {n : Fin 0 → ℕ | excitation ε n ≤ E} = {0} := by
    ext n
    simp [excitation, hE, Subsingleton.elim n 0]
  rw [count, h, Set.ncard_singleton]

/-- Slicing by the first label. -/
theorem count_succ {ε : Fin (d + 1) → ℝ} (hε : ∀ i, 0 < ε i) {E : ℝ} :
    count ε E = ∑ a ∈ range (⌊E / ε 0⌋₊ + 1), count (Fin.tail ε) (E - ε 0 * a) := by
  have hf := finite_excitation_le hε E
  have ht : ∀ i, 0 < Fin.tail ε i := fun i => hε _
  rw [count, Set.ncard_eq_toFinset_card _ hf,
    card_eq_sum_card_fiberwise (f := fun n => n 0) (t := range (⌊E / ε 0⌋₊ + 1))]
  · refine sum_congr rfl fun a _ => ?_
    have hg := finite_excitation_le ht (E - ε 0 * a)
    rw [count, Set.ncard_eq_toFinset_card _ hg]
    refine card_nbij' Fin.tail (fun n => (Fin.cons a n : Fin (d + 1) → ℕ)) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hn
      obtain ⟨h1, h2⟩ := hn
      rw [excitation_cons, h2] at h1
      simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
      linarith
    · intro n hn
      simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq] at hn
      simp only [coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Fin.cons_zero, and_true]
      rw [excitation_cons, Fin.cons_zero, Fin.tail_cons]
      linarith
    · intro n hn
      simp only [coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hn
      rw [← hn.2]; exact Fin.cons_self_tail n
    · intro n _
      exact Fin.tail_cons _ _
  · intro n hn
    simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq] at hn
    have h := (single_le_excitation hε n 0).trans hn
    simp only [coe_range, Set.mem_Iio]
    exact Nat.lt_succ_of_le (Nat.le_floor ((le_div_iff₀' (hε 0)).2 h))

private theorem slice_nonneg {e E : ℝ} (he : 0 < e) (hE : 0 ≤ E) {a : ℕ}
    (ha : a ∈ range (⌊E / e⌋₊ + 1)) : 0 ≤ E - e * a := by
  have h1 : a ≤ ⌊E / e⌋₊ := Nat.lt_succ_iff.1 (mem_range.1 ha)
  have h2 : (a : ℝ) ≤ E / e := (Nat.cast_le.2 h1).trans (Nat.floor_le (by positivity))
  have h3 := (le_div_iff₀' he).1 h2
  linarith

/-- **Lower bound on the count**: at least the volume of the simplex under the plane. -/
theorem count_ge {ε : Fin d → ℝ} (hε : ∀ i, 0 < ε i) {E : ℝ} (hE : 0 ≤ E) :
    E ^ d / (d ! * ∏ i, ε i) ≤ count ε E := by
  induction d generalizing E with
  | zero => simp [count_dim_zero ε hE]
  | succ d ih =>
    have ht : ∀ i, 0 < Fin.tail ε i := fun i => hε _
    have h0 := hε 0
    have hP : 0 < ∏ i, Fin.tail ε i := prod_pos fun i _ => ht i
    have hd : (0 : ℝ) < d ! := Nat.cast_pos.2 d.factorial_pos
    rw [count_succ hε, Nat.cast_sum]
    calc E ^ (d + 1) / ((d + 1)! * ∏ i, ε i)
        = ε 0 ^ d / (d ! * ∏ i, Fin.tail ε i) * ((E / ε 0) ^ (d + 1) / (d + 1)) := by
          rw [Fin.prod_univ_succ, Nat.factorial_succ]
          change _ / (_ * (ε 0 * ∏ i, Fin.tail ε i)) = _
          push_cast
          rw [div_pow, pow_succ (ε 0)]
          field_simp
      _ ≤ ε 0 ^ d / (d ! * ∏ i, Fin.tail ε i) *
            ∑ a ∈ range (⌊E / ε 0⌋₊ + 1), (E / ε 0 - a) ^ d :=
          mul_le_mul_of_nonneg_left (sum_pow_ge d (by positivity)) (by positivity)
      _ = ∑ a ∈ range (⌊E / ε 0⌋₊ + 1), (E - ε 0 * a) ^ d / (d ! * ∏ i, Fin.tail ε i) := by
          rw [mul_sum]
          refine sum_congr rfl fun a _ => ?_
          rw [show E - ε 0 * a = ε 0 * (E / ε 0 - a) by field_simp, mul_pow]
          ring
      _ ≤ _ := sum_le_sum fun a ha => ih ht (slice_nonneg h0 hE ha)

/-- **Upper bound on the count**: at most the simplex pushed out by one quantum along each axis. -/
theorem count_le {ε : Fin d → ℝ} (hε : ∀ i, 0 < ε i) {E : ℝ} (hE : 0 ≤ E) :
    count ε E ≤ (E + ∑ i, ε i) ^ d / (d ! * ∏ i, ε i) := by
  induction d generalizing E with
  | zero => simp [count_dim_zero ε hE]
  | succ d ih =>
    have ht : ∀ i, 0 < Fin.tail ε i := fun i => hε _
    have h0 := hε 0
    have hP : 0 < ∏ i, Fin.tail ε i := prod_pos fun i _ => ht i
    have hS : 0 ≤ ∑ i, Fin.tail ε i := sum_nonneg fun i _ => (ht i).le
    have hd : (0 : ℝ) < d ! := Nat.cast_pos.2 d.factorial_pos
    rw [count_succ hε, Nat.cast_sum]
    calc ∑ a ∈ range (⌊E / ε 0⌋₊ + 1), (count (Fin.tail ε) (E - ε 0 * a) : ℝ)
        ≤ ∑ a ∈ range (⌊E / ε 0⌋₊ + 1),
            (E - ε 0 * a + ∑ i, Fin.tail ε i) ^ d / (d ! * ∏ i, Fin.tail ε i) :=
          sum_le_sum fun a ha => ih ht (slice_nonneg h0 hE ha)
      _ = ε 0 ^ d / (d ! * ∏ i, Fin.tail ε i) *
            ∑ a ∈ range (⌊E / ε 0⌋₊ + 1), (E / ε 0 - a + (∑ i, Fin.tail ε i) / ε 0) ^ d := by
          rw [mul_sum]
          refine sum_congr rfl fun a _ => ?_
          rw [show E - ε 0 * a + ∑ i, Fin.tail ε i =
            ε 0 * (E / ε 0 - a + (∑ i, Fin.tail ε i) / ε 0) by field_simp, mul_pow]
          ring
      _ ≤ ε 0 ^ d / (d ! * ∏ i, Fin.tail ε i) *
            ((E / ε 0 + (∑ i, Fin.tail ε i) / ε 0 + 1) ^ (d + 1) / (d + 1)) :=
          mul_le_mul_of_nonneg_left (sum_pow_le d (by positivity) (by positivity)) (by positivity)
      _ = _ := by
          rw [Fin.prod_univ_succ, Fin.sum_univ_succ, Nat.factorial_succ]
          change _ = (E + (ε 0 + ∑ i, Fin.tail ε i)) ^ (d + 1) / (_ * (ε 0 * ∏ i, Fin.tail ε i))
          rw [show E / ε 0 + (∑ i, Fin.tail ε i) / ε 0 + 1 =
            (E + (ε 0 + ∑ i, Fin.tail ε i)) / ε 0 by field_simp; ring, div_pow, pow_succ (ε 0)]
          push_cast
          field_simp

/-- **The count for high energies**: `count / Eᵈ → 1 / (d! ∏ εᵢ)`. -/
theorem tendsto_count {ε : Fin d → ℝ} (hε : ∀ i, 0 < ε i) :
    Tendsto (fun E : ℝ => count ε E / E ^ d) atTop (𝓝 (1 / (d ! * ∏ i, ε i))) := by
  have hP : 0 < ∏ i, ε i := prod_pos fun i _ => hε i
  have hd : (0 : ℝ) < d ! := Nat.cast_pos.2 d.factorial_pos
  have hS : Tendsto (fun E : ℝ => (1 + (∑ i, ε i) / E) ^ d * (1 / (d ! * ∏ i, ε i))) atTop
      (𝓝 (1 / (d ! * ∏ i, ε i))) := by
    have h := ((tendsto_const_nhds (x := ∑ i, ε i)).div_atTop
      (tendsto_id (α := ℝ) (x := atTop))).const_add 1
    simpa using (h.pow d).mul_const (1 / (d ! * ∏ i, ε i))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hS ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with E hE
    rw [le_div_iff₀ (by positivity)]
    calc _ = E ^ d / (d ! * ∏ i, ε i) := by ring
      _ ≤ _ := count_ge hε hE.le
  · filter_upwards [eventually_gt_atTop 0] with E hE
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ _ := count_le hε hE.le
      _ = _ := by
        rw [show E + ∑ i, ε i = (1 + (∑ i, ε i) / E) * E by field_simp, mul_pow]; ring

end PhyslibColdAtoms
