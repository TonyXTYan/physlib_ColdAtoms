/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Measurement.CondensateBell
import PhyslibQuantumMechanics.Nonlocality.FineHidden

/-!
# Binary measurements from full spin counts

## Overview

For the two-branch condensate source, the conditional distribution
of counts given the parities is local. Each station independently
draws a binomial count of the indicated parity. Thus every local
binary response to the count can also be implemented on parity alone.

## Key results

* `recover_counts` reconstructs the complete count distribution.
* `binned_eq` represents any stochastic count binning by two binary
  channels on the parity table.
* `binned_corr` gives the correlation after these channels.

The responses may depend on the local setting. They retain every
trial and act independently conditional on the two counts and settings.
-/

namespace PhyslibColdAtoms.CondensateBell

open PhyslibQuantumMechanics Finset Real

noncomputable section

variable {N M : ℕ}

/-- Binomial draw restricted to a given parity. -/
def draw (N : ℕ) (r : Bool) (k : ℕ) : ℝ := 2 * (if parity k = r then weight N k else 0)

theorem draw_nonneg (N : ℕ) (r : Bool) (k : ℕ) : 0 ≤ draw N r k := by
  unfold draw
  exact mul_nonneg (by norm_num) (by split; exact weight_nonneg ..; exact le_rfl)

theorem draw_total (hN : 0 < N) (r : Bool) : (∑ k ∈ range (N + 1), draw N r k) = 1 := by
  unfold draw
  rw [← Finset.mul_sum, sum_parity_weight hN]
  norm_num

/-- Local draws recover the full count law, including zero-probability cells. -/
theorem recover_counts (hN : 0 < N) (hM : 0 < M) (V φ : ℝ) (α β : Bool → ℝ)
    (x y : Bool) (k l : ℕ) :
    counts N M V φ (α x) (β y) k l =
      ∑ r, ∑ s, table N M V φ α β x y r s * (draw N r k * draw M s l) := by
  rw [table_eq hN hM, counts_eq]
  cases hk : parity k <;> cases hl : parity l <;>
    simp [phaseTable, draw, hk, hl] <;> ring

/-- Compose a local count response with the binomial draw. -/
def channel (hN : 0 < N) (A : Fine.Response ℕ) : Fine.Response Bool where
  mass x a r := ∑ k ∈ range (N + 1), draw N r k * A.mass x a k
  measurable _ _ := measurable_of_finite _
  nonneg x a r := sum_nonneg fun k _ => mul_nonneg (draw_nonneg ..) (A.nonneg x a k)
  total x r := by
    rw [sum_comm]
    simp only [← Finset.mul_sum, A.total, mul_one, draw_total hN]

/-- General stochastic binary readout of the two counts. -/
def binned (N M : ℕ) (V φ : ℝ) (α β : Bool → ℝ) (A B : Fine.Response ℕ) : Fine.Table :=
  fun x y a b => ∑ k ∈ range (N + 1), ∑ l ∈ range (M + 1),
    counts N M V φ (α x) (β y) k l * (A.mass x a k * B.mass y b l)

theorem binned_eq (hN : 0 < N) (hM : 0 < M) (V φ : ℝ) (α β : Bool → ℝ)
    (A B : Fine.Response ℕ) (x y a b : Bool) :
    binned N M V φ α β A B x y a b = ∑ r, ∑ s, table N M V φ α β x y r s *
      ((channel hN A).mass x a r * (channel hM B).mass y b s) := by
  simp only [binned, channel, Fintype.sum_bool, Finset.sum_mul_sum]
  simp only [Finset.mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  rw [recover_counts hN hM V φ α β x y]
  simp only [Fintype.sum_bool]
  ring

theorem binned_left (N : ℕ) (hM : 0 < M) (V φ : ℝ) (α β : Bool → ℝ)
    (A B : Fine.Response ℕ) (x y a : Bool) :
    (∑ b, binned N M V φ α β A B x y a b) =
      ∑ k ∈ range (N + 1), weight N k * A.mass x a k := by
  unfold binned
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  simp only [← Finset.mul_sum, B.total, mul_one, ← Finset.sum_mul, counts_left N hM]

theorem binned_right (hN : 0 < N) (M : ℕ) (V φ : ℝ) (α β : Bool → ℝ)
    (A B : Fine.Response ℕ) (x y b : Bool) :
    (∑ a, binned N M V φ α β A B x y a b) =
      ∑ l ∈ range (M + 1), weight M l * B.mass y b l := by
  unfold binned
  rw [sum_comm]
  conv_lhs => arg 2; ext k; rw [sum_comm]
  rw [sum_comm]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, A.total, one_mul, counts_right hN]

theorem binned_valid (N : ℕ) (hM : 0 < M) {V : ℝ} (hV : |V| ≤ 1) (φ : ℝ)
    (α β : Bool → ℝ) (A B : Fine.Response ℕ) : Fine.Valid (binned N M V φ α β A B) := by
  constructor
  · intro x y a b
    exact sum_nonneg fun k _ => sum_nonneg fun l _ =>
      mul_nonneg (counts_nonneg N M hV ..) (mul_nonneg (A.nonneg ..) (B.nonneg ..))
  · intro x y
    simp_rw [binned_left N hM]
    rw [sum_comm]
    simp only [← Finset.mul_sum, A.total, mul_one, sum_weight]

theorem binned_noSignalling (hN : 0 < N) (hM : 0 < M) (V φ : ℝ)
    (α β : Bool → ℝ) (A B : Fine.Response ℕ) :
    Fine.NoSignalling (binned N M V φ α β A B) := by
  constructor <;> intros <;> simp only [binned_left N hM, binned_right hN M]

/-- Expected output sign at fixed input parity. -/
def mean (D : Fine.Response Bool) (x r : Bool) : ℝ := D.mass x false r - D.mass x true r

/-- Half the sum of the two conditional means. -/
def offset (D : Fine.Response Bool) (x : Bool) : ℝ := (mean D x false + mean D x true) / 2

/-- Half the difference, measuring sensitivity to parity. -/
def gain (D : Fine.Response Bool) (x : Bool) : ℝ := (mean D x false - mean D x true) / 2

theorem binned_corr (hN : 0 < N) (hM : 0 < M) (V φ : ℝ) (α β : Bool → ℝ)
    (A B : Fine.Response ℕ) (x y : Bool) :
    Fine.corr (binned N M V φ α β A B) x y =
      offset (channel hN A) x * offset (channel hM B) y +
      gain (channel hN A) x * gain (channel hM B) y * Fine.corr (table N M V φ α β) x y := by
  let D := channel hN A
  let F := channel hM B
  calc
    _ = ∑ r, ∑ s, table N M V φ α β x y r s * (mean D x r * mean F y s) := by
      simp only [Fine.corr, binned_eq hN hM, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
      unfold D F mean
      ring
    _ = _ := by
      rw [table_eq hN hM, phaseTable_corr]
      simp only [Fintype.sum_bool, phaseTable, Circuit.sign, Bool.false_eq_true,
        ↓reduceIte, D, F, offset, gain]
      ring

/-- A fixed rule for turning the local setting and count into a bit. -/
def bin (f : Bool → ℕ → Bool) : Fine.Response ℕ where
  mass x a k := if f x k = a then 1 else 0
  measurable _ _ := measurable_of_countable _
  nonneg _ _ _ := by split <;> norm_num
  total _ _ := by simp

/-- Assign +1 to every local result, including the empty port. -/
def constantBin := bin fun _ _ => false

/-- Assign the product of all single-atom signs. -/
def parityBin := bin fun _ => parity

theorem binned_parity (N M : ℕ) (V φ : ℝ) (α β : Bool → ℝ) :
    binned N M V φ α β parityBin parityBin = table N M V φ α β := by
  funext x y a b
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  by_cases hk : parity k = a <;> by_cases hl : parity l = b <;>
    simp [parityBin, bin, hk, hl]

theorem constant_score (N : ℕ) (hM : 0 < M) (V φ : ℝ) (α β : Bool → ℝ) (x y : Bool) :
    Fine.score (binned N M V φ α β constantBin constantBin) x y = 2 := by
  norm_num [Fine.score, Fine.corr, binned, constantBin, bin, counts_total N hM]

theorem parity_score (hN : 0 < N) (hM : 0 < M) (V φ : ℝ) :
    Fine.score (binned N M V φ (alice N) (bob M φ) parityBin parityBin) false false =
      2 * √2 * V := by
  rw [binned_parity, tuned hN hM, Fine.score_isotropic]
  norm_num
  ring

end
end PhyslibColdAtoms.CondensateBell
