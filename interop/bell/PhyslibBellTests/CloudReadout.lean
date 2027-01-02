/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.CountParity
import PhyslibColdAtoms.Measurement.PopulationCloud

/-!
# Resolving fluorescence parity on a pair of spinor condensates

Each atom has one binary readout. An unusable gate counts as no click.
We keep every local count, including zero. The number of gates is the
local population before the settings. For an empty region the parity
is even. If just one region is empty the populated region starts in
a polarised state.

There is one gate for each atom, including the dark port, and none
in vacuum. The click probabilities are bg and bg + (1-bg) eff. A
missed signal still permits background. Any assignment of blanks must
be included in these effective probabilities. Unresolved or correlated
readout requires a separate model.

The gates are conditionally independent, with common parameters per
arm. Each arm's bias and gain are raised to its own atom number.
-/

namespace PhyslibBellTests.Cloud

open PhyslibQuantumMechanics PhyslibColdAtoms CondensateBell PopulationBell
open PhyslibQuantumOptics Eberhard CountParity Real Finset
noncomputable section

/-- An empty region has no coherent pair of branches. -/
def occupied (N M : ℕ) (V : ℝ) : ℝ := if N = 0 ∨ M = 0 then 0 else V

variable (D G : Counter) (N M : ℕ) (V φ : ℝ) (A B : Bool → ℝ)

/-- Sum every count pair against independent conditional decision laws. -/
def recorded : Fine.Table := fun x y a b =>
  ∑ k ∈ range (N + 1), ∑ l ∈ range (M + 1),
    counts N M (occupied N M V) φ (A x) (B y) k l *
    kernel D N k a * kernel G M l b

theorem average (a : Bool) :
    (∑ k ∈ range (N+1), weight N k * kernel D N k a) =
      (1 + Circuit.sign a * bias D ^ N) / 2 := by
  simp only [kernel_eq]
  trans ∑ k ∈ range (N+1), (weight N k + Circuit.sign a *
    (weight N k * (response D true ^ k * response D false ^ (N-k)))) / 2
  · refine sum_congr rfl fun k _ => ?_
    ring
  rw [← sum_div, sum_add_distrib, sum_weight, ← mul_sum, sum_weight_pow, response_sum]

theorem alternating {N : ℕ} (hn : 0 < N) (a : Bool) :
    (∑ k ∈ range (N+1), Circuit.sign (parity k) * weight N k * kernel D N k a) =
      Circuit.sign a * D.gain ^ N / 2 := by
  simp only [kernel_eq]
  trans ∑ k ∈ range (N+1), (Circuit.sign (parity k) * weight N k + Circuit.sign a *
    (weight N k * ((-response D true) ^ k * response D false ^ (N-k)))) / 2
  · refine sum_congr rfl fun k _ => ?_
    rw [sign_parity, neg_eq_neg_one_mul (response D true), mul_pow]
    ring
  rw [← sum_div, sum_add_distrib, sum_sign_weight hn, zero_add, ← mul_sum, sum_weight_pow,
    response_difference]

/-- Signed amplitude of the parity fringe after all individual readouts. -/
def contrast := D.gain ^ N * G.gain ^ M * occupied N M V

private theorem separate (x y a b : Bool) :
    recorded D G N M V φ A B x y a b =
      (∑ k ∈ range (N+1), weight N k * kernel D N k a) *
      (∑ l ∈ range (M+1), weight M l * kernel G M l b) +
      (∑ k ∈ range (N+1), Circuit.sign (parity k) * weight N k * kernel D N k a) *
      (∑ l ∈ range (M+1), Circuit.sign (parity l) * weight M l * kernel G M l b) *
      (occupied N M V * cos (N * A x + M * B y + φ)) := by
  simp only [recorded, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  simp only [mul_sum, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  rw [counts_eq]
  ring

/-- Complete probability, including the two local biases. -/
theorem cell (x y a b : Bool) :
    recorded D G N M V φ A B x y a b =
      ((1 + Circuit.sign a * bias D ^ N) * (1 + Circuit.sign b * bias G ^ M) +
      Circuit.sign a * Circuit.sign b * contrast D G N M V *
        cos (N * A x + M * B y + φ)) / 4 := by
  rw [separate, average, average, contrast]
  by_cases h : N = 0 ∨ M = 0
  · simp only [occupied, ite_eq_left h, mul_zero, zero_mul, add_zero]
    ring
  rw [alternating D (by omega : 0 < N), alternating G (by omega : 0 < M)]
  ring

theorem valid {V : ℝ} (hv : |V| ≤ 1) :
    Fine.Valid (recorded D G N M V φ A B) := by
  constructor
  · intro x y a b
    have h : |occupied N M V| ≤ 1 := by unfold occupied; split; norm_num; exact hv
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg
      (mul_nonneg (counts_nonneg N M h ..) (CountParity.nonneg ..)) (CountParity.nonneg ..)
  · intro x y
    simp only [Fintype.sum_bool, cell, Circuit.sign, Bool.false_eq_true, ↓reduceIte]
    ring

theorem no_signal : Fine.NoSignalling (recorded D G N M V φ A B) := by
  constructor <;> intros <;>
    simp only [Fintype.sum_bool, cell, Circuit.sign, Bool.false_eq_true, ↓reduceIte] <;> ring

theorem corr (x y : Bool) :
    Fine.corr (recorded D G N M V φ A B) x y =
      bias D ^ N * bias G ^ M + contrast D G N M V * cos (N * A x + M * B y + φ) := by
  simp [Fine.corr, cell, Circuit.sign]
  ring

/-- In the absence of loss and background the old number and parity
assignments are recovered, even for one-sided or double vacuum. -/
theorem perfect : recorded (.clean 1 (by simp)) (.clean 1 (by simp)) N M V φ A B =
    cloud N M V φ A B := by
  have h (n k : ℕ) (a : Bool) :
      kernel (.clean 1 (by simp)) n k a = if parity k = a then 1 else 0 := by
    rw [kernel_eq]
    norm_num [response, Counter.clean, Counter.response, Counter.gain, ← sign_parity]
    cases parity k <;> cases a <;> norm_num [Circuit.sign]
  funext x y a b
  simp only [recorded, h, cloud_counts, occupied, mul_ite, mul_one, mul_zero]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  split_ifs <;> grind

end
end PhyslibBellTests.Cloud
