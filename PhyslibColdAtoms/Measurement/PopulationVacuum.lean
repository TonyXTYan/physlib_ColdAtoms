/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Measurement.CondensateCounts

/-!
# Parity records when a region is empty

In the empty sectors the preparation here is a product of fully
polarised clouds. Count every atom after the balanced spin rotation.
A nonempty cloud has fair parity. The vacuum contains zero atoms in
the negative port, so its parity is even (+1).

* `single_count` includes the zero-atom case of the binomial law.
* `vacant_score` gives two for two empty regions and zero for one.
* `vacant_local` gives a local model for the full table.

No claim about an arbitrary one-sided state is needed. The preparation
of the occupied side is part of this model.
-/

namespace PhyslibColdAtoms.PopulationBell

open PhyslibQuantumMechanics Fine CondensateBell

noncomputable section

/-- Parity probabilities for one fully polarised cloud. -/
def single (N : ℕ) (a : Bool) : ℝ := if N = 0 then (if a then 0 else 1) else 1 / 2

theorem single_count (N : ℕ) (a : Bool) :
    (∑ k ∈ Finset.range (N + 1), if parity k = a then weight N k else 0) = single N a := by
  by_cases h : N = 0
  · subst N
    cases a <;> simp [weight, parity, single]
  · rw [sum_parity_weight (Nat.pos_of_ne_zero h), single, ite_eq_right h]

/-- Two independent polarised inputs, used whenever a site is empty. -/
def vacant (N M : ℕ) : Table := fun _ _ a b => single N a * single M b

/-- The underlying joint counts are independent binomial variables. -/
theorem vacant_counts (N M : ℕ) (x y a b : Bool) :
    vacant N M x y a b =
      ∑ k ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (M + 1),
        if parity k = a ∧ parity l = b then weight N k * weight M l else 0 := by
  rw [vacant, ← single_count, ← single_count, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : parity k = a <;> simp [h, mul_ite]

theorem vacant_valid (N M : ℕ) : Valid (vacant N M) := by
  constructor
  · intro x y a b
    have hp (n : ℕ) (c : Bool) : 0 ≤ single n c := by unfold single; split_ifs <;> norm_num
    exact mul_nonneg (hp N a) (hp M b)
  · intro x y
    by_cases h : N = 0 <;> by_cases k : M = 0 <;> norm_num [vacant, single, h, k]

theorem vacant_noSignalling (N M : ℕ) : NoSignalling (vacant N M) :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem vacant_corr (N M : ℕ) (x y : Bool) :
    corr (vacant N M) x y = if N = 0 ∧ M = 0 then 1 else 0 := by
  by_cases h : N = 0 <;> by_cases k : M = 0 <;> norm_num [corr, vacant, single, h, k]

theorem vacant_score (N M : ℕ) (x y : Bool) :
    score (vacant N M) x y = if N = 0 ∧ M = 0 then 2 else 0 := by
  simp only [score, vacant_corr]
  split <;> norm_num

theorem vacant_local (N M : ℕ) : vacant N M ∈ localPolytope := by
  refine mem_localPolytope_iff.mpr ⟨vacant_valid N M, vacant_noSignalling N M, fun x y => ?_⟩
  rw [vacant_score]
  split <;> norm_num

end
end PhyslibColdAtoms.PopulationBell
