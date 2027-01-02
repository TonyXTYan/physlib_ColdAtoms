/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Measurement.PopulationAxes
import PhyslibColdAtoms.Measurement.PopulationVacuum
import PhyslibColdAtoms.Measurement.CondensateBell

/-!
# Population-dependent rotations with all trials retained

## Overview

On trials with two nonempty regions the source supplies the specified
two-branch condensate with signed contrast V and phase φ. If either
region is empty the other is fully polarised. A local pulse is followed
by parity counting, including even parity for the vacuum. Each station
can set its own pulse from its own atom number before the setting bit
selects one of two angles.

## Key results

* `cloud_counts` recovers all cells from the count law.
* `Source.tuned_score` adds the deterministic contribution of the double
  vacuum to the weighted contrast. One-sided trials give zero product.
* `Source.tuned_local_iff` tests the full recorded law for locality.
* `Source.maximum` shows that for nonnegative contrasts, local counts
  suffice to attain the upper bound even with both counts announced.
  `Source.all_local_iff` gives the corresponding locality threshold.

The local number information is assumed available without disturbing
the supplied state. The phase is common and calibrated. Population
fluctuations and the contrast may be correlated.
-/

namespace PhyslibColdAtoms.PopulationBell

open PhyslibQuantumMechanics Fine Real CondensateBell

noncomputable section

/-- Parity law in a given sector. An empty region is retained. -/
def cloud (N M : ℕ) (V φ : ℝ) (A B : Bool → ℝ) : Table :=
  if N = 0 ∨ M = 0 then vacant N M else CondensateBell.table N M V φ A B

/-- The count formula with zero contrast in empty sectors reduces to
the independent binomial weights of the polarised preparation. -/
theorem cloud_counts (N M : ℕ) (V φ : ℝ) (A B : Bool → ℝ) (x y a b : Bool) :
    cloud N M V φ A B x y a b =
      ∑ k ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (M + 1),
        if parity k = a ∧ parity l = b then
          counts N M (if N = 0 ∨ M = 0 then 0 else V) φ (A x) (B y) k l else 0 := by
  by_cases h : N = 0 ∨ M = 0
  · simp [cloud, h, vacant_counts, counts_eq]
  · simp [cloud, h, CondensateBell.table]

theorem cloud_valid (N M : ℕ) {V : ℝ} (hv : |V| ≤ 1) (φ : ℝ) (A B : Bool → ℝ) :
    Valid (cloud N M V φ A B) := by
  unfold cloud
  split
  · exact vacant_valid N M
  · exact CondensateBell.valid (by omega) (by omega) hv _ _ _

theorem cloud_noSignalling (N M : ℕ) (V φ : ℝ) (A B : Bool → ℝ) :
    NoSignalling (cloud N M V φ A B) := by
  unfold cloud
  split
  · exact vacant_noSignalling N M
  · exact CondensateBell.noSignalling (by omega) (by omega) _ _ _ _

/-- Signed contribution of a sector under the local tuning. -/
def contribution (N M : ℕ) (V : ℝ) : ℝ :=
  (if N = 0 ∧ M = 0 then 2 else 0) + 2 * √2 * (if N = 0 ∨ M = 0 then 0 else V)

theorem cloud_score_le (N M : ℕ) (V φ : ℝ) (A B : Bool → ℝ) (x y : Bool) :
    |score (cloud N M V φ A B) x y| ≤ contribution N M |V| := by
  unfold cloud contribution
  split
  · rw [vacant_score]
    split <;> norm_num
  · rw [table_eq (by omega) (by omega), ite_eq_right (show ¬(N = 0 ∧ M = 0) by omega),
      zero_add]
    exact phaseTable_score_le ..

theorem cloud_tuned_score (N M : ℕ) (V φ : ℝ) (x y : Bool) :
    score (cloud N M V φ (alice N) (bob M φ)) x y =
      contribution N M (if x || y then 0 else V) := by
  unfold cloud contribution
  split
  · rw [vacant_score, mul_zero, add_zero]
  · rw [CondensateBell.tuned (by omega) (by omega), score_isotropic,
      ite_eq_right (show ¬(N = 0 ∧ M = 0) by omega)]
    split <;> ring

namespace Source

variable {ι : Type*} [Fintype ι] (S : Source ι)

/-- All sectors with a common source phase and label-dependent contrast. -/
def clouds (V : ι → ℝ) (φ : ℝ) (i : ι) : (Bool → ℝ) → (Bool → ℝ) → Table :=
  cloud (S.left i) (S.right i) (V i) φ

/-- Compensate the common offset at Bob and scale by the two local sizes. -/
def tuned (V : ι → ℝ) (φ : ℝ) : Table :=
  S.adapted (S.clouds V φ) alice (fun M => bob M φ)

/-- Total weight of the double vacuum. -/
def vacuum : ℝ :=
  ∑ i, if S.left i = 0 ∧ S.right i = 0 then S.weight i else 0

/-- The unnormalised contrast carried by trials with both sites occupied. -/
def contrast (V : ι → ℝ) : ℝ :=
  ∑ i, S.weight i * (if S.left i = 0 ∨ S.right i = 0 then 0 else V i)

theorem vacuum_mem : S.vacuum ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact Finset.sum_nonneg fun i _ => by split <;> simp [S.nonneg]
  · rw [← S.total]
    exact Finset.sum_le_sum fun i _ => by split <;> simp [S.nonneg]

theorem sum_contribution (V : ι → ℝ) :
    (∑ i, S.weight i * contribution (S.left i) (S.right i) (V i)) =
      2 * S.vacuum + 2 * √2 * S.contrast V := by
  simp only [vacuum, contrast, contribution, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split <;> ring

theorem tuned_valid {V : ι → ℝ} (hV : ∀ i, 0 < S.weight i → |V i| ≤ 1) (φ : ℝ) :
    Valid (S.tuned V φ) :=
  S.valid (fun i hi => cloud_valid _ _ (hV i hi) _ _ _)

theorem tuned_noSignalling (V : ι → ℝ) (φ : ℝ) : NoSignalling (S.tuned V φ) :=
  S.noSignalling (fun _ _ => cloud_noSignalling ..)

/-- Every signed facet includes the double vacuum. The other occupied
trials contribute only to the intended facet. -/
theorem tuned_score (V : ι → ℝ) (φ : ℝ) (x y : Bool) :
    score (S.tuned V φ) x y =
      2 * S.vacuum + if x || y then 0 else 2 * √2 * S.contrast V := by
  simp only [tuned, adapted, score_mix, clouds, cloud_tuned_score]
  split
  · rw [S.sum_contribution (fun _ => 0)]
    simp [contrast]
  · exact S.sum_contribution V

/-- Exact locality criterion for the calibrated settings, allowing
signed contrast and arbitrary proportions of empty trials. -/
theorem tuned_local_iff {V : ι → ℝ} (hV : ∀ i, 0 < S.weight i → |V i| ≤ 1) (φ : ℝ) :
    S.tuned V φ ∈ localPolytope ↔ |S.vacuum + √2 * S.contrast V| ≤ 1 := by
  have he : score (S.tuned V φ) false false = 2 * (S.vacuum + √2 * S.contrast V) := by
    rw [tuned_score]
    simp
    ring
  constructor
  · intro h
    have ht := (local_constraints h).2.2 false false
    rw [he, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)] at ht
    linarith
  · intro h
    refine mem_localPolytope_iff.mpr
      ⟨S.tuned_valid hV φ, S.tuned_noSignalling V φ, fun x y => ?_⟩
    rw [tuned_score]
    split
    · rw [add_zero, abs_of_nonneg (mul_nonneg (by norm_num) S.vacuum_mem.1)]
      linarith [S.vacuum_mem.2]
    · rw [abs_le]
      constructor <;> linarith [abs_le.mp h]

/-- With nonnegative contrast the same local programmes maximise the
score on every occupied sector. Public count information cannot improve it. -/
theorem maximum {V : ι → ℝ} (hV : ∀ i, 0 < S.weight i → V i ∈ Set.Icc (0 : ℝ) 1) (φ : ℝ) :
    IsGreatest (S.adaptedScores (S.clouds V φ) false false)
      (2 * S.vacuum + 2 * √2 * S.contrast V) ∧
    IsGreatest (S.announcedScores (S.clouds V φ) false false)
      (2 * S.vacuum + 2 * √2 * S.contrast V) := by
  rw [← S.sum_contribution]
  apply S.adapted_max _ alice (fun M => bob M φ)
  · intro i _hi
    exact cloud_tuned_score _ _ _ _ false false
  · intro i hi A B
    have h := cloud_score_le (S.left i) (S.right i) (V i) φ A B false false
    rw [abs_of_nonneg (hV i hi).1] at h
    exact h

/-- The exact threshold for locality for every two-setting choice even
with both counts available. Each choice may have its own local model. -/
theorem all_local_iff {V : ι → ℝ} (hV : ∀ i, 0 < S.weight i → V i ∈ Set.Icc (0 : ℝ) 1)
    (φ : ℝ) :
    (∀ A B, S.announced (S.clouds V φ) A B ∈ localPolytope) ↔
      S.vacuum + √2 * S.contrast V ≤ 1 := by
  have hv (i) (hi : 0 < S.weight i) : |V i| ≤ 1 := by
    rw [abs_of_nonneg (hV i hi).1]
    exact (hV i hi).2
  constructor
  · intro h
    have ht : S.tuned V φ ∈ localPolytope :=
      h (fun p => alice p.1) (fun p => bob p.2 φ)
    exact (abs_le.mp ((S.tuned_local_iff hv φ).mp ht)).2
  · intro h A B
    refine mem_localPolytope_iff.mpr
      ⟨S.valid (fun i hi => cloud_valid _ _ (hv i hi) _ _ _),
        S.noSignalling (fun _ _ => cloud_noSignalling ..), fun x y => ?_⟩
    have hu (i) (hi : 0 < S.weight i) (a b : Bool → ℝ) :
        |score (S.clouds V φ i a b) x y| ≤ contribution (S.left i) (S.right i) (V i) := by
      have hm := cloud_score_le (S.left i) (S.right i) (V i) φ a b x y
      rw [abs_of_nonneg (hV i hi).1] at hm
      exact hm
    apply (S.announced_le hu _ ⟨A, B, rfl⟩).trans
    rw [S.sum_contribution]
    linarith

/-- If both sites are always occupied at unit contrast, scaling the
angles by the local populations recovers every ideal circuit cell. -/
theorem tuned_ideal (h : ∀ i, 0 < S.weight i → 0 < S.left i ∧ 0 < S.right i) (φ : ℝ) :
    S.tuned (fun _ => 1) φ = Circuit.ideal := by
  refine S.mix_eq fun i hi => ?_
  obtain ⟨hl, hr⟩ := h i hi
  rw [clouds, cloud, ite_eq_right (by omega)]
  exact CondensateBell.ideal hl hr φ

end Source
end
end PhyslibColdAtoms.PopulationBell
