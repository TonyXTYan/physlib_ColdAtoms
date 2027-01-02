/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.FineBoxes

/-!
# Bell statistics with fluctuating atom numbers

## Overview

A finite source label specifies the atom counts in Alice's and Bob's
regions. Different labels may give the same counts. Their probabilities
are common to all four setting pairs, with no assumption that the two
populations are independent. An empty region still supplies a binary
output according to the specified sector table.

## Key results

* `Source.mix_apply` and `Source.score_mix` give the unconditional law
  and all four signed scores.
* `Source.valid`, `Source.noSignalling` and `Source.local_of_local` lift
  sector properties to the whole ensemble.
* `Source.score_eq_iff` characterises equality in the absolute bound.
  All occupied sectors must saturate it in the same orientation.
* `Source.herald` conditions the law on a count test before choosing the
  settings. `Source.herald_mix` gives the unnormalised cell weights.

## Hypotheses

The count distribution describes a classical mixture. Each occupied
sector must supply the hypotheses of the result being applied. The
herald must have positive probability and be independent of the choice
of settings conditional on the source label.
-/

namespace PhyslibColdAtoms.PopulationBell

open PhyslibQuantumMechanics Fine

noncomputable section

/-- Classical source labels and the local populations recorded before the
settings. Labels of zero probability are allowed. -/
structure Source (ι : Type*) [Fintype ι] where
  /-- Number of atoms in Alice's region. -/
  left : ι → ℕ
  /-- Number of atoms in Bob's region. -/
  right : ι → ℕ
  /-- Probability of the label, independent of both settings. -/
  weight : ι → ℝ
  /-- Each weight is nonnegative. -/
  nonneg : ∀ i, 0 ≤ weight i
  /-- No further normalisation or loss of trials. -/
  total : ∑ i, weight i = 1

namespace Source

variable {ι : Type*} [Fintype ι] (S : Source ι)

/-- Forget the label after assigning two outputs on every trial. -/
def mix (T : ι → Table) : Table := fun x y a b => ∑ i, S.weight i * T i x y a b

theorem mix_apply (T : ι → Table) (x y a b : Bool) :
    S.mix T x y a b = ∑ i, S.weight i * T i x y a b := rfl

theorem corr_mix (T : ι → Table) (x y : Bool) :
    corr (S.mix T) x y = ∑ i, S.weight i * corr (T i) x y := by
  simp only [corr, mix_apply, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]

theorem score_mix (T : ι → Table) (x y : Bool) :
    score (S.mix T) x y = ∑ i, S.weight i * score (T i) x y := by
  simp only [score, corr_mix, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]

theorem mix_eq {T : ι → Table} {P : Table} (h : ∀ i, 0 < S.weight i → T i = P) :
    S.mix T = P := by
  funext x y a b
  rw [mix_apply, ← one_mul (P x y a b), ← S.total, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases (S.nonneg i).eq_or_lt with hi | hi
  · simp [← hi]
  · rw [h i hi]

/-- Arbitrary signed contrasts combine linearly in the isotropic family. -/
theorem mix_isotropic (v : ι → ℝ) :
    S.mix (fun i => isotropic (v i)) = isotropic (∑ i, S.weight i * v i) := by
  funext x y a b
  by_cases h : CHSH.win x y a b = true <;>
    simp [mix, isotropic, h, ← mul_div_assoc, mul_add, mul_sub, ← Finset.sum_div,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, S.total]

private theorem weighted_eq {f g : ι → ℝ} (h : ∀ i, 0 < S.weight i → f i = g i) :
    (∑ i, S.weight i * f i) = ∑ i, S.weight i * g i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases (S.nonneg i).eq_or_lt with hi | hi
  · simp [← hi]
  · rw [h i hi]

variable {T : ι → Table}

theorem valid (h : ∀ i, 0 < S.weight i → Valid (T i)) : Valid (S.mix T) := by
  constructor
  · intro x y a b
    refine Finset.sum_nonneg fun i _ => ?_
    rcases (S.nonneg i).eq_or_lt with hi | hi
    · simp [← hi]
    · exact mul_nonneg hi.le ((h i hi).1 x y a b)
  · intro x y
    simp only [mix_apply, Fintype.sum_bool, ← Finset.sum_add_distrib, ← mul_add]
    have ht := S.weighted_eq (f := fun i => ∑ a, ∑ b, T i x y a b)
      (g := fun _ => 1) (fun i hi => (h i hi).2 x y)
    simpa only [Fintype.sum_bool, mul_one, S.total] using ht

theorem noSignalling (h : ∀ i, 0 < S.weight i → NoSignalling (T i)) :
    NoSignalling (S.mix T) := by
  constructor
  · intro x y z a
    simp only [mix_apply, Fintype.sum_bool, ← Finset.sum_add_distrib, ← mul_add]
    exact S.weighted_eq fun i hi => by simpa only [Fintype.sum_bool] using (h i hi).1 x y z a
  · intro x z y b
    simp only [mix_apply, Fintype.sum_bool, ← Finset.sum_add_distrib, ← mul_add]
    exact S.weighted_eq fun i hi => by simpa only [Fintype.sum_bool] using (h i hi).2 x z y b

/-- An upper bound may vary from sector to sector. -/
theorem score_le {m : ι → ℝ} {x y : Bool}
    (h : ∀ i, 0 < S.weight i → |score (T i) x y| ≤ m i) :
    |score (S.mix T) x y| ≤ ∑ i, S.weight i * m i := by
  rw [score_mix]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (S.nonneg i)]
  rcases (S.nonneg i).eq_or_lt with hi | hi
  · simp [← hi]
  · exact mul_le_mul_of_nonneg_left (h i hi) hi.le

theorem score_le_const {M : ℝ} {x y : Bool}
    (h : ∀ i, 0 < S.weight i → |score (T i) x y| ≤ M) :
    |score (S.mix T) x y| ≤ M := by
  simpa only [← Finset.sum_mul, S.total, one_mul] using S.score_le (m := fun _ => M) h

private theorem weighted_eq_iff {f g : ι → ℝ} (h : ∀ i, 0 < S.weight i → f i ≤ g i) :
    (∑ i, S.weight i * f i) = (∑ i, S.weight i * g i) ↔
      ∀ i, 0 < S.weight i → f i = g i := by
  have hl (i) (_ : i ∈ Finset.univ) : S.weight i * f i ≤ S.weight i * g i := by
    rcases (S.nonneg i).eq_or_lt with hi | hi
    · simp [← hi]
    · exact mul_le_mul_of_nonneg_left (h i hi) hi.le
  exact ⟨fun e i hi => mul_left_cancel₀ hi.ne'
    ((Finset.sum_eq_sum_iff_of_le hl).mp e i (Finset.mem_univ i)), S.weighted_eq⟩

/-- Saturating the average of absolute bounds requires one common sign
on the support. Zero-weight labels impose no condition. -/
theorem score_eq_iff {m : ι → ℝ} {x y : Bool}
    (h : ∀ i, 0 < S.weight i → |score (T i) x y| ≤ m i) :
    |score (S.mix T) x y| = (∑ i, S.weight i * m i) ↔
      (∀ i, 0 < S.weight i → score (T i) x y = m i) ∨
      (∀ i, 0 < S.weight i → score (T i) x y = -m i) := by
  have hp := (abs_nonneg _).trans (S.score_le h)
  rw [abs_eq hp, score_mix]
  apply or_congr
  · exact S.weighted_eq_iff fun i hi => (abs_le.mp (h i hi)).2
  · rw [eq_comm, ← Finset.sum_neg_distrib]
    simp only [← mul_neg]
    rw [S.weighted_eq_iff (fun i hi => (abs_le.mp (h i hi)).1)]
    simp only [eq_comm]

/-- Mixing over populations cannot turn local sectors into a violation. -/
theorem local_of_local (h : ∀ i, 0 < S.weight i → T i ∈ localPolytope) :
    S.mix T ∈ localPolytope := by
  have hc (i) (hi) := local_constraints (h i hi)
  exact mem_localPolytope_iff.mpr ⟨S.valid (fun i hi => (hc i hi).1),
    S.noSignalling (fun i hi => (hc i hi).2.1),
    fun x y => S.score_le_const (fun i hi => (hc i hi).2.2 x y)⟩

/-- Probability that the two counts pass a specified test. A test on a
single local count can ignore its other argument. -/
def mass (keep : ℕ → ℕ → Bool) : ℝ :=
  ∑ i, if keep (S.left i) (S.right i) then S.weight i else 0

/-- A joint count announcement before the settings may define a trial.
All accepted trials remain in the table. -/
def herald (keep : ℕ → ℕ → Bool) (h : 0 < S.mass keep) : Source ι where
  left := S.left
  right := S.right
  weight i := (if keep (S.left i) (S.right i) then S.weight i else 0) / S.mass keep
  nonneg i := div_nonneg (by split <;> simp [S.nonneg]) h.le
  total := by rw [← Finset.sum_div, ← mass, div_self h.ne']

theorem herald_mix (keep : ℕ → ℕ → Bool) (h : 0 < S.mass keep) (T : ι → Table)
    (x y a b : Bool) :
    (S.herald keep h).mix T x y a b =
      (∑ i, if keep (S.left i) (S.right i) then S.weight i * T i x y a b else 0) /
        S.mass keep := by
  simp only [mix_apply, herald, div_mul_eq_mul_div, ite_mul, zero_mul, Finset.sum_div]

/-- Every setting-independent count filter preserves locality for a
local source, even if passing depends on both populations. -/
theorem herald_local (keep : ℕ → ℕ → Bool) (h : 0 < S.mass keep)
    (hl : ∀ i, 0 < S.weight i → T i ∈ localPolytope) :
    (S.herald keep h).mix T ∈ localPolytope := by
  refine (S.herald keep h).local_of_local fun i hi => hl i ?_
  rcases (S.nonneg i).eq_or_lt with hi' | hi'
  · simp [herald, ← hi'] at hi
  · exact hi'

end Source
end
end PhyslibColdAtoms.PopulationBell
