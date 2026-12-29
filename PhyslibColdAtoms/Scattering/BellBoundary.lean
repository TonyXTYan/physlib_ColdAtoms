/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.BellBenchmark
import PhyslibColdAtoms.Scattering.BellConditioning

/-!
# Matched score tables for the count benchmark

## Overview

For each setting pair choose an unbiased binary outcome on each side,
with disagreement probability r. Give each diagonal pair probability
(1 − r)/2 and each off-diagonal pair r/2. There are no missed clicks.
The first two setting pairs have r = 0. At the remaining two use
2p(1 − d) and 2p(1 + d). Under uniform settings, this keeps the overall
disagreement probability p fixed while varying the sign bias d.

## Key results

* `BellLaw.boundaryLaw_local` places the zero-bias table on the local
  CHSH boundary.
* `BellLaw.boundaryLaw_chsh` and `BellLaw.boundaryLaw_fourth` identify
  the exact CHSH score and fourth correlation.
* `BellLaw.boundaryLaw_activity` and `BellLaw.boundaryLaw_signChance`
  give the two binomial parameters.
* `BellLaw.boundaryLaw_tight` attains equality in both score estimates.
* `BellLaw.boundaryLaw_excludes` applies a lower benchmark to events
  depending only on the two counts.

## Hypotheses

Assume 0 < p ≤ 1/4 and 0 ≤ d ≤ 1. These are abstract probability
tables with fair marginals. No physical implementation is assumed.
For the benchmark, use a fixed sample of independent records with
uniform settings. The conclusion does not extend to arbitrary tests
using the complete setting and outcome records.
-/

namespace PhyslibColdAtoms.Scattering.BellLaw

open Set MeasureTheory PhyslibQuantumMechanics.Bell
noncomputable section

/-- Conditional disagreement probability for each setting pair. -/
def boundaryRate (p d : ℝ) (a b : Bool) : ℝ :=
  if a then 2 * p * (if b then 1 + d else 1 - d) else 0

private def fairCell (r : ℝ) (i j : Click) : ℝ :=
  if i = none ∨ j = none then 0 else if i = j then (1 - r) / 2 else r / 2

variable {p d : ℝ} (hp : p ∈ Ioc 0 0.25) (hd : d ∈ Icc 0 1)

include hp hd in
private lemma boundaryRate_mem (a b : Bool) : boundaryRate p d a b ∈ Icc 0 1 := by
  have h : (if b then 1 + d else 1 - d) ∈ Icc (0 : ℝ) 2 := by
    split <;> constructor <;> linarith only [hd.1, hd.2]
  unfold boundaryRate
  split
  · exact ⟨mul_nonneg (by linarith only [hp.1]) h.1,
      (mul_le_mul (show 2 * p ≤ 0.5 by linarith only [hp.2]) h.2 h.1
        (by norm_num)).trans (by norm_num)⟩
  · norm_num

/-- Abstract fair binary table with disagreement probability p and
conditional sign bias d, averaged over settings. -/
def boundaryLaw : BellLaw where
  cell a b := fairCell (boundaryRate p d a b)
  nonneg a b i j := by
    have h := boundaryRate_mem hp hd a b
    unfold fairCell
    split
    · exact le_rfl
    · split <;> linarith only [h.1, h.2]
  total a b := by
    norm_num [fairCell, Fintype.sum_option, Fin.sum_univ_two]
    ring

/-- Both marginals give probability one half to each port and zero to a miss. -/
theorem boundaryLaw_marginals (a b : Bool) (i : Click) :
    (∑ j, (boundaryLaw hp hd).cell a b i j) = (if i = none then 0 else 1 / 2) ∧
    (∑ j, (boundaryLaw hp hd).cell a b j i) = (if i = none then 0 else 1 / 2) := by
  match i with
  | none | some 0 | some 1 =>
    constructor <;> norm_num [boundaryLaw, fairCell, Fintype.sum_option, Fin.sum_univ_two] <;> ring

/-- With no missed clicks the correlation is one minus twice the disagreement rate. -/
theorem boundaryLaw_product (a b : Bool) :
    clickProduct ((boundaryLaw hp hd).cell a b) = 1 - 2 * boundaryRate p d a b := by
  norm_num [clickProduct, boundaryLaw, fairCell, Fintype.sum_option, Fin.sum_univ_two, value]
  ring

/-- Fourth correlation of the matched table. -/
theorem boundaryLaw_fourth :
    clickProduct ((boundaryLaw hp hd).cell true true) = 1 - 4 * p * (1 + d) := by
  rw [boundaryLaw_product]
  norm_num [boundaryRate]
  ring

/-- The signed CHSH score reaches two at d = 0 and rises by 8pd. -/
theorem boundaryLaw_chsh : (boundaryLaw hp hd).chsh = 2 + 8 * p * d := by
  norm_num [chsh, boundaryLaw_product, boundaryRate]
  ring

/-- At zero bias the local score products factor through one common
hidden state. Alice's mean at her second setting is 1 − 4p. -/
theorem boundaryLaw_local :
    (boundaryLaw (d := 0) hp (by norm_num [mem_Icc])).IsLocal := by
  refine ⟨Unit, inferInstance, Measure.dirac (), inferInstance,
    fun a _ => if a then 1 - 4 * p else 1, fun _ _ => 1,
    fun _ => aestronglyMeasurable_const, fun _ => aestronglyMeasurable_const, ?_,
    fun _ _ => by simp, ?_⟩
  · intro a _
    dsimp only
    split
    · rw [abs_le]
      constructor <;> linarith only [hp.1, hp.2]
    · simp
  · intro a b
    rw [boundaryLaw_product]
    cases a <;> cases b <;> norm_num [boundaryRate] <;> ring

/-- A positive bias takes the table strictly above the local bound. -/
theorem boundaryLaw_nonlocal (h : 0 < d) : ¬ (boundaryLaw hp hd).IsLocal := by
  intro hl
  have he := (boundaryLaw hp hd).local_chsh_le hl
  rw [boundaryLaw_chsh] at he
  linarith only [he, mul_pos hp.1 h]

/-- The common disagreement probability is p for every bias. -/
theorem boundaryLaw_activity : (boundaryLaw hp hd).activity = p := by
  have h := (boundaryLaw hp hd).change_moments
  rw [change_mean, boundaryLaw_chsh, boundaryLaw_fourth] at h
  unfold activity
  linarith only [h]

/-- Among disagreements the probability of a positive change is (1 + d)/2. -/
theorem boundaryLaw_signChance : (boundaryLaw hp hd).signChance = (1 + d) / 2 := by
  rw [signChance, boundaryLaw_activity, change_mean, boundaryLaw_chsh]
  have h := hp.1
  field_simp
  ring

/-- If the abstract error sum at N exceeds twice the target, any
rejection set in the two counts at n ≤ N fails at least one error
target for these two particular tables. -/
theorem boundaryLaw_excludes {n N : ℕ} {α : ℝ} (hn : n ≤ N)
    (hb : 2 * α < minimumCountRisk N p d) (A : Set (ℕ × ℕ)) :
    α < ((boundaryLaw (d := 0) hp (by norm_num [mem_Icc])).trials n).real
      {r | (activeCount r, plusCount r) ∈ A} ∨
    α < ((boundaryLaw hp hd).trials n).real {r | (activeCount r, plusCount r) ∈ A}ᶜ := by
  have hg (m : ℕ) (_ : m ≤ n) (k : ℕ) (_ : k ≤ m) :
      A.indicator (1 : ℕ × ℕ → ℝ) (m, k) ∈ Icc 0 1 := by
    by_cases h : (m, k) ∈ A <;> simp [h]
  have hp' : p ∈ Icc 0 1 := ⟨hp.1.le, by linarith only [hp.2]⟩
  have h := minimumCountRisk_excludes (g := fun m k => A.indicator 1 (m, k)) hp' hn hb hg
  have he : {r : Fin n → Shot | (activeCount r, plusCount r) ∈ A}ᶜ =
      {r | (activeCount r, plusCount r) ∈ Aᶜ} := rfl
  rw [he, count_event, count_event, boundaryLaw_activity, boundaryLaw_activity,
    boundaryLaw_signChance, boundaryLaw_signChance, add_zero]
  simp only [indicator_compl']
  exact h

/-- Substitution p = fv and d = z/(8v) saturates both score inequalities
of the sign test at u = f. -/
theorem boundaryLaw_tight {f z v : ℝ} (hp : f * v ∈ Ioc 0 0.25) (hd : z / (8 * v) ∈ Icc 0 1) :
    (boundaryLaw hp hd).chsh = 2 + z * f ∧
      clickProduct ((boundaryLaw hp hd).cell true true) = 1 - 4 * (v + z / 8) * f := by
  have hv : v ≠ 0 := right_ne_zero_of_mul hp.1.ne'
  rw [boundaryLaw_chsh, boundaryLaw_fourth]
  constructor <;> field_simp

end
end PhyslibColdAtoms.Scattering.BellLaw
