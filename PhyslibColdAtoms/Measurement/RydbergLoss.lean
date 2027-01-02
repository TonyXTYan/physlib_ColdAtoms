/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Measurement.RydbergBell

/-!
# Bell records for Rydberg pairs with loss

## Overview

After setting the output labels, assign an absent atom to logical port
one at either site. Every trial contributes one pair of bits, even when
both atoms are absent. The retained population in rr during preparation
is a separate coherent error.

## Key results

* `all_trials` groups all nine local detection patterns into four cells.
* `local_iff` tests membership of the recorded table in the local polytope.
* `selection_control` gives a local recorded table for which the
  conditional table of surviving pairs violates CHSH.
* `strong_win` gives a uniform win floor under strong blockade.
  `demo_win` instantiates it with 98% survival and nonzero leakage.

## Hypotheses

Each atom survives independently with a fixed probability independent
of settings and ports. A survivor is discriminated perfectly. The binary
detector resolves a positive port-zero event or returns one. Independent
uniform settings are used to interpret game probabilities.
-/

namespace PhyslibColdAtoms.Rydberg

open PhyslibQuantumMechanics Real

noncomputable section

variable (B : ℝ) (p q : Set.Icc (0 : ℝ) 1)

/-- A bright decision requires a surviving atom in port zero. -/
def receiver (η : Set.Icc (0 : ℝ) 1) : AtomicBell.Readout :=
  ⟨η.val, 0, η.property, by constructor <;> norm_num⟩

/-- Any negative decision, including loss, returns true. -/
def bit (i : Bell.Click) : Bool := decide (i ≠ some 0)

/-- Joint probabilities including the loss symbol on each arm. -/
def clicks (x y : Bool) : Bell.Click → Bell.Click → ℝ :=
  Bell.lossyProb p.val q.val
    (prob B (if x then π / 2 else 0) (if y then 5 * π / 4 else 3 * π / 4))

/-- The two binary records at every setting. -/
def table : Fine.Table := AtomicBell.recorded (receiver p) (receiver q) (target B)

/-- Marginalising the physical outcomes with the local bit rule gives
the recorded table without conditioning on joint survival. -/
theorem all_trials (x y a b : Bool) :
    (∑ i, ∑ j, if bit i = a ∧ bit j = b then clicks B p q x y i j else 0) =
      table B p q x y a b := by
  cases a <;> cases b <;>
    norm_num [Fintype.sum_option, Fin.sum_univ_two, bit, clicks, target_eq, Bell.lossyProb,
      table, AtomicBell.recorded, AtomicBell.observed, AtomicBell.Readout.channel,
      receiver] <;> ring

theorem valid : Fine.Valid (table B p q) := by
  apply AtomicBell.recorded_valid
  intro x y
  rw [target, abs_mul, abs_of_nonneg (visibility_mem B).1]
  have hs : √2 ≤ 2 := (sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
  have hh : visibility B * (√2 / 2) ≤ 1 := calc
    _ ≤ 1 * (√2 / 2) := mul_le_mul_of_nonneg_right (visibility_mem B).2 (by positivity)
    _ ≤ 1 := by linarith
  split <;> simpa only [abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ √2 / 2)] using hh

theorem noSignalling : Fine.NoSignalling (table B p q) :=
  AtomicBell.recorded_noSignalling _ _ _

/-- The double miss contributes to every correlation, even when the
survivor marginals are fair. -/
theorem corr (x y : Bool) :
    Fine.corr (table B p q) x y =
    (1 - p.val) * (1 - q.val) + p.val * q.val * target B x y := by
  have h := AtomicBell.corr_eq (receiver p) (receiver q) (target B x y)
  change Fine.corr (table B p q) x y = _ at h
  rw [h]
  simp only [AtomicBell.Readout.offset, AtomicBell.Readout.gain, receiver]
  ring

theorem score (x y : Bool) :
    Fine.score (table B p q) x y = 2 * (1 - p.val) * (1 - q.val) +
      if x || y then 0 else 2 * √2 * p.val * q.val * visibility B := by
  cases x <;> cases y <;> simp [Fine.score, corr, target] <;> ring

/-- Sharp locality criterion for the whole table with possibly
different survival probabilities at the two stations. -/
theorem local_iff : table B p q ∈ Fine.localPolytope ↔
    (1 - p.val) * (1 - q.val) + √2 * p.val * q.val * visibility B ≤ 1 := by
  rw [Fine.mem_localPolytope_iff]
  have h₀ := sub_nonneg.mpr p.property.2
  have h₁ := sub_nonneg.mpr q.property.2
  have h₂ : 0 ≤ √2 * p.val * q.val * visibility B :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) p.property.1) q.property.1)
      (visibility_mem B).1
  constructor
  · rintro ⟨_,_,hf⟩
    have h := (abs_le.mp (hf false false)).2
    norm_num [score] at h
    linarith
  · intro h
    refine ⟨valid B p q, noSignalling B p q, fun x y => ?_⟩
    rw [score, abs_le]
    split <;> constructor <;> linarith [mul_nonneg h₀ h₁]

/-- The symmetric critical survival, including equality and zero
survival on the local side of the boundary. -/
theorem threshold : table B p p ∉ Fine.localPolytope ↔
    2 / (1 + √2 * visibility B) < p.val := by
  have hv := (visibility_mem B).1
  rw [local_iff, not_le, div_lt_iff₀ (by positivity)]
  constructor
  · intro h
    by_contra! hg
    linarith [mul_le_mul_of_nonneg_left hg p.property.1]
  · intro h
    have hp : 0 < p.val := pos_of_mul_pos_left (lt_trans (by norm_num) h) (by positivity)
    linarith [mul_lt_mul_of_pos_left h hp]

/-- Restrict to trials with two surviving atoms and renormalise at
each setting. This table is used only for the comparison below. -/
def selected : Fine.Table := fun x y a b =>
  clicks B p q x y (some (if a then 1 else 0)) (some (if b then 1 else 0)) /
  (∑ i, ∑ j, clicks B p q x y (some i) (some j))

theorem survival_mass (x y : Bool) :
    (∑ i, ∑ j, clicks B p q x y (some i) (some j)) = p.val * q.val := by
  norm_num [Fin.sum_univ_two, clicks, target_eq, Bell.lossyProb, AtomicBell.fair]
  ring

/-- The survival cut cancels independent loss from every probability. -/
theorem selected_eq (hp : 0 < p.val) (hq : 0 < q.val) : selected B p q = ports B := by
  funext x y a b
  rw [selected, survival_mass, clicks, Bell.lossyProb, ports]
  exact mul_div_cancel_left₀ _ (mul_pos hp hq).ne'

/-- At 80% survival per atom the all-trial table is local, although
the retained 64% of trials reproduce the ideal quantum table. -/
theorem selection_control :
    let r : Set.Icc (0 : ℝ) 1 := ⟨4 / 5, by constructor <;> norm_num⟩
    table (√3) r r ∈ Fine.localPolytope ∧
    selected (√3) r r = Circuit.ideal ∧ selected (√3) r r ∉ Fine.localPolytope := by
  dsimp only
  rw [selected_eq _ _ _ (by norm_num) (by norm_num), ← ideal_eq]
  refine ⟨?_, rfl, ?_⟩
  · rw [local_iff, revival]
    have hs : √2 ≤ 3 / 2 := sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    norm_num
    linarith
  · rw [show ports (√3) = Circuit.ideal from ideal_eq, Circuit.ideal_eq]
    exact Fine.bragg_nonlocal

/-- Either sign of the interaction is allowed. A fixed 98% lower
bound on each survival suffices for the stated uniform win floor. -/
theorem strong_win (h : 10 ≤ |B|) (hp : 98 / 100 ≤ p.val) (hq : 98 / 100 ≤ q.val) :
    81 / 100 ≤ CHSH.Settings.uniform.game (table B p q) := by
  have hs : (7 : ℝ) / 5 ≤ √2 := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hv := visibility_bound h
  have ht : 2 * (7 / 5) * (98 / 100) * (98 / 100) * (99 / 100) ≤
      2 * √2 * p.val * q.val * visibility B := by gcongr
  have hd := mul_nonneg (sub_nonneg.mpr p.property.2) (sub_nonneg.mpr q.property.2)
  rw [CHSH.Settings.uniform_game (valid B p q), score]
  norm_num
  linarith

/-- Both atoms survive with probability 98% independently. -/
def efficiency : Set.Icc (0 : ℝ) 1 := ⟨98 / 100, by constructor <;> norm_num⟩

/-- A finite interaction, nonzero double excitation and imperfect survival. -/
def demo : Fine.Table := table (√120) efficiency efficiency

theorem demo_valid : Fine.Valid demo := valid _ _ _

theorem demo_win : 81 / 100 ≤ CHSH.Settings.uniform.game demo := by
  apply strong_win _ _ _ _ le_rfl le_rfl
  rw [abs_of_nonneg (by positivity)]
  exact (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)

end
end PhyslibColdAtoms.Rydberg
