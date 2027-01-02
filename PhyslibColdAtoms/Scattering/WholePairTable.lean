/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.HardSphereBell

/-!
# Keeping pairs outside the momentum windows in the Bell test

## Overview

Each side first asks whether the atom lies in its two windows, without
resolving which of them. Suppose the two answers always agree. Inside the
windows the splitters mix the two branches and each detector has efficiency
85%. Outside, both sides report no click. A missed atom scores `+1` in
either case. Thus the outcome table has nine entries and uses every pair.

## Key results

* `pairedClicks_law` gives positive or zero probabilities with sum one.
* `pairedClicks_marginals` shows that neither single-atom distribution
  depends on the other setting.
* `pairedClicks_bellS` shows exactly how the fraction inside the windows
  scales the excess of the CHSH value over two.

## Hypotheses

The fraction is independent of the settings. The two losses inside are
independent of one another and of the outcomes. The packet results require
a positive weight in the two branches and use ideal balanced splitters.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell
  PhyslibQuantumMechanics.Bragg

/-- The joint click law when both windows pass with probability `p` and
otherwise neither passes. `P` is the two-port law before detector loss. -/
noncomputable def pairedClicks (p : ℝ) (P : Fin 2 → Fin 2 → ℝ) (i j : Click) : ℝ :=
  p * lossyProb (17 / 20) (17 / 20) P i j +
    (1 - p) * (if i = none ∧ j = none then 1 else 0)

/-- Both an atom outside its windows and a detector miss score `+1`. -/
noncomputable def clickProduct (Q : Click → Click → ℝ) : ℝ :=
  ∑ i, ∑ j, value 1 i * value 1 j * Q i j

/-- A recorded double miss contributes one to the correlation. -/
lemma clickProduct_pairedClicks (p : ℝ) (P : Fin 2 → Fin 2 → ℝ) :
    clickProduct (pairedClicks p P) = p * trialCorr (17 / 20) (17 / 20) 1 P + (1 - p) := by
  simp only [clickProduct, pairedClicks, trialCorr, Fintype.sum_option, Fin.sum_univ_two,
    value, reduceCtorEq, and_false, false_and, and_self,
    ite_true, ite_false]
  ring

/-- The excess of the four-setting score over two is multiplied by `p`. -/
theorem pairedClicks_bellS (p : ℝ) (P : ℝ → ℝ → Fin 2 → Fin 2 → ℝ) (a₀ a₁ b₀ b₁ : ℝ) :
    bellS (fun a b => clickProduct (pairedClicks p (P a b))) a₀ a₁ b₀ b₁ =
      2 + p * (bellS (fun a b => trialCorr (17 / 20) (17 / 20) 1 (P a b)) a₀ a₁ b₀ b₁ - 2) := by
  simp only [bellS, clickProduct_pairedClicks]
  ring

private lemma pairedClicks_nonneg {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {P : Fin 2 → Fin 2 → ℝ} (hP : ∀ i j, 0 ≤ P i j) (i j : Click) :
    0 ≤ pairedClicks p P i j := by
  have hl : 0 ≤ lossyProb (17 / 20) (17 / 20) P i j := by
    cases i <;> cases j <;> simp only [lossyProb] <;>
      apply mul_nonneg (by norm_num) <;> repeat' apply Finset.sum_nonneg; intro _ _
    all_goals apply hP
  exact add_nonneg (mul_nonneg hp.1 hl)
    (mul_nonneg (sub_nonneg.mpr hp.2) (by split <;> norm_num))

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {u w : X → ℂ}

/-- The full law for two packet branches and the pairs outside the windows.
No settings or outcomes are dropped from the normalisation. -/
theorem pairedClicks_law {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hu : MemLp u 2 ν) (hw : MemLp w 2 ν) (h : 0 < branchWeight ν u w) (a b : ℝ) :
    let Q := pairedClicks p (packetTable ν (fun _ => splitter a) (fun _ => splitter b) u w)
    (∀ i j, 0 ≤ Q i j) ∧ ∑ i, ∑ j, Q i j = 1 := by
  refine ⟨pairedClicks_nonneg hp (fun i j => div_nonneg
    (integral_nonneg fun _ => Complex.normSq_nonneg _) h.le), ?_⟩
  simp only [pairedClicks, Finset.sum_add_distrib, ← Finset.mul_sum, lossyProb_sum]
  simp only [Fintype.sum_option, Fin.sum_univ_two, packetTable_splitter hu hw h]
  norm_num
  ring

/-- Each port occurs with probability `17p/40` on its own side. -/
noncomputable def pairedSingle (p : ℝ) : Click → ℝ
  | none => 1 - 17 * p / 20
  | some _ => 17 * p / 40

/-- Both single-atom laws are independent of both phases, including the
probability of no click. -/
theorem pairedClicks_marginals (p : ℝ) (hu : MemLp u 2 ν) (hw : MemLp w 2 ν)
    (h : 0 < branchWeight ν u w) (a b : ℝ) (i : Click) :
    let Q := pairedClicks p (packetTable ν (fun _ => splitter a) (fun _ => splitter b) u w)
    (∑ j, Q i j) = pairedSingle p i ∧ (∑ j, Q j i) = pairedSingle p i := by
  match i with
  | none | some 0 | some 1 =>
    constructor <;> simp [Fintype.sum_option, Fin.sum_univ_two, pairedClicks, pairedSingle,
      lossyProb, packetTable_splitter hu hw h] <;> ring

end PhyslibColdAtoms.Scattering
