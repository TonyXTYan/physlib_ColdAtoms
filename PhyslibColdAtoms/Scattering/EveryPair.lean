/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.LocalAcceptance
import PhyslibColdAtoms.Scattering.TransverseSettling
import PhyslibColdAtoms.Scattering.WholePairTable

/-!
# A hard-sphere Bell violation with every incident pair counted

## Overview

At a known total momentum each station can tell locally whether the
relative momentum lies in the two transverse balls. The answers always
agree. Inside, each splitter mixes the two modes coherently. Outside, both
stations report a miss and score `+1`. The outside pairs contribute exactly
two to CHSH on their own, so the excess above two for all pairs is the
excess inside times the probability of being inside.

## Key results

* `TwoMasses.throughBoth_eq` derives that probability from the momentum
  density of the entire state. `TwoMasses.throughNeither_eq` accounts for
  the complement.
* `TwoMasses.everyPair_law` gives a normalised nine-outcome table.
* `TwoMasses.everyPair_by_88` gives `S > 2.00002347` for every model time
  from 88 onwards with all pairs retained.

## Hypotheses

One distinguishable pair per trial at fixed, known total momentum. The
incident relative state is within `1/2000` in absolute L² norm of the
already correlated shell beam. The hard sphere has unit radius and the
kinetic coefficient is one. Each local filter checks only membership of
the union of the balls, independent of the settings. Ideal splitters couple
reflected modes. The detectors have independent 85% efficiencies. These
are expectations, without a finite-sample or source-rate claim.
-/

namespace PhyslibColdAtoms.Scattering.TwoMasses

open MeasureTheory PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell
  PhyslibQuantumMechanics.Bragg

variable (M : TwoMasses) (P : Space3)

/-- Fraction of the full momentum weight admitted by both local filters. -/
noncomputable def throughBoth (x : SquareIntegrable) : ℝ :=
  (∫ k in {k | M.acceptA P (M.split (P, k)).1 ∧ M.acceptB P (M.split (P, k)).2},
    ‖x k‖ ^ 2) / ‖x‖ ^ 2

/-- Disjointness and reflection identify the two local tests with the
sum of the two branch weights. -/
theorem throughBoth_eq (x : SquareIntegrable) :
    M.throughBoth P x =
      branchWeight (volume.restrict transverseRegion) x (fun k => x (swapTransverse k)) /
        ‖x‖ ^ 2 := by
  rw [throughBoth, branchWeight_union swapTransverse measurableSet_transverseRegion
    transverseRegion_disjoint]
  simp only [M.acceptA_split, M.acceptB_split, and_self, Set.ofPred_mem_eq, transverseWindows]

/-- Rejection by both stations exhausts the remaining probability. -/
theorem throughNeither_eq {x : SquareIntegrable} (hx : 0 < ‖x‖ ^ 2) :
    (∫ k in {k | ¬ M.acceptA P (M.split (P, k)).1 ∧ ¬ M.acceptB P (M.split (P, k)).2},
      ‖x k‖ ^ 2) / ‖x‖ ^ 2 = 1 - M.throughBoth P x := by
  have hi : Integrable (fun k => ‖x k‖ ^ 2) := (Lp.memLp x).integrable_norm_pow two_ne_zero
  have he := integral_add_compl measurableSet_transverseWindows hi
  rw [← norm_sq_eq_integral] at he
  simp only [throughBoth, M.acceptA_split, M.acceptB_split, and_self, Set.ofPred_mem_eq]
  rw [eq_sub_iff_add_eq, ← add_div, add_comm]
  exact (div_eq_one_iff_eq hx.ne').mpr he

/-- A positive two-branch weight gives a genuine probability on the full state. -/
theorem throughBoth_bounds {x : SquareIntegrable}
    (h : 0 < branchWeight (volume.restrict transverseRegion) x (fun k => x (swapTransverse k))) :
    0 < ‖x‖ ^ 2 ∧ M.throughBoth P x ∈ Set.Icc (0 : ℝ) 1 := by
  have hi : Integrable (fun k => ‖x k‖ ^ 2) := (Lp.memLp x).integrable_norm_pow two_ne_zero
  have hle : branchWeight (volume.restrict transverseRegion) x
      (fun k => x (swapTransverse k)) ≤ ‖x‖ ^ 2 := by
    rw [branchWeight_union swapTransverse measurableSet_transverseRegion
      transverseRegion_disjoint, norm_sq_eq_integral]
    exact setIntegral_le_integral hi (ae_of_all _ fun k => sq_nonneg _)
  have hx := h.trans_le hle
  rw [M.throughBoth_eq]
  exact ⟨hx, div_nonneg h.le hx.le, (div_le_one hx).mpr hle⟩

/-- The outcomes of every incident pair, including the double misses. -/
noncomputable def everyPairTable (x : SquareIntegrable) (a b : ℝ) : Click → Click → ℝ :=
  pairedClicks (M.throughBoth P x) (packetTable (volume.restrict transverseRegion)
    (fun _ => splitter a) (fun _ => splitter b) x (fun k => x (swapTransverse k)))

/-- Nonnegative probabilities of total mass one at each pair of settings. -/
theorem everyPair_law {x : SquareIntegrable}
    (h : 0 < branchWeight (volume.restrict transverseRegion) x (fun k => x (swapTransverse k)))
    (a b : ℝ) :
    (∀ i j, 0 ≤ M.everyPairTable P x a b i j) ∧ ∑ i, ∑ j, M.everyPairTable P x a b i j = 1 :=
  pairedClicks_law (M.throughBoth_bounds P h).2 ((Lp.memLp x).restrict _)
    (((Lp.memLp x).comp_measurePreserving swapTransverse.measurePreserving).restrict _) h a b

/-- CHSH at phases `0, π/2` and `3π/4, 5π/4`, scoring every pair. -/
noncomputable def everyPairS (x : SquareIntegrable) : ℝ :=
  bellS (fun a b => clickProduct (M.everyPairTable P x a b))
    0 (Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4)

/-- Keeping the pairs outside the windows dilutes the excess above two. -/
theorem everyPairS_eq (x : SquareIntegrable) :
    M.everyPairS P x = 2 + M.throughBoth P x *
      (selectedTrialS transverseRegion swapTransverse x - 2) := by
  simp only [everyPairS, everyPairTable, pairedClicks_bellS, selectedTrialS, packetTrialS, zero_add]

/-- The full law is normalised and violates CHSH even with all outside
pairs counted. The margin is greater than `0.054 / 2300`. -/
theorem everyPair_by_88 {t : ℝ} (ht : 88 ≤ t) {g : SquareIntegrable}
    (hg : ‖g - shellInput‖ ≤ 1 / 2000) :
    let x := sphereMeasurement t g
    (∀ a b, (∀ i j, 0 ≤ M.everyPairTable P x a b i j) ∧
      ∑ i, ∑ j, M.everyPairTable P x a b i j = 1) ∧
    1 / 2300 ≤ M.throughBoth P x ∧ 2.00002347 < M.everyPairS P x := by
  let x := sphereMeasurement t g
  obtain ⟨h, hf, hs⟩ := transverse_by_88 ht hg
  have hx := (M.throughBoth_bounds P h).1
  have hp : 1 / 2300 ≤ M.throughBoth P x := by
    rw [M.throughBoth_eq, le_div_iff₀ hx]
    convert hf using 1
    ring
  refine ⟨M.everyPair_law P h, hp, ?_⟩
  rw [M.everyPairS_eq]
  have hδ : 0.054 < selectedTrialS transverseRegion swapTransverse x - 2 := by
    linarith only [hs]
  have hpos : 0 < M.throughBoth P x := lt_of_lt_of_le (by norm_num) hp
  linarith only [hp, mul_lt_mul_of_pos_left hδ hpos]

end PhyslibColdAtoms.Scattering.TwoMasses
