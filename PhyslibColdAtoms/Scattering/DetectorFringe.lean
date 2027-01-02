/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.ObservedFringe

/-!
# Phase dependence of all nine recorded outcomes

## Overview

Knowing the full table at one reference phase pair and the observed
correlation at three phase pairs suffices to reconstruct the table
throughout the scan. The four double detections change by one quarter
of the correlation change, with opposite signs on unlike ports. Each
of the other five cells is constant.

## Key results

* `KickSelection.block_cell_change` gives the change before normalisation.
* `KickSelection.mixed_cell_change` gives it for the whole source.
  `KickSelection.mixed_cell_from` permits any reference angles.
* `KickSelection.mixed_miss_constant` keeps every cell containing a miss
  fixed, including the contributions from one-sided admissions.

## Hypotheses

The source, filters, drive and phase error on each arm stay fixed.
The two detectors are independent and 85% efficient. A miss scores
+1 in the correlation. Its zero coefficient in the change of a cell
expresses its lack of phase dependence.
-/

namespace PhyslibColdAtoms.Scattering.KickSelection

open MeasureTheory PhyslibQuantumMechanics.Bragg PhyslibQuantumMechanics.Bell
noncomputable section

private lemma cell_change (p q : CertifiedPulse 0) (u w : ℂ) (a b : ℝ) (i j : Click) :
    kickClicks (p.scan a) (q.scan b) u w i j - kickClicks p q u w i j =
      value 0 i * value 0 j / 4 *
        (clickProduct (kickClicks (p.scan a) (q.scan b) u w) -
         clickProduct (kickClicks p q u w)) := by
  rw [clickProduct_kickClicks, clickProduct_kickClicks]
  fin_cases i <;> fin_cases j <;>
    simp [kickClicks, lossyProb, Fin.sum_univ_two, BraggPair.outcome, value,
      BraggPair.singleScore_scan] <;> ring

variable (S : KickSelection) (s : Space3) (p q : KickSetting 0) (x : SquareIntegrable)

/-- Changes of the four double-detection weights form a signed square.
The other five raw weights are independent of the phases. -/
theorem block_cell_change (W : Set Space3) (a b : ℝ) (i j : Click) :
    S.block s W (p.scan a) (q.scan b) x i j - S.block s W p q x i j =
      value 0 i * value 0 j / 4 *
        (clickProduct (S.block s W (p.scan a) (q.scan b) x) -
         clickProduct (S.block s W p q x)) := by
  rw [block_product, block_product,
    ← integral_sub (S.integrable_productAt s W _ _ x) (S.integrable_productAt s W _ _ x),
    ← integral_const_mul, block, block,
    ← integral_sub (S.integrable_block s W _ _ x i j) (S.integrable_block s W _ _ x i j)]
  simp only [pulse_scan, cell_change, productAt]

private lemma solo_cell (a : ℝ) (i : Click) :
    S.single s (p.scan a) x i = S.single s p x i := by
  have h (j : Click) := S.block_cell_change s p (.nominal 0) x (S.solo s) a 0 i j
  simp only [KickSetting.nominal_scan] at h
  unfold single
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  simp only [h, Fintype.sum_option, Fin.sum_univ_two, value]
  ring

private lemma sector_cell (h : S.Overlap s) (a b : ℝ) (i j : Click) :
    S.boostTable s x (p.scan a) (q.scan b) i j - S.boostTable s x p q i j =
      value 0 i * value 0 j / 4 *
        (clickProduct (S.boostTable s x (p.scan a) (q.scan b)) -
         clickProduct (S.boostTable s x p q)) := by
  rw [S.boost_product s x _ _ h, S.boost_product s x _ _ h]
  have hb := S.block_cell_change s p q x (S.joint s) a b i j
  rw [sub_eq_iff_eq_add] at hb
  simp only [boostTable, solo_cell, hb]
  ring

variable (ν : Measure Space3) [IsProbabilityMeasure ν]
  (ho : ∀ᵐ s ∂ν, S.Overlap s) (hx : 0 < ‖x‖ ^ 2)
include ho hx

/-- The full table at the reference setting and one observed harmonic
determine every cell on the scan. The reference pulses include the
same calibration errors as the scanned pulses. -/
theorem mixed_cell_change (a b : ℝ) (i j : Click) :
    S.mixedTable x (p.scan a) (q.scan b) ν i j - S.mixedTable x p q ν i j =
      value 0 i * value 0 j / 4 *
        (S.observed p q x ν a b - S.observed p q x ν 0 0) := by
  rw [observed, observed, p.scan_zero, q.scan_zero, S.mixed_product x _ _ ν ho hx,
    S.mixed_product x _ _ ν ho hx,
    ← integral_sub (S.integrable_physicalProduct x _ _ ν ho hx)
      (S.integrable_physicalProduct x _ _ ν ho hx), ← integral_const_mul,
    mixedTable, mixedTable,
    ← integral_sub (S.integrable_boostTable x _ _ ν ho hx i j)
      (S.integrable_boostTable x _ _ ν ho hx i j)]
  exact integral_congr_ae (ho.mono fun s h => S.sector_cell s p q x h a b i j)

/-- Any one of the preset tables may serve as the reference table.
No additional reference measurement at zero phase is needed. -/
theorem mixed_cell_from (a b a₀ b₀ : ℝ) (i j : Click) :
    S.mixedTable x (p.scan a) (q.scan b) ν i j =
      S.mixedTable x (p.scan a₀) (q.scan b₀) ν i j +
      value 0 i * value 0 j / 4 * (S.observed p q x ν a b - S.observed p q x ν a₀ b₀) := by
  linear_combination S.mixed_cell_change p q x ν ho hx a b i j -
    S.mixed_cell_change p q x ν ho hx a₀ b₀ i j

/-- A miss on either side gives a phase-independent cell in the
recorded table, including when both stations record a miss. -/
theorem mixed_miss_constant (a b : ℝ) (i j : Click) (hm : i = none ∨ j = none) :
    S.mixedTable x (p.scan a) (q.scan b) ν i j = S.mixedTable x p q ν i j := by
  rw [← sub_eq_zero, S.mixed_cell_change p q x ν ho hx]
  rcases hm with rfl | rfl <;> simp [value]

end
end PhyslibColdAtoms.Scattering.KickSelection
