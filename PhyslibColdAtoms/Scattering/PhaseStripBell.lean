/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.EveryBraggPair
import PhyslibColdAtoms.Scattering.PhaseStripWeight

/-!
# All-pair Bell score with 901 momentum strips

## Overview

At the fixed flight time 10⁹, use all 901 strips of the first input
and their translates by the same kick. A single drive and phase apply
across every strip at each setting. Only the kinetic frequencies vary
with momentum. Sum the nine outcome weights over the full selection,
add the rejected pairs to the double miss and divide by the weight of
the entire packet.

## Key results

* `phaseStrip_frequencies` identifies the physical kinetic energies
  in both ladders at every admitted label and every integer rung.
* `phaseStrip_marginals` shows that changing one pulse leaves the
  remote distribution unchanged, including the probability of a miss.
* `everyPhaseStripPair` gives the normalised law and the strict
  all-pair bound S > 2 + 1.9 × 10⁻¹¹ for calibrated pulses.
* `nominalPhaseStripPair` instantiates the bound at the nominal settings.

## Hypotheses

One distinguishable pair per trial, total momentum zero, both masses one,
ℏ = 1 and unit hard sphere. The incoming shell already has correlations.
Absolute L² preparation error is at most 10⁻⁹. Coherent local filters
precede the independent settings. After the flight the two stationary
effective lattices act independently for 1600π model time units with no
further interaction or spontaneous emission. Detection is independently
85% efficient on each side. Only a detected atom on rung one scores −1.
The bound concerns the expectation at one flight time.
-/

namespace PhyslibColdAtoms.Scattering

open PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Bragg

/-- All 901 strips obey the same calibration limit. The filter is
independent of the choice of pulse on either side. -/
noncomputable def KickSelection.strips : KickSelection where
  labels := phaseWindow
  measurable := measurableSet_phaseWindow
  subset := phaseWindow_subset
  detuning := fun hk => (phaseWindow_detuning hk).le.trans (by norm_num)

open KickSelection

/-- On every strip the scaled frequencies are those of the two opposite
kicks with the average of the two input energies subtracted. -/
theorem phaseStrip_frequencies {θ : ℝ} (p : KickSetting θ) {k : Space3}
    (hk : k ∈ phaseWindow) (n : ℤ) :
    (strips.pulse p k).freq n =
      64 * (‖k + (n : ℝ) • kickQ‖ ^ 2 / 2 - (‖k‖ ^ 2 + ‖k + kickQ‖ ^ 2) / 4) ∧
    (strips.pulse p k).freq n =
      64 * (‖-k + (n : ℝ) • (-kickQ)‖ ^ 2 / 2 - (‖-k‖ ^ 2 + ‖-k + -kickQ‖ ^ 2) / 4) :=
  strips.frequencies p hk n

/-- Every input of the original window still experiences exactly the
same calibrated pulse after admitting the other 900 strips. -/
theorem phaseStrip_central {θ : ℝ} (p : KickSetting θ) {k : Space3} (hk : k ∈ kickWindow) :
    strips.pulse p k = p.pulse k := by
  have h : k ∈ phaseWindow := mem_phaseWindow.mpr
    ⟨0, by norm_num, by rwa [phaseStrip_zero]⟩
  exact strips.pulse_eq_of_mem central p h hk

/-- Each of the two recorded marginal distributions is independent of
the setting at the other station. This includes all missed detections. -/
theorem phaseStrip_marginals {α β α' β' : ℝ} (p : KickSetting α) (q : KickSetting β)
    (p' : KickSetting α') (q' : KickSetting β') (x : SquareIntegrable) (i j : Click) :
    (∑ l, strips.table p q x i l) = (∑ l, strips.table p q' x i l) ∧
    (∑ l, strips.table p q x l j) = (∑ l, strips.table p' q x l j) :=
  ⟨strips.table_left p q x q' i, strips.table_right p q x p' j⟩

variable (a : KickSetting 0) (b : KickSetting (Real.pi / 2))
  (c : KickSetting (3 * Real.pi / 4)) (d : KickSetting (5 * Real.pi / 4))

/-- At time 10⁹ every pair contributes to the detector law and CHSH.
The excess follows from the measured packet's weight and mismatch
bounds for all allowed preparations and calibrated settings. -/
theorem everyPhaseStripPair {g : SquareIntegrable}
    (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) :
    let x := sphereMeasurement 1000000000 g
    (∀ {α β : ℝ} (p : KickSetting α) (q : KickSetting β),
      (∀ i j, 0 ≤ strips.table p q x i j) ∧ ∑ i, ∑ j, strips.table p q x i j = 1) ∧
      2 + 19 / 10 ^ 12 < strips.chsh a b c d x := by
  let x := sphereMeasurement 1000000000 g
  obtain ⟨hx, hp, _⟩ := phaseWindow_admission hg
  obtain ⟨_, hd, _⟩ := phaseWindow_pair hg
  refine ⟨fun p q => strips.table_law p q x hx, ?_⟩
  apply lt_of_lt_of_le _ (strips.chsh_margin a b c d x hx (δ := 0.0001) hd)
  calc
    _ < 2 + (0.0698 - 2.555 * 0.0001) * (275 / 10 ^ 12 : ℝ) := by norm_num
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hp.le (by norm_num))

/-- The exact shell and the four nominal pulses meet the hypotheses. -/
theorem nominalPhaseStripPair :
    2 + 19 / 10 ^ 12 <
      strips.chsh (.nominal _) (.nominal _) (.nominal _) (.nominal _)
        (sphereMeasurement 1000000000 shellInput) :=
  (everyPhaseStripPair (.nominal _) (.nominal _) (.nominal _) (.nominal _)
    (g := shellInput) (by norm_num)).2

end PhyslibColdAtoms.Scattering
