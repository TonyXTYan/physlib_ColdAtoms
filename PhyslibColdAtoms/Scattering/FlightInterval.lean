/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.ShortRun

/-!
# One fixed filter and test for a range of flight times

## Overview

With a single strip filling the detuning interval, changing the time t
changes its phase half-width t/320000. The filter in momentum space,
the permitted total momentum box, the four phases, the bet and the
number of pairs can all stay fixed. At every time between 7500 and
10000, 800 billion incident pairs suffice. The CHSH excess remains
above 10⁻⁸.

## Key results

* `StripDesign.full_selection` identifies the same laboratory filter
  at every full-coverage design.
* `StripDesign.full_allowed` keeps the source restriction unchanged.
* `StripDesign.interval_run` uses the same observed filter, test and
  source condition for every fixed time in the interval.

## Hypotheses

One fixed time throughout a run, possibly unknown. Time variation
between trials is outside this result. Use the common relative shell within 10⁻⁹
in L², unit masses and hard sphere, ℏ = 1, fixed coherent filters and
the fixed momentum kick with a common calibration per arm.
Square pulses on the full ladders, no further interaction or emission,
independent 85% detection and no postselection. Fix the test and count
before collecting independent identically distributed records with
uniform independent settings under either hypothesis.
-/

namespace PhyslibColdAtoms.Scattering.StripDesign

open MeasureTheory Set BellLaw
noncomputable section

variable (D : StripDesign)

/-- A single strip filling the detuning interval has the same physical
labels whatever phase width and flight time realise it. -/
theorem full_selection (h : D.share = 1) : D.selection = short.selection := by
  obtain ⟨hr, ht⟩ := D.share_eq_iff.mp h
  have hw := D.positive
  have ha : 2 * D.width / D.time = 1 / 160000 := by
    rw [ht]
    field_simp
    ring
  have hb : 2 * short.width / short.time = 1 / 160000 := by norm_num [short]
  rw [selection, selection, KickSelection.mk.injEq]
  simp [turns, hr, show short.radius = 0 by rfl, strip, ha, hb]

/-- Full coverage also fixes the source tolerance without a rescaling
of the total momentum. -/
theorem full_allowed (h : D.share = 1) {s : Space3} :
    D.Allowed s ↔ short.Allowed s := by
  rw [allowed_iff_total, allowed_iff_total, D.tolerance_eq_iff.mpr (D.share_eq_iff.mp h),
    short_geometry.2.1]

/-- Single full-width strip at a time in the robustness interval. -/
def atTime (t : ℝ) (ht : t ∈ Icc 7500 10000) : StripDesign where
  time := t
  width := t / 320000
  radius := 0
  positive := by linarith only [ht.1]
  narrow := by linarith only [ht.2]
  fits := by simp

/-- Every time in the interval has full coverage. -/
lemma atTime_share (t : ℝ) (ht : t ∈ Icc 7500 10000) : (atTime t ht).share = 1 := by
  rw [share_eq_iff]
  simp [atTime]
  ring

private lemma cost_le {h a : ℝ} (ha : 0 < a) (hl : a ≤ h) :
    flightCost h 1 ≤ flightCost a 1 := by
  unfold flightCost
  gcongr

private lemma interval_bounds (hu : D.share = 1) (ht : D.time ∈ Icc 7500 10000) :
    flightCost D.width D.share ≤ 0.000008 ∧
    0.0717 ≤ D.shortMargin ∧ D.shortDefect ≤ 0.000258 := by
  have he := (D.share_eq_iff.mp hu).2
  have hl : 0.0234375 ≤ D.width := by linarith only [ht.1, he]
  have hh : D.width ≤ 0.03125 := by linarith only [ht.2, he]
  have hc : flightCost D.width 1 ≤ 0.0000078 :=
    (cost_le (by norm_num) hl).trans (by norm_num [flightCost])
  have hw := pow_le_pow_left₀ D.positive.le hh 2
  unfold shortMargin shortDefect
  rw [hu]
  refine ⟨hc.trans (by norm_num), ?_, ?_⟩
  · rcases le_total D.width 0.028125 with ha | ha
    · linarith only [hc, pow_le_pow_left₀ D.positive.le ha 2]
    · have hc' : flightCost D.width 1 ≤ 0.0000046 :=
        (cost_le (by norm_num) ha).trans (by norm_num [flightCost])
      linarith only [hw, hc']
  · rw [div_le_iff₀ (by norm_num)]
    linarith only [hc, hh, hw]

variable (ν : Measure Space3) [IsProbabilityMeasure ν] (p q : KickSetting 0)
  (hs : ∀ᵐ s ∂ν, short.Allowed s) {g : SquareIntegrable}
  (hg : ‖g - shellInput‖ ≤ 1 / 1000000000)

/-- The detector law with the physical filters fixed at the optimum
and the incident state measured at the given time. -/
def timedLaw (t : ℝ) (ht : t ∈ Icc 7500 10000) : BellLaw :=
  short.selection.mixedBellLaw (sphereMeasurement t g) ν
    (p.scan 0) (p.scan (Real.pi / 2)) (q.scan (3 * Real.pi / 4)) (q.scan (5 * Real.pi / 4))
    (hs.mono fun _ h => short.overlap h) ((atTime t ht).full_weight hg).1

/-- The fixed filter and the equivalent time-dependent description
produce the same law of all nine detector cells. -/
lemma timed_eq (t : ℝ) (ht : t ∈ Icc 7500 10000)
    (hs' : ∀ᵐ s ∂ν, (atTime t ht).Allowed s) :
    timedLaw ν p q hs hg t ht = (atTime t ht).presetLaw ν p q hs' hg := by
  unfold timedLaw presetLaw observedLaw
  simp only [full_selection _ (atTime_share t ht)]
  rfl

/-- A single preselected test for any fixed time in the entire interval.
No phase setting, bet or filter uses the value of the time. -/
theorem interval_run (L : BellLaw) (hl : L.IsLocal) {t : ℝ} (ht : t ∈ Icc 7500 10000) :
    let Q := timedLaw ν p q hs hg t ht
    0.00000013975 ≤ short.jointFraction ν (sphereMeasurement t g) ∧
    2 + 1 / 10 ^ 8 < Q.chsh ∧
    L.ControlsErrors Q (productReject 0.01205 800000000000) := by
  let A := atTime t ht
  have hu : A.share = 1 := atTime_share t ht
  have hs' : ∀ᵐ s ∂ν, A.Allowed s := hs.mono fun _ h => (A.full_allowed hu).mpr h
  obtain ⟨he, hm, hd⟩ := A.interval_bounds hu ht
  have hz : 0 ≤ A.shortMargin := le_trans (by norm_num) hm
  have hf : A.shortFloor = 0.00000013975 := by rw [shortFloor, hu]; norm_num
  rw [timed_eq ν p q hs hg t ht hs']
  refine ⟨?_, lt_of_lt_of_le ?_ (A.short_bell ν p q hs' hg he hz),
    A.short_test_of_bounds ν p q hs' hg L hl he (by norm_num) hm
      (by norm_num : (0 : ℝ) ≤ 0.3712) (by linarith only [hd])
      (by norm_num) (by norm_num) (by norm_num) ?_⟩
  · have hj := A.short_joint ν hs' hg he
    rw [hf, jointFraction, A.full_selection hu] at hj
    exact hj
  · rw [shortExcess, hf]
    linarith only [hm]
  · rw [hf]
    norm_num

end
end PhyslibColdAtoms.Scattering.StripDesign
