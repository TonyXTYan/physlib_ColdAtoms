/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Constructions.UnitInterval
import PhyslibColdAtoms.Scattering.MeasuredTime
import PhyslibColdAtoms.Scattering.WindowBounds

/-!
# A fixed test for a random flight time

## Overview

Draw a fresh time from the same distribution on [1000,2000] for
each incident pair, independently of the phase settings. There is no
need to observe that time. Four setting combinations and nine outcomes
are averaged with the same weights. A single test with multiplier
0.01259 and 730 billion pairs suffices for a shared calibration on
each side. With four separate calibrations use multiplier 0.00874
and 1.34 trillion pairs. These counts use the full physical width.
If a fixed strip covers between 96% and 100% of the interval, 760
billion pairs suffice with shared calibration. A narrower strip needs
a proportionately tighter bound on the source shear.

## Key results

* `StripDesign.jitterLaw` averages the observed records over time.
* `StripDesign.jitter_scaled` allows a fixed physical width down to 96%.
* `StripDesign.jitter_tolerant` gives one test across this width range.
* `StripDesign.jitter_run` certifies the shared-calibration test.
* `StripDesign.jitter_separate` allows a different calibration per setting.
* `StripDesign.uniform_time_example` gives continuous distributions of
  both time and total momentum.

## Hypotheses

Independent identically distributed trials with independent fair
settings, a prespecified test and count, and a local hidden-variable
null. Under the alternative use the same law on [1000,2000] on each
trial, independent of the source and settings. Use one distinguishable
pair of unit masses, unit hard sphere, ℏ = 1 and a common correlated
relative input within 10⁻⁹ in L² of the shell. The fixed physical filters
are coherent, the source is supported in the box for the chosen width and square pulses
drive the full ladders without further interactions or emission. Detection
is independently 85% efficient and every incident pair counts. Serially
correlated clock drift is outside the model.
-/

namespace PhyslibColdAtoms.Scattering.StripDesign

open MeasureTheory Set BellLaw PhyslibQuantumMechanics.Bell
noncomputable section

/-- Interval of possible flight times. -/
abbrev InWindow := Icc (1000 : ℝ) 2000

variable (D : StripDesign) (hu : 0.96 ≤ D.share)
  (μ : Measure ↥InWindow) [IsProbabilityMeasure μ]
  (ν : Measure Space3) [IsProbabilityMeasure ν] (hs : ∀ᵐ s ∂ν, D.Allowed s)
  (hs' : ∀ᵐ s ∂ν, short.Allowed s)
  {g : SquareIntegrable} (hg : ‖g - shellInput‖ ≤ 1 / 1000000000)
  (a : KickSetting 0) (b : KickSetting (Real.pi / 2))
  (c : KickSetting (3 * Real.pi / 4)) (d : KickSetting (5 * Real.pi / 4))

omit [IsProbabilityMeasure μ] in
private lemma measurable_record (i j : Bool) (x y : Click) :
    AEStronglyMeasurable (fun t : ↥InWindow =>
      (D.independentLaw t.2 ν hs hg a b c d).cell i j x y) μ := by
  cases i <;> cases j
  · exact ((D.continuous_strip_table hg a c ν hs x y).comp
      continuous_subtype_val).aestronglyMeasurable
  · exact ((D.continuous_strip_table hg a d ν hs x y).comp
      continuous_subtype_val).aestronglyMeasurable
  · exact ((D.continuous_strip_table hg b c ν hs x y).comp
      continuous_subtype_val).aestronglyMeasurable
  · exact ((D.continuous_strip_table hg b d ν hs x y).comp
      continuous_subtype_val).aestronglyMeasurable

/-- The conditional laws for all four settings share the same random
time distribution. Average every record, including double misses. -/
def jitterLaw : BellLaw :=
  mixture μ (fun t => D.independentLaw t.2 ν hs hg a b c d)
    (measurable_record D μ ν hs hg a b c d)

variable (L : BellLaw) (hl : L.IsLocal)

include hl hu in
/-- The number of trials need only increase in inverse proportion to
the coverage of the strip. The time distribution can be unknown. -/
theorem jitter_scaled (p q : KickSetting 0) {n : ℕ} (hn : 729500000000 ≤ n * D.share) :
    let Q := D.jitterLaw μ ν hs hg (p.scan 0) (p.scan (Real.pi / 2))
      (q.scan (3 * Real.pi / 4)) (q.scan (5 * Real.pi / 4))
    2 + 0.000000010458 * D.share < Q.chsh ∧
    L.ControlsErrors Q (productReject 0.01259 n) := by
  apply D.shared_test _ L hl hn
  exact mixture_bounds _ _ _ (by norm_num) (by norm_num)
    (ae_of_all _ fun t => D.window_scores hu t.2 ν hs hg p q)

include hl hu in
/-- Fixed count and excess bound even when both the flight time law
and the fixed physical width are unknown within their respective limits. -/
theorem jitter_tolerant (p q : KickSetting 0) :
    let Q := D.jitterLaw μ ν hs hg (p.scan 0) (p.scan (Real.pi / 2))
      (q.scan (3 * Real.pi / 4)) (q.scan (5 * Real.pi / 4))
    2 + 0.000000010039 < Q.chsh ∧
    L.ControlsErrors Q (productReject 0.01259 760000000000) := by
  obtain ⟨he, h⟩ := D.jitter_scaled hu μ ν hs hg L hl p q (n := 760000000000)
    (by push_cast; linarith only [hu])
  exact ⟨lt_trans (by linarith only [hu]) he, h⟩

include hl hu in
/-- Inverse-width count rule for four separate calibrations. -/
theorem jitter_scaled_separate {n : ℕ} (hn : 1340000000000 ≤ n * D.share) :
    let Q := D.jitterLaw μ ν hs hg a b c d
    2 + 0.000000008205 * D.share < Q.chsh ∧
    L.ControlsErrors Q (productReject 0.00874 n) := by
  apply D.independent_test _ L hl hn
  exact mixture_bounds _ _ _ (by norm_num) (by norm_num)
    (ae_of_all _ fun t => D.separate_scores hu t.2 ν hs hg a b c d)

include hl in
/-- Full width with a common calibration and an unobserved time
drawn independently on each pair. -/
theorem jitter_run (p q : KickSetting 0) :
    let Q := short.jitterLaw μ ν hs' hg (p.scan 0) (p.scan (Real.pi / 2))
      (q.scan (3 * Real.pi / 4)) (q.scan (5 * Real.pi / 4))
    2 + 0.000000010458 < Q.chsh ∧
    L.ControlsErrors Q (productReject 0.01259 730000000000) := by
  simpa only [short_share, mul_one] using
    short.jitter_scaled (by norm_num [short_share]) μ ν hs' hg L hl p q
      (n := 730000000000) (by norm_num [short_share])

include hl in
/-- The same time uncertainty permits four separate calibrations. -/
theorem jitter_separate :
    let Q := short.jitterLaw μ ν hs' hg a b c d
    2 + 0.000000008205 < Q.chsh ∧
    L.ControlsErrors Q (productReject 0.00874 1340000000000) := by
  simpa only [short_share, mul_one] using
    short.jitter_scaled_separate (by norm_num [short_share]) μ ν hs' hg a b c d L hl
      (n := 1340000000000) (by norm_num [short_share])

/-- A linear map carrying the unit interval to the allowed flight interval. -/
def stretch (u : unitInterval) : ↥InWindow :=
  ⟨1000 + 1000 * (u : ℝ), by
    constructor
    · linarith only [u.2.1]
    · linarith only [u.2.2]⟩

/-- Uniform flight time from 1000 to 2000. -/
def uniformTime : Measure ↥InWindow := Measure.map stretch volume

/-- Stretching the uniform measure on the unit interval preserves its total mass. -/
instance : IsProbabilityMeasure uniformTime := by
  have h : Continuous stretch := by unfold stretch; fun_prop
  exact (Measure.isProbabilityMeasure_map_iff h.aemeasurable).2 inferInstance

include hl in
/-- Both the time and all three directions of the total momentum can
be random, with the same guarantee as for a fixed unknown time. -/
theorem uniform_time_example :
    let Q := short.jitterLaw uniformTime short.source short.source_allowed
      (g := shellInput) (by norm_num) (.nominal 0) (.nominal (Real.pi / 2))
      (.nominal (3 * Real.pi / 4)) (.nominal (5 * Real.pi / 4))
    2 + 0.000000010458 < Q.chsh ∧
    L.ControlsErrors Q (productReject 0.01259 730000000000) := by
  simpa only [KickSetting.nominal_scan] using
    jitter_run uniformTime _ short.source_allowed (g := shellInput) (by norm_num)
      L hl (.nominal 0) (.nominal 0)

end
end PhyslibColdAtoms.Scattering.StripDesign
