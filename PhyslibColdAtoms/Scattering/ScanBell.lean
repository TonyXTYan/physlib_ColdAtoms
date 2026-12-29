/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.ScanContrast
import PhyslibColdAtoms.Scattering.ObservedFringe
import PhyslibColdAtoms.Scattering.MomentumSource

/-!
# Four preset phases on a source with momentum spread

## Overview

The exact phase dependence strengthens the all-pair guarantee at the
original four settings. There is no search over measured scores. At
time 10⁹ the 901-strip selection gives an excess above 1.78 × 10⁻¹¹
throughout the allowed momentum box, and above 2.34 × 10⁻¹¹ at rest.
The corresponding single-strip bounds hold throughout [10⁸,10⁹].

## Key results

* `KickSelection.mixed_scan_margin` works with any uniform bounds on
  joint admission, mismatch and one-sided admission.
* `KickSelection.central_scan_excess` and `KickSelection.strips_scan_excess`
  use the fraction of all pairs accepted on at least one side.
* `KickSelection.central_scan_bell` and `KickSelection.strips_scan_bell`
  compare the moving and stationary guarantees.
* `KickSelection.box_scan_bell` exhibits a source with positive variance
  in every direction and one fixed set of pulses.

## Hypotheses

One distinguishable pair, unit masses, unit sphere, ℏ = 1, a common
relative input within 10⁻⁹ in absolute L² norm of the correlated shell
and a setting-independent mixture in the box of `SmallBoost`. Fixed
filters, calibrated square pulses with the drive and phase error fixed
on each arm and independent 85% detection. No further interaction or
spontaneous emission during the pulses. No postselection.
-/

namespace PhyslibColdAtoms.Scattering.KickSelection

open MeasureTheory
noncomputable section

variable (S : KickSelection) (p q : KickSetting 0) (x : SquareIntegrable)
  (ν : Measure Space3) [IsProbabilityMeasure ν] {f δ ρ z τ : ℝ}

/-- Pass one common scan bound through the source average. -/
theorem mixed_scan_margin (ho : ∀ᵐ s ∂ν, S.Overlap s)
    (H : ∀ᵐ s ∂ν, S.Budget s x f δ ρ) (hτ : 0 < τ) (hz : 0 ≤ z)
    (hm : z + (1.734 + z) * ρ ≤
      0.08632 - 0.09195 * τ - (2.04355 + 0.09195 / (2 * τ)) * δ) :
    f ≤ S.fraction x ν ∧
    2 + z * S.fraction x ν ≤ S.mixedCHSH x ν (p.scan 0) (p.scan (Real.pi / 2))
      (q.scan (3 * Real.pi / 4)) (q.scan (5 * Real.pi / 4)) := by
  refine S.mixed_excess x ν _ _ _ _ ho H.exists.choose_spec.positive ?_
  filter_upwards [ho, H] with s hs h
  exact ⟨S.seen_fraction s x h, S.boost_scan_margin s x p q hs h hτ hz hm⟩

/-- At zero total momentum the one-sided weight vanishes exactly. -/
lemma singleWeight_zero : S.singleWeight 0 x = 0 := by
  simp [singleWeight, solo, pairedWeight]

/-- The fraction seen at rest is the original stationary admission fraction. -/
lemma seen_zero : S.seen 0 x = pairedWeight S.labels x := by
  rw [seen, singleWeight_zero, add_zero]
  have h : S.localLabels 0 = S.labels := by ext; simp [localLabels]
  simp [joint, h]

/-- At rest one may set the one-sided penalty to zero, even when the
available bound on the joint region was uniform across the whole box. -/
theorem rest_scan_margin (ho : S.Overlap 0) (H : S.Budget 0 x f δ ρ)
    (hτ : 0 < τ) (hz : 0 ≤ z)
    (hm : z ≤ 0.08632 - 0.09195 * τ - (2.04355 + 0.09195 / (2 * τ)) * δ) :
    f ≤ pairedWeight S.labels x / ‖x‖ ^ 2 ∧
    2 + z * (pairedWeight S.labels x / ‖x‖ ^ 2) ≤
      S.chsh (p.scan 0) (p.scan (Real.pi / 2))
        (q.scan (3 * Real.pi / 4)) (q.scan (5 * Real.pi / 4)) x := by
  have h : S.Budget 0 x f δ 0 := { H with single := by simp [singleWeight_zero] }
  rw [← seen_zero, ← boostCHSH_zero]
  exact ⟨S.seen_fraction 0 x H,
    S.boost_scan_margin 0 x p q ho h hτ hz (by simpa using hm)⟩

variable {t : ℝ} {g : SquareIntegrable}

/-- Central strip with a single pair of reference settings for all momenta. -/
theorem central_scan_excess (ht : 100000000 ≤ t) (hu : t ≤ 1000000000)
    (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) (hs : ∀ᵐ s ∂ν, SmallBoost s) :
    let y := sphereMeasurement t g
    (303 / 10 ^ 15 : ℝ) ≤ central.fraction y ν ∧
    2 + 0.0572 * central.fraction y ν ≤ central.mixedCHSH y ν (p.scan 0)
      (p.scan (Real.pi / 2)) (q.scan (3 * Real.pi / 4)) (q.scan (5 * Real.pi / 4)) :=
  central.mixed_scan_margin p q _ ν (hs.mono fun _ h => central_overlap h)
    (hs.mono fun _ h => central_budget h ht hu hg) (τ := 0.025)
    (by norm_num) (by norm_num) (by norm_num)

/-- The tighter mismatch budget on 901 strips allows a larger excess per seen pair. -/
theorem strips_scan_excess (hg : ‖g - shellInput‖ ≤ 1 / 1000000000)
    (hs : ∀ᵐ s ∂ν, SmallBoost s) :
    let y := sphereMeasurement 1000000000 g
    (276 / 10 ^ 12 : ℝ) ≤ strips.fraction y ν ∧
    2 + 0.0646 * strips.fraction y ν ≤ strips.mixedCHSH y ν (p.scan 0)
      (p.scan (Real.pi / 2)) (q.scan (3 * Real.pi / 4)) (q.scan (5 * Real.pi / 4)) :=
  strips.mixed_scan_margin p q _ ν (hs.mono fun _ h => strips_overlap h)
    (hs.mono fun _ h => strips_budget h hg) (τ := 0.007)
    (by norm_num) (by norm_num) (by norm_num)

private lemma still : SmallBoost 0 := by constructor <;> norm_num

/-- One strip at rest, with the admission bound used in the moving test. -/
theorem rest_central_excess (ht : 100000000 ≤ t) (hu : t ≤ 1000000000)
    (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) :
    let y := sphereMeasurement t g
    let f := pairedWeight central.labels y / ‖y‖ ^ 2
    (303 / 10 ^ 15 : ℝ) ≤ f ∧ 2 + 0.0791 * f ≤
      central.chsh (p.scan 0) (p.scan (Real.pi / 2))
        (q.scan (3 * Real.pi / 4)) (q.scan (5 * Real.pi / 4)) y :=
  central.rest_scan_margin p q _ (central_overlap still) (central_budget still ht hu hg)
    (τ := 0.025) (by norm_num) (by norm_num) (by norm_num)

/-- The stationary 901-strip score retains the entire jointly admitted excess. -/
theorem rest_strips_excess (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) :
    let y := sphereMeasurement 1000000000 g
    let f := pairedWeight strips.labels y / ‖y‖ ^ 2
    (276 / 10 ^ 12 : ℝ) ≤ f ∧ 2 + 0.0848 * f ≤
      strips.chsh (p.scan 0) (p.scan (Real.pi / 2))
        (q.scan (3 * Real.pi / 4)) (q.scan (5 * Real.pi / 4)) y :=
  strips.rest_scan_margin p q _ (strips_overlap still) (strips_budget still hg)
    (τ := 0.007) (by norm_num) (by norm_num) (by norm_num)

variable (hs : ∀ᵐ s ∂ν, SmallBoost s)
include hs

/-- Central strip at a fixed time in the flight interval, allowing motion
in the first inequality and assuming a stationary source in the second. -/
theorem central_scan_bell (ht : 100000000 ≤ t) (hu : t ≤ 1000000000)
    (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) :
    let y := sphereMeasurement t g
    2 + 173 / 10 ^ 16 < central.mixedCHSH y ν (p.scan 0) (p.scan (Real.pi / 2))
      (q.scan (3 * Real.pi / 4)) (q.scan (5 * Real.pi / 4)) ∧
    2 + 239 / 10 ^ 16 < central.chsh (p.scan 0) (p.scan (Real.pi / 2))
      (q.scan (3 * Real.pi / 4)) (q.scan (5 * Real.pi / 4)) y := by
  obtain ⟨h, h'⟩ := central_scan_excess p q ν ht hu hg hs
  obtain ⟨k, k'⟩ := rest_central_excess p q ht hu hg
  exact ⟨by linarith only [h, h'], by linarith only [k, k']⟩

/-- The 901-strip test at time 10⁹, with and without total-momentum spread. -/
theorem strips_scan_bell (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) :
    let y := sphereMeasurement 1000000000 g
    2 + 178 / 10 ^ 13 < strips.mixedCHSH y ν (p.scan 0) (p.scan (Real.pi / 2))
      (q.scan (3 * Real.pi / 4)) (q.scan (5 * Real.pi / 4)) ∧
    2 + 234 / 10 ^ 13 < strips.chsh (p.scan 0) (p.scan (Real.pi / 2))
      (q.scan (3 * Real.pi / 4)) (q.scan (5 * Real.pi / 4)) y := by
  obtain ⟨h, h'⟩ := strips_scan_excess p q ν hg hs
  obtain ⟨k, k'⟩ := rest_strips_excess p q hg
  exact ⟨by linarith only [h, h'], by linarith only [k, k']⟩

omit hs in
/-- Concrete moving source, nominal drives and the original phase choices. -/
theorem box_scan_bell :
    2 + 178 / 10 ^ 13 <
      strips.mixedCHSH (sphereMeasurement 1000000000 shellInput) boxSource
        (.nominal _) (.nominal _) (.nominal _) (.nominal _) := by
  simpa using (strips_scan_bell (.nominal _) (.nominal _) boxSource
    boxSource_small (g := shellInput) (by norm_num)).1

end
end PhyslibColdAtoms.Scattering.KickSelection
