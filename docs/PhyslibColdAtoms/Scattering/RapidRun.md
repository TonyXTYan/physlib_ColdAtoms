# Joint design with the sharper finite-flight bound

Module `PhyslibColdAtoms.Scattering.RapidRun`, source [`PhyslibColdAtoms/Scattering/RapidRun.lean`](../../../PhyslibColdAtoms/Scattering/RapidRun.lean).

## Overview

One strip with phase half-width 0.003555875 at time 1137.88 attains
the least sufficient integer of 724,811,744,430 incident pairs.
The permitted shear of total momentum is 1.25 × 10⁻⁸. For a slightly
larger guaranteed CHSH excess use time 1166.16 with the same physical
selection. The excess floor then reaches the best bound in this family
to within 1.2 × 10⁻²⁰.

## Key results

* `StripDesign.rapid_minimum` gives the least integer across the four
  analytic rules, including the two choices of local error allowance.
* `StripDesign.rapid_signal_bounds` brackets the best excess floor.
* `StripDesign.rapid_trial` and `StripDesign.rapid_signal` certify the
  two fixed tests, including all misses and rejections.
* `StripDesign.window_run` uses the same test for every fixed time
  in [1000,2000].

## Hypotheses

The optimisation covers positive flight times, centred symmetric
turns, common phase half-width at most 0.3 and full detuning feasibility.
Use the correlated shell within 10⁻⁹ in L², one distinguishable pair,
unit masses, unit hard sphere and ℏ = 1. The source is independent of
settings and supported in the specified box. Coherent local filters,
common calibrated drive per arm, full square-pulse ladders without further
interactions or emission, and independent 85% detection. Pick one time,
multiplier and count in advance. Under either hypothesis the trials are
independent and identically distributed with independent fair settings.
Each error probability is at most 5% against the local hidden-variable
null. The counts measure the chosen sufficient inequalities only.

### `PhyslibColdAtoms.Scattering.StripDesign.rapidTrialPlan`

One strip attaining the least sufficient integer count.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.rapidTrialPlan : PhyslibColdAtoms.Scattering.StripDesign
```

Definition:

```lean
def rapidTrialPlan : StripDesign := earlyAt 1137.88 (by norm_num)
```

### `PhyslibColdAtoms.Scattering.StripDesign.rapidTrialEstimate`

Four rational parameters at time 1137.88.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.rapidTrialEstimate :
  PhyslibColdAtoms.Scattering.StripDesign.rapidTrialPlan.Tuned
    PhyslibColdAtoms.Scattering.StripDesign.rapidTrialPlan.rapid
```

Definition:

```lean
def rapidTrialEstimate : Tuned rapidTrialPlan rapidTrialPlan.rapid where
  T := 1.91188586673279
  δ := 0.00000282575578944
  ρ := 0.006297646579739
  z := 0.074705048375436
  v := 0.074705048375436 / (16 * 0.0126302284150598)
  T_pos := by norm_num
  defect := by norm_num
  single := by norm_num
  margin := by norm_num
  moment := (min_le_right _ _).trans (by norm_num)
  weight := by
    refine ⟨10618.15761, by norm_num, ?_⟩
    linarith only [rapidTrial_cost]
  mismatch := by
    refine ⟨11.62122423, by norm_num, ?_⟩
    rw [show rapidTrialPlan.width = 1137.88 / 320000 by rfl]
    linarith only [rapidTrial_cost]
  solo := by
    refine ⟨594.83129761, by norm_num, ?_⟩
    linarith only [rapidTrial_cost]
  scan := ⟨0.0011886454, by norm_num, by norm_num⟩
```

### `PhyslibColdAtoms.Scattering.StripDesign.rapidSignalPlan`

The same physical selection at a slightly later time.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.rapidSignalPlan : PhyslibColdAtoms.Scattering.StripDesign
```

Definition:

```lean
def rapidSignalPlan : StripDesign := earlyAt 1166.16 (by norm_num)
```

### `PhyslibColdAtoms.Scattering.StripDesign.rapidSignalEstimate`

Four rational parameters at time 1166.16.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.rapidSignalEstimate :
  PhyslibColdAtoms.Scattering.StripDesign.rapidSignalPlan.Tuned
    PhyslibColdAtoms.Scattering.StripDesign.rapidSignalPlan.rapid
```

Definition:

```lean
def rapidSignalEstimate : Tuned rapidSignalPlan rapidSignalPlan.rapid where
  T := 1.9119122969910565
  δ := 0.00000291761462954
  ρ := 0.00629600817276940
  z := 0.0747043041917898
  v := 0.0747043041917898 / (16 * 0.0126300860810854)
  T_pos := by norm_num
  defect := by norm_num
  single := by norm_num
  margin := by norm_num
  moment := (min_le_right _ _).trans (by norm_num)
  weight := by
    refine ⟨11459.26568152895, by norm_num, ?_⟩
    linarith only [rapidSignal_cost]
  mismatch := by
    refine ⟨12.840626682143, by norm_num, ?_⟩
    rw [show rapidSignalPlan.width = 1166.16 / 320000 by rfl]
    linarith only [rapidSignal_cost]
  solo := by
    refine ⟨641.945901640509, by norm_num, ?_⟩
    linarith only [rapidSignal_cost]
  scan := ⟨0.001207810959, by norm_num, by norm_num⟩
```

### `PhyslibColdAtoms.Scattering.StripDesign.rapid_count`

The stated integer meets the inequality for the exhibited plan.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.rapid_count :
  1536 * PhyslibColdAtoms.Scattering.StripDesign.rapidTrialEstimate.v ≤
    724811744430 * PhyslibColdAtoms.Scattering.StripDesign.rapidTrialEstimate.fraction *
      PhyslibColdAtoms.Scattering.StripDesign.rapidTrialEstimate.z ^ 2
```

### `PhyslibColdAtoms.Scattering.StripDesign.rapid_minimum`

The least sufficient count among all designs and all four rules.
The inverse-cubic and inverse seventh power allowances correspond
to separate choices in the tuned rule.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.rapid_minimum :
  IsLeast
    {n |
      ∃ D,
        (D.Eligible ∧ 1536 ≤ ↑n * D.rate ∨
            D.Ready ∧ 1536 ≤ ↑n * D.shortRate ∨
              ∃ E, 1536 * E.v D.cubic ≤ ↑n * E.fraction * E.z D.cubic ^ 2) ∨
          ∃ E, 1536 * E.v ≤ ↑n * E.fraction * E.z ^ 2}
    724811744430
```

### `PhyslibColdAtoms.Scattering.StripDesign.rapid_signal_bounds`

Bracket the best all-pair excess floor under the new estimate.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.rapid_signal_bounds :
  1048664301192e-20 <
      PhyslibColdAtoms.Scattering.StripDesign.rapidSignalEstimate.fraction *
        PhyslibColdAtoms.Scattering.StripDesign.rapidSignalEstimate.z ∧
    ∀ (D : PhyslibColdAtoms.Scattering.StripDesign) (E : D.Tuned D.rapid),
      E.fraction * E.z < 10486643011932e-21
```

### `PhyslibColdAtoms.Scattering.StripDesign.rapid_trial`

The least sufficient count, attained with one fixed physical strip.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.rapid_trial
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν] (p q : PhyslibColdAtoms.Scattering.KickSetting 0)
  (hs :
    ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν,
      PhyslibColdAtoms.Scattering.StripDesign.short.Allowed s)
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000)
  (L : PhyslibColdAtoms.Scattering.BellLaw) (hl : L.IsLocal) :
  have Q := PhyslibColdAtoms.Scattering.StripDesign.earlyLaw ⋯ ν p q hs hg;
  140373411654389e-21 ≤
      PhyslibColdAtoms.Scattering.StripDesign.short.jointFraction ν
        (PhyslibColdAtoms.Scattering.sphereMeasurement 1137.88 g) ∧
    2 + 1048660250826e-20 < Q.chsh ∧
      L.ControlsErrors Q
        (PhyslibColdAtoms.Scattering.BellLaw.productReject 126302284150598e-16 724811744430)
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, PhyslibColdAtoms.Scattering.StripDesign.short.Allowed s`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`
- `hl : L.IsLocal`

### `PhyslibColdAtoms.Scattering.StripDesign.rapid_signal`

At the same physical width and a slightly later time the excess
is within 1.2 × 10⁻²⁰ of the best floor under this estimate.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.rapid_signal
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν] (p q : PhyslibColdAtoms.Scattering.KickSetting 0)
  (hs :
    ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν,
      PhyslibColdAtoms.Scattering.StripDesign.short.Allowed s)
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000)
  (L : PhyslibColdAtoms.Scattering.BellLaw) (hl : L.IsLocal) :
  have Q := PhyslibColdAtoms.Scattering.StripDesign.earlyLaw ⋯ ν p q hs hg;
  140375352201986e-21 ≤
      PhyslibColdAtoms.Scattering.StripDesign.short.jointFraction ν
        (PhyslibColdAtoms.Scattering.sphereMeasurement 1166.16 g) ∧
    2 + 1048664301192e-20 < Q.chsh ∧
      L.ControlsErrors Q
        (PhyslibColdAtoms.Scattering.BellLaw.productReject 126300860810854e-16 724817113104)
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, PhyslibColdAtoms.Scattering.StripDesign.short.Allowed s`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`
- `hl : L.IsLocal`

### `PhyslibColdAtoms.Scattering.StripDesign.window_run`

One multiplier and count for any fixed time between 1000 and 2000,
using the same filters, pulse settings and total momentum box.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.window_run
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν] (p q : PhyslibColdAtoms.Scattering.KickSetting 0)
  (hs :
    ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν,
      PhyslibColdAtoms.Scattering.StripDesign.short.Allowed s)
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000)
  (L : PhyslibColdAtoms.Scattering.BellLaw) (hl : L.IsLocal) {t : ℝ} (ht : t ∈ Set.Icc 1000 2000) :
  have Q := PhyslibColdAtoms.Scattering.StripDesign.earlyLaw ht ν p q hs hg;
  14035e-11 ≤
      PhyslibColdAtoms.Scattering.StripDesign.short.jointFraction ν
        (PhyslibColdAtoms.Scattering.sphereMeasurement t g) ∧
    2 + 10458e-12 < Q.chsh ∧
      L.ControlsErrors Q (PhyslibColdAtoms.Scattering.BellLaw.productReject 1259e-5 730000000000)
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, PhyslibColdAtoms.Scattering.StripDesign.short.Allowed s`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`
- `hl : L.IsLocal`
- `ht : t ∈ Set.Icc 1000 2000`
