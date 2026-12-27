# Finite Bell evidence with a spread in total momentum

Module `PhyslibColdAtoms.Scattering.BoostEvidence`, source [`PhyslibColdAtoms/Scattering/BoostEvidence.lean`](../../../PhyslibColdAtoms/Scattering/BoostEvidence.lean).

## Overview

Let f be the probability that at least one local filter accepts. Include
every trial, even when only one atom passes. With independent 85% detection
the recorded scores disagree with probability at most 0.85 f at each setting
pair. The same bound holds after averaging over the source momentum.

For a guaranteed CHSH excess z f, the change X in the win indicator relative
to two misses has mean at least z f / 8. The fourth correlation then bounds
its second moment by (0.425 − z / 8) f. Multiply the factors 1 + b X for
the full sample. A final product of at least 20 rejects the local null.

## Key results

* `KickSelection.mixed_correlation_lower` bounds score disagreements
  including one-sided admission.
* `KickSelection.central_mixed_test` controls both errors for the
  central strip with 3.6 × 10¹⁸ incident pairs.
* `KickSelection.strips_mixed_test` controls both errors across
  901 strips with 2.5 × 10¹⁵ incident pairs.

## Hypotheses

Each hypothesis uses independent trials with one fixed law and independent
fair settings. The null has local responses and a setting-independent
hidden variable. The alternative draws the half total momentum from the
same distribution on each trial, with the stated small-boost bounds almost
surely. It uses the same correlated relative input, preparation tolerance,
coherent filters, calibrated pulses and detector assumptions as the
mixed expectation theorem. Choose one test and count before sampling.
Each error is at most 5% separately. The counts give no experimental rate.

### `PhyslibColdAtoms.Scattering.BellLaw.product_errors_of_fourth`

At the fourth setting pair, a disagreement bound r f / 2 and
a CHSH excess z f bound the second moment by (r / 4 − z / 8) f.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.product_errors_of_fourth
  (Q L : PhyslibColdAtoms.Scattering.BellLaw) (hl : L.IsLocal) {n : ℕ} {b f z r : ℝ} (hb : 0 < b)
  (hu : b < 1) (hf : 0 ≤ f) (hs : 2 + z * f ≤ Q.chsh)
  (hc : 1 - r * f ≤ PhyslibColdAtoms.Scattering.clickProduct (Q.cell true true))
  (hm : 16 * b * (r / 4 - z / 8) ≤ z) (hn : 6 ≤ ↑n * b ^ 2 * ((r / 4 - z / 8) * f)) :
  L.ControlsErrors Q (PhyslibColdAtoms.Scattering.BellLaw.productReject b n)
```

Hypotheses:

- `hl : L.IsLocal`
- `hb : 0 < b`
- `hu : b < 1`
- `hf : 0 ≤ f`
- `hs : 2 + z * f ≤ Q.chsh`
- `hc : 1 - r * f ≤ PhyslibColdAtoms.Scattering.clickProduct (Q.cell true true)`
- `hm : 16 * b * (r / 4 - z / 8) ≤ z`
- `hn : 6 ≤ ↑n * b ^ 2 * ((r / 4 - z / 8) * f)`

### `PhyslibColdAtoms.Scattering.BellLaw.product_errors_of_correlation`

The fourth correlation and a guaranteed excess z f imply a second
moment bound (0.425 − z / 8) f. This also allows one-sided detections.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.product_errors_of_correlation
  (Q L : PhyslibColdAtoms.Scattering.BellLaw) (hl : L.IsLocal) {n : ℕ} {b f z : ℝ} (hb : 0 < b)
  (hu : b < 1) (hf : 0 ≤ f) (hs : 2 + z * f ≤ Q.chsh)
  (hc : 1 - 1.7 * f ≤ PhyslibColdAtoms.Scattering.clickProduct (Q.cell true true))
  (hm : 16 * b * (0.425 - z / 8) ≤ z) (hn : 6 ≤ ↑n * b ^ 2 * ((0.425 - z / 8) * f)) :
  L.ControlsErrors Q (PhyslibColdAtoms.Scattering.BellLaw.productReject b n)
```

Hypotheses:

- `hl : L.IsLocal`
- `hb : 0 < b`
- `hu : b < 1`
- `hf : 0 ≤ f`
- `hs : 2 + z * f ≤ Q.chsh`
- `hc : 1 - 1.7 * f ≤ PhyslibColdAtoms.Scattering.clickProduct (Q.cell true true)`
- `hm : 16 * b * (0.425 - z / 8) ≤ z`
- `hn : 6 ≤ ↑n * b ^ 2 * ((0.425 - z / 8) * f)`

### `PhyslibColdAtoms.Scattering.KickSelection.boost_correlation_lower`

Each sector has unequal scores on at most 85% of the weight seen
at either station. Both the joint and the one-sided weights enter.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.boost_correlation_lower
  (S : PhyslibColdAtoms.Scattering.KickSelection) (s : PhyslibColdAtoms.Scattering.Space3) {α β : ℝ}
  (p : PhyslibColdAtoms.Scattering.KickSetting α) (q : PhyslibColdAtoms.Scattering.KickSetting β)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) (h : S.Overlap s) (hx : 0 < ‖x‖ ^ 2) :
  1 - 1.7 * (S.seen s x / ‖x‖ ^ 2) ≤ PhyslibColdAtoms.Scattering.clickProduct (S.boostTable s x p q)
```

Hypotheses:

- `h : S.Overlap s`
- `hx : 0 < ‖x‖ ^ 2`

### `PhyslibColdAtoms.Scattering.KickSelection.mixedBellLaw`

The observed law averages over the unobserved source momentum at fixed
settings and includes all nine records.

```lean
def PhyslibColdAtoms.Scattering.KickSelection.mixedBellLaw
  (S : PhyslibColdAtoms.Scattering.KickSelection) (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν] (a : PhyslibColdAtoms.Scattering.KickSetting 0)
  (b : PhyslibColdAtoms.Scattering.KickSetting (Real.pi / 2))
  (c : PhyslibColdAtoms.Scattering.KickSetting (3 * Real.pi / 4))
  (d : PhyslibColdAtoms.Scattering.KickSetting (5 * Real.pi / 4))
  (ho : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, S.Overlap s) (hx : 0 < ‖x‖ ^ 2) :
  PhyslibColdAtoms.Scattering.BellLaw
```

Definition:

```lean
def mixedBellLaw (ho : ∀ᵐ s ∂ν, S.Overlap s) (hx : 0 < ‖x‖ ^ 2) : BellLaw where
  cell
    | false, false => S.mixedTable x a c ν
    | false, true => S.mixedTable x a d ν
    | true, false => S.mixedTable x b c ν
    | true, true => S.mixedTable x b d ν
  nonneg i j := by cases i <;> cases j <;> exact (S.mixed_law x _ _ ν ho hx).1
  total i j := by cases i <;> cases j <;> exact (S.mixed_law x _ _ ν ho hx).2
```

### `PhyslibColdAtoms.Scattering.KickSelection.mixedBellLaw_chsh`

The product test uses the same CHSH sign convention as the mixed experiment.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.mixedBellLaw_chsh
  (S : PhyslibColdAtoms.Scattering.KickSelection) (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν] (a : PhyslibColdAtoms.Scattering.KickSetting 0)
  (b : PhyslibColdAtoms.Scattering.KickSetting (Real.pi / 2))
  (c : PhyslibColdAtoms.Scattering.KickSetting (3 * Real.pi / 4))
  (d : PhyslibColdAtoms.Scattering.KickSetting (5 * Real.pi / 4))
  (ho : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, S.Overlap s) (hx : 0 < ‖x‖ ^ 2) :
  (S.mixedBellLaw x ν a b c d ho hx).chsh = S.mixedCHSH x ν a b c d
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `ho : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, S.Overlap s`
- `hx : 0 < ‖x‖ ^ 2`

### `PhyslibColdAtoms.Scattering.KickSelection.mixed_correlation_lower`

Averaging over total momentum preserves the bound on disagreements.
The right side is measured on all pairs, including those missed by both sides.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.mixed_correlation_lower
  (S : PhyslibColdAtoms.Scattering.KickSelection) {α β : ℝ}
  (p : PhyslibColdAtoms.Scattering.KickSetting α) (q : PhyslibColdAtoms.Scattering.KickSetting β)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν]
  (ho : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, S.Overlap s) (hx : 0 < ‖x‖ ^ 2) :
  1 - 1.7 * S.fraction x ν ≤ PhyslibColdAtoms.Scattering.clickProduct (S.mixedTable x p q ν)
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `ho : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, S.Overlap s`
- `hx : 0 < ‖x‖ ^ 2`

### `PhyslibColdAtoms.Scattering.KickSelection.centralMixedLaw`

The mixed central experiment with one common law on all trials.

```lean
def PhyslibColdAtoms.Scattering.KickSelection.centralMixedLaw
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν] (a : PhyslibColdAtoms.Scattering.KickSetting 0)
  (b : PhyslibColdAtoms.Scattering.KickSetting (Real.pi / 2))
  (c : PhyslibColdAtoms.Scattering.KickSetting (3 * Real.pi / 4))
  (d : PhyslibColdAtoms.Scattering.KickSetting (5 * Real.pi / 4))
  (hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, PhyslibColdAtoms.Scattering.SmallBoost s)
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable} {t : ℝ} (ht : 100000000 ≤ t)
  (hu : t ≤ 1000000000) (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) :
  PhyslibColdAtoms.Scattering.BellLaw
```

Definition:

```lean
def centralMixedLaw (ht : 100000000 ≤ t) (hu : t ≤ 1000000000)
    (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) : BellLaw :=
  central.mixedBellLaw (sphereMeasurement t g) ν a b c d
    (hs.mono fun _ h => central_overlap h) (central_budget hs.exists.choose_spec ht hu hg).positive
```

### `PhyslibColdAtoms.Scattering.KickSelection.stripsMixedLaw`

The mixed 901-strip experiment with one common law on all trials.

```lean
def PhyslibColdAtoms.Scattering.KickSelection.stripsMixedLaw
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν] (a : PhyslibColdAtoms.Scattering.KickSetting 0)
  (b : PhyslibColdAtoms.Scattering.KickSetting (Real.pi / 2))
  (c : PhyslibColdAtoms.Scattering.KickSetting (3 * Real.pi / 4))
  (d : PhyslibColdAtoms.Scattering.KickSetting (5 * Real.pi / 4))
  (hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, PhyslibColdAtoms.Scattering.SmallBoost s)
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) :
  PhyslibColdAtoms.Scattering.BellLaw
```

Definition:

```lean
def stripsMixedLaw (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) : BellLaw :=
  strips.mixedBellLaw (sphereMeasurement 1000000000 g) ν a b c d
    (hs.mono fun _ h => strips_overlap h) (strips_budget hs.exists.choose_spec hg).positive
```

### `PhyslibColdAtoms.Scattering.KickSelection.central_mixed_test`

For one strip, at any one fixed flight time in the original interval,
3.6 × 10¹⁸ independent pairs suffice to control both errors at 5%.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.central_mixed_test
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν] (a : PhyslibColdAtoms.Scattering.KickSetting 0)
  (b : PhyslibColdAtoms.Scattering.KickSetting (Real.pi / 2))
  (c : PhyslibColdAtoms.Scattering.KickSetting (3 * Real.pi / 4))
  (d : PhyslibColdAtoms.Scattering.KickSetting (5 * Real.pi / 4))
  (hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, PhyslibColdAtoms.Scattering.SmallBoost s)
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable} {t : ℝ}
  (L : PhyslibColdAtoms.Scattering.BellLaw) (hl : L.IsLocal) (ht : 100000000 ≤ t)
  (hu : t ≤ 1000000000) (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) :
  L.ControlsErrors (PhyslibColdAtoms.Scattering.KickSelection.centralMixedLaw ν a b c d hs ht hu hg)
    (PhyslibColdAtoms.Scattering.BellLaw.productReject 364e-5 (36 * 10 ^ 17))
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, PhyslibColdAtoms.Scattering.SmallBoost s`
- `hl : L.IsLocal`
- `ht : 100000000 ≤ t`
- `hu : t ≤ 1000000000`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`

### `PhyslibColdAtoms.Scattering.KickSelection.strips_mixed_test`

With 901 strips at flight time 10⁹, 2.5 × 10¹⁵ independent pairs suffice
to control both errors at 5%, even with one-sided admissions.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.strips_mixed_test
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν] (a : PhyslibColdAtoms.Scattering.KickSetting 0)
  (b : PhyslibColdAtoms.Scattering.KickSetting (Real.pi / 2))
  (c : PhyslibColdAtoms.Scattering.KickSetting (3 * Real.pi / 4))
  (d : PhyslibColdAtoms.Scattering.KickSetting (5 * Real.pi / 4))
  (hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, PhyslibColdAtoms.Scattering.SmallBoost s)
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable} (L : PhyslibColdAtoms.Scattering.BellLaw)
  (hl : L.IsLocal) (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) :
  L.ControlsErrors (PhyslibColdAtoms.Scattering.KickSelection.stripsMixedLaw ν a b c d hs hg)
    (PhyslibColdAtoms.Scattering.BellLaw.productReject 46e-4 (25 * 10 ^ 14))
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, PhyslibColdAtoms.Scattering.SmallBoost s`
- `hl : L.IsLocal`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`
