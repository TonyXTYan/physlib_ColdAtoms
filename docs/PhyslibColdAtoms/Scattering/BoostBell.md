# How much Bell excess remains when the filters disagree?

Module `PhyslibColdAtoms.Scattering.BoostBell`, source [`PhyslibColdAtoms/Scattering/BoostBell.lean`](../../../PhyslibColdAtoms/Scattering/BoostBell.lean).

## Overview

At fixed total momentum the two filters may disagree. The contribution
from such trials depends on one pulse only. The second setting at that
station cancels from CHSH. Independent 85% detection therefore costs
at most 3.4 per one-sided event. A pair rejected at both stations
contributes two.

## Key results

* `KickSelection.joint_margin` derives the conditional CHSH score
  of the shared portion directly from the two local ladder evolutions.
* `KickSelection.boost_lower` includes the one-sided penalty.
* `KickSelection.central_excess` and `KickSelection.strips_excess`
  give positive excesses per unit weight seen by either station.

## Hypotheses

One distinguishable pair per trial, calibrated local pulses, independent
detectors and the moving-pair geometry of `BoostedWindows`. The two
applications start within 10⁻⁹ of the correlated relative shell. The
admission probability uses the entire incident weight.

### `PhyslibColdAtoms.Scattering.KickSelection.boostCHSH`

All four settings use the full detector table in this momentum sector.

```lean
def PhyslibColdAtoms.Scattering.KickSelection.boostCHSH (S : PhyslibColdAtoms.Scattering.KickSelection)
  (s : PhyslibColdAtoms.Scattering.Space3) (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  (a : PhyslibColdAtoms.Scattering.KickSetting 0)
  (b : PhyslibColdAtoms.Scattering.KickSetting (Real.pi / 2))
  (c : PhyslibColdAtoms.Scattering.KickSetting (3 * Real.pi / 4))
  (d : PhyslibColdAtoms.Scattering.KickSetting (5 * Real.pi / 4)) : ℝ
```

Definition:

```lean
def boostCHSH : ℝ :=
  clickProduct (S.boostTable s x a c) + clickProduct (S.boostTable s x a d) +
  clickProduct (S.boostTable s x b c) - clickProduct (S.boostTable s x b d)
```

### `PhyslibColdAtoms.Scattering.KickSelection.boostCHSH_zero`

At zero total momentum this is the stationary all-pair CHSH sum.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.boostCHSH_zero
  (S : PhyslibColdAtoms.Scattering.KickSelection) (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  (a : PhyslibColdAtoms.Scattering.KickSetting 0)
  (b : PhyslibColdAtoms.Scattering.KickSetting (Real.pi / 2))
  (c : PhyslibColdAtoms.Scattering.KickSetting (3 * Real.pi / 4))
  (d : PhyslibColdAtoms.Scattering.KickSetting (5 * Real.pi / 4)) :
  S.boostCHSH 0 x a b c d = S.chsh a b c d x
```

### `PhyslibColdAtoms.Scattering.KickSelection.jointScore`

CHSH on pairs admitted at both stations, retaining both detector
losses. The formula is used only when the denominator is positive.

```lean
def PhyslibColdAtoms.Scattering.KickSelection.jointScore (S : PhyslibColdAtoms.Scattering.KickSelection)
  (s : PhyslibColdAtoms.Scattering.Space3) (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  (a : PhyslibColdAtoms.Scattering.KickSetting 0)
  (b : PhyslibColdAtoms.Scattering.KickSetting (Real.pi / 2))
  (c : PhyslibColdAtoms.Scattering.KickSetting (3 * Real.pi / 4))
  (d : PhyslibColdAtoms.Scattering.KickSetting (5 * Real.pi / 4)) : ℝ
```

Definition:

```lean
def jointScore : ℝ :=
  S.blockScore s (S.joint s) x a b c d / pairedWeight (S.joint s) x
```

### `PhyslibColdAtoms.Scattering.KickSelection.boost_identity`

The exact penalty depends only on the two first-setting negative
click weights on the respective one-sided regions.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.boost_identity
  (S : PhyslibColdAtoms.Scattering.KickSelection) (s : PhyslibColdAtoms.Scattering.Space3)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) (a : PhyslibColdAtoms.Scattering.KickSetting 0)
  (b : PhyslibColdAtoms.Scattering.KickSetting (Real.pi / 2))
  (c : PhyslibColdAtoms.Scattering.KickSetting (3 * Real.pi / 4))
  (d : PhyslibColdAtoms.Scattering.KickSetting (5 * Real.pi / 4)) (h : S.Overlap s)
  (hx : 0 < ‖x‖ ^ 2) :
  S.boostCHSH s x a b c d * ‖x‖ ^ 2 =
    2 * ‖x‖ ^ 2 + S.blockScore s (S.joint s) x a b c d -
        2 * PhyslibColdAtoms.Scattering.pairedWeight (S.joint s) x -
      4 * (S.single s a x (some 1) + S.single (-s) c x (some 1))
```

Hypotheses:

- `h : S.Overlap s`
- `hx : 0 < ‖x‖ ^ 2`

### `PhyslibColdAtoms.Scattering.KickSelection.joint_positive`

The shared weight is positive whenever it exceeds a positive
fraction of a nonzero incident weight.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.joint_positive
  (S : PhyslibColdAtoms.Scattering.KickSelection) (s : PhyslibColdAtoms.Scattering.Space3)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) {p «δ» ρ : ℝ} (H : S.Budget s x p «δ» ρ)
  (hp : 0 < p) : 0 < PhyslibColdAtoms.Scattering.pairedWeight (S.joint s) x
```

Hypotheses:

- `H : S.Budget s x p «δ» ρ`
- `hp : 0 < p`

### `PhyslibColdAtoms.Scattering.KickSelection.joint_margin`

Derive the jointly admitted margin using both shifted Doppler
frequencies in the physical block, before charging one-sided events.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.joint_margin
  (S : PhyslibColdAtoms.Scattering.KickSelection) (s : PhyslibColdAtoms.Scattering.Space3)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) (a : PhyslibColdAtoms.Scattering.KickSetting 0)
  (b : PhyslibColdAtoms.Scattering.KickSetting (Real.pi / 2))
  (c : PhyslibColdAtoms.Scattering.KickSetting (3 * Real.pi / 4))
  (d : PhyslibColdAtoms.Scattering.KickSetting (5 * Real.pi / 4)) {p «δ» ρ : ℝ}
  (H : S.Budget s x p «δ» ρ) (hp : 0 < p) : 2 + (698e-4 - 2.555 * «δ») ≤ S.jointScore s x a b c d
```

Hypotheses:

- `H : S.Budget s x p «δ» ρ`
- `hp : 0 < p`

### `PhyslibColdAtoms.Scattering.KickSelection.joint_advantage`

In terms of the two admission probabilities, the jointly admitted
excess exceeds the largest possible one-sided cost whenever the mismatch
and one-sided budgets leave a strictly positive margin.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.joint_advantage
  (S : PhyslibColdAtoms.Scattering.KickSelection) (s : PhyslibColdAtoms.Scattering.Space3)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) (a : PhyslibColdAtoms.Scattering.KickSetting 0)
  (b : PhyslibColdAtoms.Scattering.KickSetting (Real.pi / 2))
  (c : PhyslibColdAtoms.Scattering.KickSetting (3 * Real.pi / 4))
  (d : PhyslibColdAtoms.Scattering.KickSetting (5 * Real.pi / 4)) {p «δ» ρ : ℝ}
  (H : S.Budget s x p «δ» ρ) (hp : 0 < p) (hm : 3.4 * ρ < 698e-4 - 2.555 * «δ») :
  3.4 * (S.singleWeight s x / ‖x‖ ^ 2) <
    PhyslibColdAtoms.Scattering.pairedWeight (S.joint s) x / ‖x‖ ^ 2 *
      (S.jointScore s x a b c d - 2)
```

Hypotheses:

- `H : S.Budget s x p «δ» ρ`
- `hp : 0 < p`
- `hm : 3.4 * ρ < 698e-4 - 2.555 * «δ»`

### `PhyslibColdAtoms.Scattering.KickSelection.boost_lower`

Charge at most 3.4 per unit of one-sided weight. The jointly
admitted fraction is measured before detector loss.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.boost_lower
  (S : PhyslibColdAtoms.Scattering.KickSelection) (s : PhyslibColdAtoms.Scattering.Space3)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) (a : PhyslibColdAtoms.Scattering.KickSetting 0)
  (b : PhyslibColdAtoms.Scattering.KickSetting (Real.pi / 2))
  (c : PhyslibColdAtoms.Scattering.KickSetting (3 * Real.pi / 4))
  (d : PhyslibColdAtoms.Scattering.KickSetting (5 * Real.pi / 4)) (h : S.Overlap s)
  (hx : 0 < ‖x‖ ^ 2) (ht : 0 < PhyslibColdAtoms.Scattering.pairedWeight (S.joint s) x) :
  2 +
        PhyslibColdAtoms.Scattering.pairedWeight (S.joint s) x / ‖x‖ ^ 2 *
          (S.jointScore s x a b c d - 2) -
      3.4 * (S.singleWeight s x / ‖x‖ ^ 2) ≤
    S.boostCHSH s x a b c d
```

Hypotheses:

- `h : S.Overlap s`
- `hx : 0 < ‖x‖ ^ 2`
- `ht : 0 < PhyslibColdAtoms.Scattering.pairedWeight (S.joint s) x`

### `PhyslibColdAtoms.Scattering.KickSelection.boost_margin`

The missed-trial cost can be included in one coefficient per unit
of weight accepted by at least one station.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.boost_margin
  (S : PhyslibColdAtoms.Scattering.KickSelection) (s : PhyslibColdAtoms.Scattering.Space3)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) (a : PhyslibColdAtoms.Scattering.KickSetting 0)
  (b : PhyslibColdAtoms.Scattering.KickSetting (Real.pi / 2))
  (c : PhyslibColdAtoms.Scattering.KickSetting (3 * Real.pi / 4))
  (d : PhyslibColdAtoms.Scattering.KickSetting (5 * Real.pi / 4)) (h : S.Overlap s) {p «δ» ρ z : ℝ}
  (H : S.Budget s x p «δ» ρ) (hz : 0 ≤ z) (hm : z + (3.4 + z) * ρ ≤ 698e-4 - 2.555 * «δ») :
  2 + z * (S.seen s x / ‖x‖ ^ 2) ≤ S.boostCHSH s x a b c d
```

Hypotheses:

- `h : S.Overlap s`
- `H : S.Budget s x p «δ» ρ`
- `hz : 0 ≤ z`
- `hm : z + (3.4 + z) * ρ ≤ 698e-4 - 2.555 * «δ»`

### `PhyslibColdAtoms.Scattering.KickSelection.seen_fraction`

The acceptance fraction bounds how often the two recorded scores
can differ. It is at least the joint fraction.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.seen_fraction
  (S : PhyslibColdAtoms.Scattering.KickSelection) (s : PhyslibColdAtoms.Scattering.Space3)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) {p «δ» ρ : ℝ} (H : S.Budget s x p «δ» ρ) :
  p ≤ S.seen s x / ‖x‖ ^ 2
```

Hypotheses:

- `H : S.Budget s x p «δ» ρ`

### `PhyslibColdAtoms.Scattering.KickSelection.central_excess`

One strip throughout the original flight interval. The excess
is at least 0.0246 times the fraction seen at either station.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.central_excess {s : PhyslibColdAtoms.Scattering.Space3}
  (a : PhyslibColdAtoms.Scattering.KickSetting 0)
  (b : PhyslibColdAtoms.Scattering.KickSetting (Real.pi / 2))
  (c : PhyslibColdAtoms.Scattering.KickSetting (3 * Real.pi / 4))
  (d : PhyslibColdAtoms.Scattering.KickSetting (5 * Real.pi / 4)) {t : ℝ}
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable} (hs : PhyslibColdAtoms.Scattering.SmallBoost s)
  (ht : 100000000 ≤ t) (hu : t ≤ 1000000000)
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) :
  have y := PhyslibColdAtoms.Scattering.sphereMeasurement t g;
  303 / 10 ^ 15 ≤ PhyslibColdAtoms.Scattering.KickSelection.central.seen s y / ‖y‖ ^ 2 ∧
    2 + 246e-4 * (PhyslibColdAtoms.Scattering.KickSelection.central.seen s y / ‖y‖ ^ 2) ≤
      PhyslibColdAtoms.Scattering.KickSelection.central.boostCHSH s y a b c d
```

Hypotheses:

- `hs : PhyslibColdAtoms.Scattering.SmallBoost s`
- `ht : 100000000 ≤ t`
- `hu : t ≤ 1000000000`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`

### `PhyslibColdAtoms.Scattering.KickSelection.strips_excess`

Across 901 strips at the design time the excess is at least 0.031
times the fraction seen at either station.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.strips_excess {s : PhyslibColdAtoms.Scattering.Space3}
  (a : PhyslibColdAtoms.Scattering.KickSetting 0)
  (b : PhyslibColdAtoms.Scattering.KickSetting (Real.pi / 2))
  (c : PhyslibColdAtoms.Scattering.KickSetting (3 * Real.pi / 4))
  (d : PhyslibColdAtoms.Scattering.KickSetting (5 * Real.pi / 4))
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable} (hs : PhyslibColdAtoms.Scattering.SmallBoost s)
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) :
  have y := PhyslibColdAtoms.Scattering.sphereMeasurement 1000000000 g;
  276 / 10 ^ 12 ≤ PhyslibColdAtoms.Scattering.KickSelection.strips.seen s y / ‖y‖ ^ 2 ∧
    2 + 31e-3 * (PhyslibColdAtoms.Scattering.KickSelection.strips.seen s y / ‖y‖ ^ 2) ≤
      PhyslibColdAtoms.Scattering.KickSelection.strips.boostCHSH s y a b c d
```

Hypotheses:

- `hs : PhyslibColdAtoms.Scattering.SmallBoost s`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`
