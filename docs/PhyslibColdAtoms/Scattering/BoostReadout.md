# Independent Bragg pulses on the two shifted ladders

Module `PhyslibColdAtoms.Scattering.BoostReadout`, source [`PhyslibColdAtoms/Scattering/BoostReadout.lean`](../../../PhyslibColdAtoms/Scattering/BoostReadout.lean).

## Overview

A moving pair sees different Doppler shifts on the two arms. Evaluate
the same calibrated pulse functions at the two local labels. Integrate
the raw weights on any given set of relative labels. The marginal of an
admitted atom does not depend on the remote pulse, so it also describes
the local response if the other filter rejects.

## Key results

* `KickSelection.boost_frequencies` gives both kinetic spectra.
* `KickSelection.block_law` and `KickSelection.block_left` describe
  the total and a local marginal before normalisation.
* `KickSelection.single_negative` limits the negative weight on a
  one-sided trial to the detector efficiency times its incident weight.
* `KickSelection.block_lower` bounds the jointly admitted score by
  the paired weight and integrated discrepancy.

## Hypotheses

The two masses and ℏ are one. Opposite local kicks act independently
after the flight, with no subsequent interaction. Each detector fires
with probability 17/20 independently of the output and the other detector.

### `PhyslibColdAtoms.Scattering.KickSelection.boost_frequencies`

Relative momentum k gives physical inputs k+s and −(k−s). The two
ladders conserve their total momentum 2s at corresponding rungs.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.boost_frequencies
  (S : PhyslibColdAtoms.Scattering.KickSelection) (s : PhyslibColdAtoms.Scattering.Space3) {α β : ℝ}
  (a : PhyslibColdAtoms.Scattering.KickSetting α) (b : PhyslibColdAtoms.Scattering.KickSetting β)
  {k : PhyslibColdAtoms.Scattering.Space3} (hk : k ∈ S.joint s) (n : ℤ) :
  have l := k + s;
  have r := -(k + -s);
  l + ↑n • PhyslibColdAtoms.Scattering.kickQ + (r + ↑n • -PhyslibColdAtoms.Scattering.kickQ) =
      2 • s ∧
    (S.pulse a l).freq n =
        64 *
          (‖l + ↑n • PhyslibColdAtoms.Scattering.kickQ‖ ^ 2 / 2 -
            (‖l‖ ^ 2 + ‖l + PhyslibColdAtoms.Scattering.kickQ‖ ^ 2) / 4) ∧
      (S.pulse b (-r)).freq n =
        64 *
          (‖r + ↑n • -PhyslibColdAtoms.Scattering.kickQ‖ ^ 2 / 2 -
            (‖r‖ ^ 2 + ‖r + -PhyslibColdAtoms.Scattering.kickQ‖ ^ 2) / 4)
```

Hypotheses:

- `hk : k ∈ S.joint s`

### `PhyslibColdAtoms.Scattering.KickSelection.boost_detuning`

The two Doppler shifts are equal and opposite changes from the
stationary detuning. Both depend only on the shear component of s.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.boost_detuning
  (s k : PhyslibColdAtoms.Scattering.Space3) :
  PhyslibColdAtoms.Scattering.kickDetuning (k + s) =
      PhyslibColdAtoms.Scattering.kickDetuning k + 16 * (s.ofLp 0 - s.ofLp 1) ∧
    PhyslibColdAtoms.Scattering.kickDetuning (k + -s) =
      PhyslibColdAtoms.Scattering.kickDetuning k - 16 * (s.ofLp 0 - s.ofLp 1)
```

### `PhyslibColdAtoms.Scattering.KickSelection.block`

Weights on a block of relative labels. Only the local label and
the local setting enter each pulse.

```lean
def PhyslibColdAtoms.Scattering.KickSelection.block (S : PhyslibColdAtoms.Scattering.KickSelection)
  (s : PhyslibColdAtoms.Scattering.Space3) (W : Set PhyslibColdAtoms.Scattering.Space3) {α β : ℝ}
  (a : PhyslibColdAtoms.Scattering.KickSetting α) (b : PhyslibColdAtoms.Scattering.KickSetting β)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) (i j : PhyslibQuantumMechanics.Bell.Click) : ℝ
```

Definition:

```lean
def block (i j : Click) : ℝ :=
  ∫ k in W, kickClicks (S.pulse a (k + s)) (S.pulse b (k + -s))
    (x k) (x (k + kickQ)) i j
```

### `PhyslibColdAtoms.Scattering.KickSelection.integrable_block`

Each raw cell is integrable on an arbitrary measurable block.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.integrable_block
  (S : PhyslibColdAtoms.Scattering.KickSelection) (s : PhyslibColdAtoms.Scattering.Space3)
  (W : Set PhyslibColdAtoms.Scattering.Space3) {α β : ℝ}
  (a : PhyslibColdAtoms.Scattering.KickSetting α) (b : PhyslibColdAtoms.Scattering.KickSetting β)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) (i j : PhyslibQuantumMechanics.Bell.Click) :
  MeasureTheory.IntegrableOn
    (fun k =>
      PhyslibColdAtoms.Scattering.kickClicks (S.pulse a (k + s)) (S.pulse b (k + -s)) (↑↑x k)
        (↑↑x (k + PhyslibColdAtoms.Scattering.kickQ)) i j)
    W MeasureTheory.volume
```

### `PhyslibColdAtoms.Scattering.KickSelection.block_law`

Nonnegative raw cells sum to the full weight of the two inputs.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.block_law (S : PhyslibColdAtoms.Scattering.KickSelection)
  (s : PhyslibColdAtoms.Scattering.Space3) (W : Set PhyslibColdAtoms.Scattering.Space3) {α β : ℝ}
  (a : PhyslibColdAtoms.Scattering.KickSetting α) (b : PhyslibColdAtoms.Scattering.KickSetting β)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) :
  (∀ (i j : PhyslibQuantumMechanics.Bell.Click), 0 ≤ S.block s W a b x i j) ∧
    ∑ i, ∑ j, S.block s W a b x i j = PhyslibColdAtoms.Scattering.pairedWeight W x
```

### `PhyslibColdAtoms.Scattering.KickSelection.block_left`

The first local marginal is unchanged by a different remote pulse.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.block_left (S : PhyslibColdAtoms.Scattering.KickSelection)
  (s : PhyslibColdAtoms.Scattering.Space3) (W : Set PhyslibColdAtoms.Scattering.Space3) {α β β' : ℝ}
  (a : PhyslibColdAtoms.Scattering.KickSetting α) (b : PhyslibColdAtoms.Scattering.KickSetting β)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  (b' : PhyslibColdAtoms.Scattering.KickSetting β') (i : PhyslibQuantumMechanics.Bell.Click) :
  ∑ j, S.block s W a b x i j = ∑ j, S.block s W a b' x i j
```

### `PhyslibColdAtoms.Scattering.KickSelection.block_right`

The second local marginal is unchanged by a different remote pulse.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.block_right
  (S : PhyslibColdAtoms.Scattering.KickSelection) (s : PhyslibColdAtoms.Scattering.Space3)
  (W : Set PhyslibColdAtoms.Scattering.Space3) {α β α' : ℝ}
  (a : PhyslibColdAtoms.Scattering.KickSetting α) (b : PhyslibColdAtoms.Scattering.KickSetting β)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  (a' : PhyslibColdAtoms.Scattering.KickSetting α') (j : PhyslibQuantumMechanics.Bell.Click) :
  ∑ i, S.block s W a b x i j = ∑ i, S.block s W a' b x i j
```

### `PhyslibColdAtoms.Scattering.KickSelection.single`

One admitted station, with the other arm traced out. The auxiliary
pulse is arbitrary by `block_left` and provides no remote information.

```lean
def PhyslibColdAtoms.Scattering.KickSelection.single (S : PhyslibColdAtoms.Scattering.KickSelection)
  (s : PhyslibColdAtoms.Scattering.Space3) {α : ℝ} (a : PhyslibColdAtoms.Scattering.KickSetting α)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) (i : PhyslibQuantumMechanics.Bell.Click) : ℝ
```

Definition:

```lean
def single (i : Click) : ℝ :=
  ∑ j, S.block s (S.solo s) a (.nominal 0) x i j
```

### `PhyslibColdAtoms.Scattering.KickSelection.single_law`

Misses are included when only one station admits its atom.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.single_law (S : PhyslibColdAtoms.Scattering.KickSelection)
  (s : PhyslibColdAtoms.Scattering.Space3) {α : ℝ} (a : PhyslibColdAtoms.Scattering.KickSetting α)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) :
  (∀ (i : PhyslibQuantumMechanics.Bell.Click), 0 ≤ S.single s a x i) ∧
    ∑ i, S.single s a x i = PhyslibColdAtoms.Scattering.pairedWeight (S.solo s) x
```

### `PhyslibColdAtoms.Scattering.KickSelection.single_negative`

A lone admitted atom scores −1 only if detected.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.single_negative
  (S : PhyslibColdAtoms.Scattering.KickSelection) (s : PhyslibColdAtoms.Scattering.Space3) {α : ℝ}
  (a : PhyslibColdAtoms.Scattering.KickSetting α)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) :
  S.single s a x (some 1) ≤ 17 / 20 * PhyslibColdAtoms.Scattering.pairedWeight (S.solo s) x
```

### `PhyslibColdAtoms.Scattering.KickSelection.productAt`

Weighted product of the two local scores on a relative ladder.

```lean
def PhyslibColdAtoms.Scattering.KickSelection.productAt (S : PhyslibColdAtoms.Scattering.KickSelection)
  (s : PhyslibColdAtoms.Scattering.Space3) {α β : ℝ} (a : PhyslibColdAtoms.Scattering.KickSetting α)
  (b : PhyslibColdAtoms.Scattering.KickSetting β) (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  (k : PhyslibColdAtoms.Scattering.Space3) : ℝ
```

Definition:

```lean
def productAt (k : Space3) : ℝ :=
  clickProduct (kickClicks (S.pulse a (k + s)) (S.pulse b (k + -s)) (x k) (x (k + kickQ)))
```

### `PhyslibColdAtoms.Scattering.KickSelection.integrable_productAt`

Integrability of the local product score on a block of labels.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.integrable_productAt
  (S : PhyslibColdAtoms.Scattering.KickSelection) (s : PhyslibColdAtoms.Scattering.Space3)
  (W : Set PhyslibColdAtoms.Scattering.Space3) {α β : ℝ}
  (a : PhyslibColdAtoms.Scattering.KickSetting α) (b : PhyslibColdAtoms.Scattering.KickSetting β)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) :
  MeasureTheory.IntegrableOn (S.productAt s a b x) W MeasureTheory.volume
```

### `PhyslibColdAtoms.Scattering.KickSelection.block_product`

Integrating raw scores and taking the product score of the
integrated table give the same result.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.block_product
  (S : PhyslibColdAtoms.Scattering.KickSelection) (s : PhyslibColdAtoms.Scattering.Space3)
  (W : Set PhyslibColdAtoms.Scattering.Space3) {α β : ℝ}
  (a : PhyslibColdAtoms.Scattering.KickSetting α) (b : PhyslibColdAtoms.Scattering.KickSetting β)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) :
  PhyslibColdAtoms.Scattering.clickProduct (S.block s W a b x) =
    ∫ (k : PhyslibColdAtoms.Scattering.Space3) in W, S.productAt s a b x k
```

### `PhyslibColdAtoms.Scattering.KickSelection.blockScore`

The CHSH sum of the nine joint cells before division by any weight.

```lean
def PhyslibColdAtoms.Scattering.KickSelection.blockScore (S : PhyslibColdAtoms.Scattering.KickSelection)
  (s : PhyslibColdAtoms.Scattering.Space3) (W : Set PhyslibColdAtoms.Scattering.Space3)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  (a₀ : PhyslibColdAtoms.Scattering.KickSetting 0)
  (a₁ : PhyslibColdAtoms.Scattering.KickSetting (Real.pi / 2))
  (b₀ : PhyslibColdAtoms.Scattering.KickSetting (3 * Real.pi / 4))
  (b₁ : PhyslibColdAtoms.Scattering.KickSetting (5 * Real.pi / 4)) : ℝ
```

Definition:

```lean
def blockScore : ℝ :=
  clickProduct (S.block s W a₀ b₀ x) + clickProduct (S.block s W a₀ b₁ x) +
  clickProduct (S.block s W a₁ b₀ x) - clickProduct (S.block s W a₁ b₁ x)
```

### `PhyslibColdAtoms.Scattering.KickSelection.block_lower_of_pointwise`

Any affine bound in the input weight and squared mismatch passes
from individual ladders to the integrated detector table.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.block_lower_of_pointwise
  (S : PhyslibColdAtoms.Scattering.KickSelection) (s : PhyslibColdAtoms.Scattering.Space3)
  (W : Set PhyslibColdAtoms.Scattering.Space3) (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  (a₀ : PhyslibColdAtoms.Scattering.KickSetting 0)
  (a₁ : PhyslibColdAtoms.Scattering.KickSetting (Real.pi / 2))
  (b₀ : PhyslibColdAtoms.Scattering.KickSetting (3 * Real.pi / 4))
  (b₁ : PhyslibColdAtoms.Scattering.KickSetting (5 * Real.pi / 4)) {C F : ℝ}
  (h :
    ∀ (k : PhyslibColdAtoms.Scattering.Space3),
      C * PhyslibColdAtoms.Scattering.kickInput x k -
          F * PhyslibColdAtoms.Scattering.kickDefect x k ≤
        S.productAt s a₀ b₀ x k + S.productAt s a₀ b₁ x k + S.productAt s a₁ b₀ x k -
          S.productAt s a₁ b₁ x k) :
  C * PhyslibColdAtoms.Scattering.pairedWeight W x -
      F *
        ∫ (k : PhyslibColdAtoms.Scattering.Space3) in W,
          PhyslibColdAtoms.Scattering.kickDefect x k ≤
    S.blockScore s W x a₀ a₁ b₀ b₁
```

Hypotheses:

- `h : ∀ (k : PhyslibColdAtoms.Scattering.Space3), C * PhyslibColdAtoms.Scattering.kickInput x k - F * PhyslibColdAtoms.Scattering.kickDefect x k ≤ S.productAt s a₀ b₀ x k + S.productAt s a₀ b₁ x k + S.productAt s a₁ b₀ x k - S.productAt s a₁ b₁ x k`

### `PhyslibColdAtoms.Scattering.KickSelection.block_lower`

Different local frequencies are allowed in the two splitter estimates.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.block_lower
  (S : PhyslibColdAtoms.Scattering.KickSelection) (s : PhyslibColdAtoms.Scattering.Space3)
  (W : Set PhyslibColdAtoms.Scattering.Space3) (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  (a₀ : PhyslibColdAtoms.Scattering.KickSetting 0)
  (a₁ : PhyslibColdAtoms.Scattering.KickSetting (Real.pi / 2))
  (b₀ : PhyslibColdAtoms.Scattering.KickSetting (3 * Real.pi / 4))
  (b₁ : PhyslibColdAtoms.Scattering.KickSetting (5 * Real.pi / 4)) :
  2.0698 * PhyslibColdAtoms.Scattering.pairedWeight W x -
      2.555 *
        ∫ (k : PhyslibColdAtoms.Scattering.Space3) in W,
          PhyslibColdAtoms.Scattering.kickDefect x k ≤
    S.blockScore s W x a₀ a₁ b₀ b₁
```
