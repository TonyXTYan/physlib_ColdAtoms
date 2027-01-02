# Recoil when the number of scattered photons fluctuates

Module `PhyslibColdAtoms.Trap.RecoilCounts`, source [`PhyslibColdAtoms/Trap/RecoilCounts.lean`](../../../PhyslibColdAtoms/Trap/RecoilCounts.lean).

## Overview

At the centre of six equal beams the axial kick has mean zero.
A fluctuating number of these kicks gives the same axial variance
per unit time for any count law with the same mean rate, provided
the kick directions have no conditional covariance. In a single
travelling wave each absorption pushes in the same direction. The
count variance then contributes to the momentum variance.

## Key results

* `conditional_second` sums over all pairs of kicks, including the
  diagonal terms.
* `sum_second` averages over the number of photons.
* `balanced_variance` recovers the diffusion formula for six beams
  without a Poisson assumption on the number of events.
* `balanced_second` needs only a finite mean, even when the count
  distribution has no finite variance.
* `one_beam_variance` exhibits the count-noise term for directed kicks.

## Hypotheses

Each cycle includes absorption and isotropic spontaneous emission.
Conditional on n events, each axial kick has mean m and variance v,
and distinct kicks have zero covariance. Freeze the rates and the
distribution of directions during the interval. The calculation
allows arbitrary count statistics with the indicated finite moments.

### `PhyslibColdAtoms.Doppler.Recoil.second`

Raw second moment of the sum of n kicks.

```lean
def PhyslibColdAtoms.Doppler.Recoil.second (m v : ℝ) (n : ℕ) : ℝ
```

Definition:

```lean
def second (m v : ℝ) (n : ℕ) : ℝ :=
  n * (v + m ^ 2) + n * ((n : ℝ) - 1) * m ^ 2
```

### `PhyslibColdAtoms.Doppler.Recoil.conditional_second`

If the conditional second moments have this diagonal and common
off-diagonal, their sum is the second moment of the total impulse.

```lean
theorem PhyslibColdAtoms.Doppler.Recoil.conditional_second {n : ℕ} (m v : ℝ) (moment : Fin n → Fin n → ℝ)
  (hm : ∀ (i j : Fin n), moment i j = m ^ 2 + if i = j then v else 0) :
  ∑ i, ∑ j, moment i j = PhyslibColdAtoms.Doppler.Recoil.second m v n
```

Hypotheses:

- `hm : ∀ (i j : Fin n), moment i j = m ^ 2 + if i = j then v else 0`

### `PhyslibColdAtoms.Doppler.Recoil.variance`

Impulse variance for count mean μ and second factorial moment F.

```lean
def PhyslibColdAtoms.Doppler.Recoil.variance (m v μ F : ℝ) : ℝ
```

Definition:

```lean
def variance (m v μ F : ℝ) := μ * v + (F + μ - μ ^ 2) * m ^ 2
```

### `PhyslibColdAtoms.Doppler.Recoil.sum_mean`

Mean impulse, allowing an arbitrary distribution of the event count.

```lean
theorem PhyslibColdAtoms.Doppler.Recoil.sum_mean {P : ℕ → ℝ} {μ : ℝ} (m : ℝ)
  (hμ : HasSum (fun n => P n * ↑n) μ) : HasSum (fun n => P n * (↑n * m)) (μ * m)
```

Hypotheses:

- `hμ : HasSum (fun n => P n * ↑n) μ`

### `PhyslibColdAtoms.Doppler.Recoil.sum_second`

Average the conditional second moments before subtracting the squared mean.

```lean
theorem PhyslibColdAtoms.Doppler.Recoil.sum_second {P : ℕ → ℝ} {μ F : ℝ} (m v : ℝ)
  (hμ : HasSum (fun n => P n * ↑n) μ) (hF : HasSum (fun n => P n * (↑n * (↑n - 1))) F) :
  HasSum (fun n => P n * PhyslibColdAtoms.Doppler.Recoil.second m v n)
    (PhyslibColdAtoms.Doppler.Recoil.variance m v μ F + (μ * m) ^ 2)
```

Hypotheses:

- `hμ : HasSum (fun n => P n * ↑n) μ`
- `hF : HasSum (fun n => P n * (↑n * (↑n - 1))) F`

### `PhyslibColdAtoms.Doppler.Recoil.balanced`

Axial second moment of a single kick at the centre of six equal beams.

```lean
def PhyslibColdAtoms.Doppler.Recoil.balanced (q : ℝ) : ℝ
```

Definition:

```lean
def balanced (q : ℝ) := (kick q 1 0 + kick q (-1) 0 + 4 * kick q 0 0) / 6
```

### `PhyslibColdAtoms.Doppler.Recoil.balanced_eq`

For zero mean recoil, absorption and emission each contribute one third of q².

```lean
theorem PhyslibColdAtoms.Doppler.Recoil.balanced_eq (q : ℝ) :
  PhyslibColdAtoms.Doppler.Recoil.balanced q = 2 / 3 * q ^ 2
```

### `PhyslibColdAtoms.Doppler.Recoil.balanced_variance`

Here q = ħk. The mean axial kick vanishes, so only the expected count
enters. F may describe either enhanced or suppressed count fluctuations.

```lean
theorem PhyslibColdAtoms.Doppler.Recoil.balanced_variance (ħ k Γ Δ s T F : ℝ) :
  PhyslibColdAtoms.Doppler.Recoil.variance 0 (PhyslibColdAtoms.Doppler.Recoil.balanced (ħ * k))
      (6 * PhyslibColdAtoms.Doppler.restRate Γ Δ s * T) F =
    PhyslibColdAtoms.Doppler.diffusion ħ k Γ Δ s * T
```

### `PhyslibColdAtoms.Doppler.Recoil.balanced_second`

Summing the balanced second moment only requires a finite mean count.
The squared impulse has finite expectation even for counts of infinite variance.

```lean
theorem PhyslibColdAtoms.Doppler.Recoil.balanced_second {P : ℕ → ℝ} (ħ k Γ Δ s T : ℝ)
  (hμ : HasSum (fun n => P n * ↑n) (6 * PhyslibColdAtoms.Doppler.restRate Γ Δ s * T)) :
  HasSum
    (fun n =>
      P n *
        PhyslibColdAtoms.Doppler.Recoil.second 0 (PhyslibColdAtoms.Doppler.Recoil.balanced (ħ * k))
          n)
    (PhyslibColdAtoms.Doppler.diffusion ħ k Γ Δ s * T)
```

Hypotheses:

- `hμ : HasSum (fun n => P n * ↑n) (6 * PhyslibColdAtoms.Doppler.restRate Γ Δ s * T)`

### `PhyslibColdAtoms.Doppler.Recoil.one_beam_variance`

In a single beam the mean is q and emission supplies the conditional
variance q²/3. The remaining contribution is q² times the count variance.

```lean
theorem PhyslibColdAtoms.Doppler.Recoil.one_beam_variance (q μ F : ℝ) :
  PhyslibColdAtoms.Doppler.Recoil.variance q (PhyslibColdAtoms.Doppler.kick q 1 0 - q ^ 2) μ F =
    q ^ 2 * (μ / 3 + (F + μ - μ ^ 2))
```
