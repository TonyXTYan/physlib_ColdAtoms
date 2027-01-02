# Angular discretisation of a recoil record

Module `PhyslibColdAtoms.Trap.AngularRecoil`, source [`PhyslibColdAtoms/Trap/AngularRecoil.lean`](../../../PhyslibColdAtoms/Trap/AngularRecoil.lean).

## Overview

Replace a uniform emission cosine on [−1,1] by the directions −1, 0, 1
with probabilities 1/6, 2/3, 1/6. The three directions integrate cubic
responses exactly. For a general record, apply the comparison to the
conditional probability of the event given the next emission cosine,
including all subsequent kicks and readout. This avoids any smoothness
assumption on the indicator of the event itself.

## Key results

* `quartic_bias` gives a response on which moment matching fails.
* `angular_error` charges a fourth-order remainder on both laws.
* `record_error` accumulates these errors over a bounded number of emissions.
* `budget_152` gives an example at a shift of 1/4500 per unit cosine.

## Hypotheses

The conditional response at every history must satisfy the stated
cubic approximation with remainder bounded by K times the fourth power
of the shift. This bound needs separate justification for each model.
The bound is for a fixed maximum number of kicks. A truncation in the
number of emissions needs a separate estimate on discarded paths.

### `PhyslibColdAtoms.Doppler.Recoil.isotropic`

Isotropic axial average.

```lean
def PhyslibColdAtoms.Doppler.Recoil.isotropic (f : ℝ → ℝ) : ℝ
```

Definition:

```lean
def isotropic (f : ℝ → ℝ) : ℝ := (∫ x in (-1 : ℝ)..1, f x) / 2
```

### `PhyslibColdAtoms.Doppler.Recoil.threePoint`

Three-point law with the same first three moments as the uniform cosine.

```lean
def PhyslibColdAtoms.Doppler.Recoil.threePoint (f : ℝ → ℝ) : ℝ
```

Definition:

```lean
def threePoint (f : ℝ → ℝ) : ℝ := (f (-1) + 4 * f 0 + f 1) / 6
```

### `PhyslibColdAtoms.Doppler.Recoil.cubic_exact`

All terms through order three agree, even around a nonzero offset.

```lean
theorem PhyslibColdAtoms.Doppler.Recoil.cubic_exact (a b c d : ℝ) :
  (PhyslibColdAtoms.Doppler.Recoil.isotropic fun x => a + b * x + c * x ^ 2 + d * x ^ 3) =
    PhyslibColdAtoms.Doppler.Recoil.threePoint fun x => a + b * x + c * x ^ 2 + d * x ^ 3
```

### `PhyslibColdAtoms.Doppler.Recoil.quartic_bias`

The bounded score x⁴ has means 1/3 and 1/5, respectively.

```lean
theorem PhyslibColdAtoms.Doppler.Recoil.quartic_bias :
  ((PhyslibColdAtoms.Doppler.Recoil.threePoint fun x => x ^ 4) -
      PhyslibColdAtoms.Doppler.Recoil.isotropic fun x => x ^ 4) =
    2 / 15
```

### `PhyslibColdAtoms.Doppler.Recoil.CubicControl`

A uniform approximation in the emitted direction. The coefficients
may absorb powers of the recoil and depend on the history.

```lean
def PhyslibColdAtoms.Doppler.Recoil.CubicControl (f : ℝ → ℝ) (R : ℝ) : Prop
```

Definition:

```lean
def CubicControl (f : ℝ → ℝ) (R : ℝ) : Prop :=
  Continuous f ∧ ∃ a b c d : ℝ, ∀ x ∈ Set.Icc (-1:ℝ) 1,
    |f x - (a + b*x + c*x^2 + d*x^3)| ≤ R * x^4
```

### `PhyslibColdAtoms.Doppler.Recoil.angular_error`

If the continuation value has a cubic approximation, the two
averaged errors cost at most R/5 and R/3.

```lean
theorem PhyslibColdAtoms.Doppler.Recoil.angular_error {f : ℝ → ℝ} {R : ℝ}
  (hf : PhyslibColdAtoms.Doppler.Recoil.CubicControl f R) :
  |PhyslibColdAtoms.Doppler.Recoil.isotropic f - PhyslibColdAtoms.Doppler.Recoil.threePoint f| ≤
    8 / 15 * R
```

Hypotheses:

- `hf : PhyslibColdAtoms.Doppler.Recoil.CubicControl f R`

### `PhyslibColdAtoms.Doppler.Recoil.shifted_control`

On input shift p and kick q(a − x), a local cubic approximation
around p + qa gives the required control for the direction x.

```lean
theorem PhyslibColdAtoms.Doppler.Recoil.shifted_control {f : ℝ → ℝ} {p q a K : ℝ} (hf : Continuous f)
  (h :
    ∃ b c d,
      ∀ (y : ℝ),
        |y| ≤ |q| →
          |f (p + q * a + y) - (f (p + q * a) + b * y + c * y ^ 2 + d * y ^ 3)| ≤ K * y ^ 4) :
  PhyslibColdAtoms.Doppler.Recoil.CubicControl (fun x => f (p + q * (a - x))) (K * q ^ 4)
```

Hypotheses:

- `hf : Continuous f`
- `h : ∃ b c d, ∀ (y : ℝ), |y| ≤ |q| → |f (p + q * a + y) - (f (p + q * a) + b * y + c * y ^ 2 + d * y ^ 3)| ≤ K * y ^ 4`

### `PhyslibColdAtoms.Doppler.Recoil.record_error`

At each remaining horizon the state may store all previous outcomes.
F and G are the conditional scores after choosing the next angle under
the two laws. The stability condition holds for a common deterministic
state update, or any common probability mixture of such updates.

```lean
theorem PhyslibColdAtoms.Doppler.Recoil.record_error.{u_1} {S : Type u_1} {V W : ℕ → S → ℝ}
  {F G : ℕ → S → ℝ → ℝ} {K q : ℝ} (h₀ : ∀ (s : S), V 0 s = W 0 s)
  (hv : ∀ (n : ℕ) (s : S), V (n + 1) s = PhyslibColdAtoms.Doppler.Recoil.isotropic (F n s))
  (hw : ∀ (n : ℕ) (s : S), W (n + 1) s = PhyslibColdAtoms.Doppler.Recoil.threePoint (G n s))
  (hc : ∀ (n : ℕ) (s : S), PhyslibColdAtoms.Doppler.Recoil.CubicControl (F n s) (K * q ^ 4))
  (hs :
    ∀ (n : ℕ) (B : ℝ),
      (∀ (s : S), |V n s - W n s| ≤ B) → ∀ (s : S), ∀ x ∈ Set.Icc (-1) 1, |F n s x - G n s x| ≤ B)
  (m : ℕ) (s : S) : |V m s - W m s| ≤ ↑m * (8 / 15 * (K * q ^ 4))
```

Hypotheses:

- `h₀ : ∀ (s : S), V 0 s = W 0 s`
- `hv : ∀ (n : ℕ) (s : S), V (n + 1) s = PhyslibColdAtoms.Doppler.Recoil.isotropic (F n s)`
- `hw : ∀ (n : ℕ) (s : S), W (n + 1) s = PhyslibColdAtoms.Doppler.Recoil.threePoint (G n s)`
- `hc : ∀ (n : ℕ) (s : S), PhyslibColdAtoms.Doppler.Recoil.CubicControl (F n s) (K * q ^ 4)`
- `hs : ∀ (n : ℕ) (B : ℝ), (∀ (s : S), |V n s - W n s| ≤ B) → ∀ (s : S), ∀ x ∈ Set.Icc (-1) 1, |F n s x - G n s x| ≤ B`

### `PhyslibColdAtoms.Doppler.Recoil.budget_152`

One example of the angular error budget. It requires the indicated
fourth-order control on the response at every step.

```lean
theorem PhyslibColdAtoms.Doppler.Recoil.budget_152 {K q : ℝ} (hK : K ≤ 1000000) (hq : |q| ≤ 1 / 4500) :
  152 * (8 / 15 * (K * q ^ 4)) < 1 / 5000000
```

Hypotheses:

- `hK : K ≤ 1000000`
- `hq : |q| ≤ 1 / 4500`
