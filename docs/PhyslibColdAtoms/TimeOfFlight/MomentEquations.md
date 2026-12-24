# A released cloud with quantum pressure, in terms of a few averages

Module `PhyslibColdAtoms.TimeOfFlight.MomentEquations`, source [`PhyslibColdAtoms/TimeOfFlight/MomentEquations.lean`](../../../PhyslibColdAtoms/TimeOfFlight/MomentEquations.lean).

## Overview

Six averages describe the size of a released cloud: along each axis the mean square `Wᵢ = ∫ xᵢ² n` and
the outward current `Sᵢ = ∫ xᵢ jᵢ`. With `Tᵢ` the kinetic energy along axis `i` and `I` the interaction
energy they obey `Ẇᵢ = 2Sᵢ` and `m Ṡᵢ = 2Tᵢ + I`, with `∑ Tᵢ + I` fixed (`TimeOfFlight/Virial`). These
equations are not closed, since they leave open how the energy is shared. This file shows that they
still pin the cloud to the scaling solution, up to an error in proportion to one number: the energy
`η` that the cloud has above the Thomas-Fermi energy at the start. It holds nothing but calculus.

**First step.** Let `Kᵢ` be the kinetic energy in the frame that moves with the scaling flow, and `P` the
excess of trap and interaction energy in that frame. Both are positive, and
`d/dt (∑ Kᵢ + P) = -2 ∑ (ḃᵢ/bᵢ) Kᵢ - (∑ ḃᵢ/bᵢ) P`, so their sum never exceeds `η`, and it falls as
`1/G²` when `G` grows no faster than any axis (`excess_le`).

**Second step.** The deviation `zᵢ = ½mωᵢ² Wᵢ/bᵢ² - μN/7` of each mean square obeys a linear equation
that is driven by `2Kᵢ + P` alone. Its energy bounds the deviation at all times (`deviation_le`).

### `PhyslibColdAtoms.TimeOfFlight.Moments`

The averages of a released cloud. `u` stands for `μN/7`, so that `5u` is the Thomas-Fermi energy.
`kinetic` says that the kinetic energy in the moving frame is not negative, `potential` that trap and
interaction energy in that frame are not below the Thomas-Fermi value.

```lean
structure PhyslibColdAtoms.TimeOfFlight.Moments (ω : Fin 3 → ℝ) (b v : ℝ → Fin 3 → ℝ) (m u E : ℝ)
  (W S T : ℝ → Fin 3 → ℝ) (I : ℝ → ℝ) : Prop
```

Definition:

```lean
structure Moments (ω : Fin 3 → ℝ) (b v : ℝ → Fin 3 → ℝ) (m u E : ℝ) (W S T : ℝ → Fin 3 → ℝ)
    (I : ℝ → ℝ) : Prop where
  dW : ∀ t i, HasDerivAt (fun t => W t i) (2 * S t i) t
  dS : ∀ t i, HasDerivAt (fun t => S t i) ((2 * T t i + I t) / m) t
  energy : ∀ t, ∑ i, T t i + I t = E
  kinetic : ∀ t i, 0 ≤ T t i - m * (v t i / b t i) * S t i + m / 2 * (v t i / b t i) ^ 2 * W t i
  potential : ∀ t, 0 ≤ ∑ i, m / 2 * (ω i ^ 2 / (b t i ^ 2 * ∏ j, b t j)) * W t i + I t -
    5 * u / ∏ j, b t j
```

### `PhyslibColdAtoms.TimeOfFlight.relKinetic`

Kinetic energy along axis `i` in the frame of the scaling flow.

```lean
def PhyslibColdAtoms.TimeOfFlight.relKinetic (b v : ℝ → Fin 3 → ℝ) (m : ℝ) (W S T : ℝ → Fin 3 → ℝ)
  (t : ℝ) (i : Fin 3) : ℝ
```

Definition:

```lean
noncomputable def relKinetic (t : ℝ) (i : Fin 3) : ℝ :=
  T t i - m * (v t i / b t i) * S t i + m / 2 * (v t i / b t i) ^ 2 * W t i
```

### `PhyslibColdAtoms.TimeOfFlight.relPotential`

Trap and interaction energy in that frame, above the Thomas-Fermi value.

```lean
def PhyslibColdAtoms.TimeOfFlight.relPotential (ω : Fin 3 → ℝ) (b : ℝ → Fin 3 → ℝ) (m u : ℝ)
  (W : ℝ → Fin 3 → ℝ) (I : ℝ → ℝ) (t : ℝ) : ℝ
```

Definition:

```lean
noncomputable def relPotential (t : ℝ) : ℝ :=
  ∑ i, m / 2 * (ω i ^ 2 / (b t i ^ 2 * ∏ j, b t j)) * W t i + I t - 5 * u / ∏ j, b t j
```

### `PhyslibColdAtoms.TimeOfFlight.excess`

The sum of both, `∑ Kᵢ + P`.

```lean
def PhyslibColdAtoms.TimeOfFlight.excess (ω : Fin 3 → ℝ) (b v : ℝ → Fin 3 → ℝ) (m u : ℝ)
  (W S T : ℝ → Fin 3 → ℝ) (I : ℝ → ℝ) (t : ℝ) : ℝ
```

Definition:

```lean
noncomputable def excess (t : ℝ) : ℝ := ∑ i, relKinetic b v m W S T t i + relPotential ω b m u W I t
```

### `PhyslibColdAtoms.TimeOfFlight.deviation`

The deviation `zᵢ` of the mean square along axis `i`, as an energy.

```lean
def PhyslibColdAtoms.TimeOfFlight.deviation (ω : Fin 3 → ℝ) (b : ℝ → Fin 3 → ℝ) (m u : ℝ)
  (W : ℝ → Fin 3 → ℝ) (t : ℝ) (i : Fin 3) : ℝ
```

Definition:

```lean
noncomputable def deviation (t : ℝ) (i : Fin 3) : ℝ := m / 2 * ω i ^ 2 * W t i / b t i ^ 2 - u
```

### `PhyslibColdAtoms.TimeOfFlight.drift`

The current `mωᵢ(Sᵢ - (ḃᵢ/bᵢ)Wᵢ)/bᵢ` that belongs to it.

```lean
def PhyslibColdAtoms.TimeOfFlight.drift (ω : Fin 3 → ℝ) (b v : ℝ → Fin 3 → ℝ) (m : ℝ)
  (W S : ℝ → Fin 3 → ℝ) (t : ℝ) (i : Fin 3) : ℝ
```

Definition:

```lean
noncomputable def drift (t : ℝ) (i : Fin 3) : ℝ :=
  m * ω i * (S t i - v t i / b t i * W t i) / b t i
```

### `PhyslibColdAtoms.TimeOfFlight.deviationEnergy`

The energy of the deviations.

```lean
def PhyslibColdAtoms.TimeOfFlight.deviationEnergy (ω : Fin 3 → ℝ) (b v : ℝ → Fin 3 → ℝ) (m u : ℝ)
  (W S : ℝ → Fin 3 → ℝ) (t : ℝ) : ℝ
```

Definition:

```lean
noncomputable def deviationEnergy (t : ℝ) : ℝ :=
  1 / 2 * ∑ i, drift ω b v m W S t i ^ 2 +
    ((∑ i, deviation ω b m u W t i) ^ 2 + 2 * ∑ i, deviation ω b m u W t i ^ 2) / (2 * ∏ j, b t j)
```

## A. The excess energy falls

### `PhyslibColdAtoms.TimeOfFlight.Moments.relKinetic_nonneg`

```lean
theorem PhyslibColdAtoms.TimeOfFlight.Moments.relKinetic_nonneg {ω : Fin 3 → ℝ} {b v : ℝ → Fin 3 → ℝ}
  {m u E : ℝ} {W S T : ℝ → Fin 3 → ℝ} {I : ℝ → ℝ}
  (hM : PhyslibColdAtoms.TimeOfFlight.Moments ω b v m u E W S T I) (t : ℝ) (i : Fin 3) :
  0 ≤ PhyslibColdAtoms.TimeOfFlight.relKinetic b v m W S T t i
```

Hypotheses:

- `hM : PhyslibColdAtoms.TimeOfFlight.Moments ω b v m u E W S T I`

### `PhyslibColdAtoms.TimeOfFlight.Moments.relPotential_nonneg`

```lean
theorem PhyslibColdAtoms.TimeOfFlight.Moments.relPotential_nonneg {ω : Fin 3 → ℝ} {b v : ℝ → Fin 3 → ℝ}
  {m u E : ℝ} {W S T : ℝ → Fin 3 → ℝ} {I : ℝ → ℝ}
  (hM : PhyslibColdAtoms.TimeOfFlight.Moments ω b v m u E W S T I) (t : ℝ) :
  0 ≤ PhyslibColdAtoms.TimeOfFlight.relPotential ω b m u W I t
```

Hypotheses:

- `hM : PhyslibColdAtoms.TimeOfFlight.Moments ω b v m u E W S T I`

### `PhyslibColdAtoms.TimeOfFlight.Moments.hasDerivAt_rate`

```lean
theorem PhyslibColdAtoms.TimeOfFlight.Moments.hasDerivAt_rate {ω : Fin 3 → ℝ} {b v : ℝ → Fin 3 → ℝ}
  (h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v) (t : ℝ) (i : Fin 3) :
  HasDerivAt (fun t => v t i / b t i) (ω i ^ 2 / (b t i ^ 2 * ∏ j, b t j) - (v t i / b t i) ^ 2) t
```

Hypotheses:

- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v`

### `PhyslibColdAtoms.TimeOfFlight.Moments.hasDerivAt_inv_volume`

```lean
theorem PhyslibColdAtoms.TimeOfFlight.Moments.hasDerivAt_inv_volume {ω : Fin 3 → ℝ} {b v : ℝ → Fin 3 → ℝ}
  (h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v) (t : ℝ) :
  HasDerivAt (fun t => 1 / ∏ j, b t j) ((-∑ j, v t j / b t j) * (1 / ∏ j, b t j)) t
```

Hypotheses:

- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v`

### `PhyslibColdAtoms.TimeOfFlight.Moments.hasDerivAt_pull`

```lean
theorem PhyslibColdAtoms.TimeOfFlight.Moments.hasDerivAt_pull {ω : Fin 3 → ℝ} {b v : ℝ → Fin 3 → ℝ}
  (h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v) (t : ℝ) (i : Fin 3) :
  HasDerivAt (fun t => ω i ^ 2 / (b t i ^ 2 * ∏ j, b t j))
    (-(2 * (v t i / b t i) + ∑ j, v t j / b t j) * (ω i ^ 2 / (b t i ^ 2 * ∏ j, b t j))) t
```

Hypotheses:

- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v`

### `PhyslibColdAtoms.TimeOfFlight.Moments.hasDerivAt_excess`

**The balance of the excess energy.**

```lean
theorem PhyslibColdAtoms.TimeOfFlight.Moments.hasDerivAt_excess {ω : Fin 3 → ℝ} {b v : ℝ → Fin 3 → ℝ}
  {m u E : ℝ} {W S T : ℝ → Fin 3 → ℝ} {I : ℝ → ℝ}
  (hM : PhyslibColdAtoms.TimeOfFlight.Moments ω b v m u E W S T I)
  (h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v) (hm : 0 < m) (t : ℝ) :
  HasDerivAt (PhyslibColdAtoms.TimeOfFlight.excess ω b v m u W S T I)
    (-(2 * ∑ i, v t i / b t i * PhyslibColdAtoms.TimeOfFlight.relKinetic b v m W S T t i) -
      (∑ i, v t i / b t i) * PhyslibColdAtoms.TimeOfFlight.relPotential ω b m u W I t)
    t
```

Hypotheses:

- `hM : PhyslibColdAtoms.TimeOfFlight.Moments ω b v m u E W S T I`
- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v`
- `hm : 0 < m`

### `PhyslibColdAtoms.TimeOfFlight.Moments.excess_le`

**The quantum pressure cannot build up**: `G² (∑ Kᵢ + P) ≤ η` at all later times.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.Moments.excess_le {ω : Fin 3 → ℝ} {b v : ℝ → Fin 3 → ℝ} {m u E : ℝ}
  {W S T : ℝ → Fin 3 → ℝ} {I G G' L L' : ℝ → ℝ}
  (hM : PhyslibColdAtoms.TimeOfFlight.Moments ω b v m u E W S T I)
  (h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v) (hm : 0 < m) {t : ℝ} (ht : 0 ≤ t)
  (hC : PhyslibColdAtoms.TimeOfFlight.Comparison ω b v G G' L L') :
  G t ^ 2 * PhyslibColdAtoms.TimeOfFlight.excess ω b v m u W S T I t ≤
    PhyslibColdAtoms.TimeOfFlight.excess ω b v m u W S T I 0
```

Hypotheses:

- `hM : PhyslibColdAtoms.TimeOfFlight.Moments ω b v m u E W S T I`
- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v`
- `hm : 0 < m`
- `ht : 0 ≤ t`
- `hC : PhyslibColdAtoms.TimeOfFlight.Comparison ω b v G G' L L'`

## B. The deviation of the mean squares

### `PhyslibColdAtoms.TimeOfFlight.Moments.hasDerivAt_deviation`

```lean
theorem PhyslibColdAtoms.TimeOfFlight.Moments.hasDerivAt_deviation {ω : Fin 3 → ℝ} {b v : ℝ → Fin 3 → ℝ}
  {m u E : ℝ} {W S T : ℝ → Fin 3 → ℝ} {I : ℝ → ℝ}
  (hM : PhyslibColdAtoms.TimeOfFlight.Moments ω b v m u E W S T I)
  (h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v) (t : ℝ) (i : Fin 3) :
  HasDerivAt (fun t => PhyslibColdAtoms.TimeOfFlight.deviation ω b m u W t i)
    (ω i / b t i * PhyslibColdAtoms.TimeOfFlight.drift ω b v m W S t i) t
```

Hypotheses:

- `hM : PhyslibColdAtoms.TimeOfFlight.Moments ω b v m u E W S T I`
- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v`

### `PhyslibColdAtoms.TimeOfFlight.Moments.hasDerivAt_drift`

What drives the deviation is `2Kᵢ + P`, and nothing else.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.Moments.hasDerivAt_drift {ω : Fin 3 → ℝ} {b v : ℝ → Fin 3 → ℝ}
  {m u E : ℝ} {W S T : ℝ → Fin 3 → ℝ} {I : ℝ → ℝ}
  (hM : PhyslibColdAtoms.TimeOfFlight.Moments ω b v m u E W S T I)
  (h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v) (hm : 0 < m) (t : ℝ) (i : Fin 3) :
  HasDerivAt (fun t => PhyslibColdAtoms.TimeOfFlight.drift ω b v m W S t i)
    (ω i / b t i *
        (2 * PhyslibColdAtoms.TimeOfFlight.relKinetic b v m W S T t i +
            PhyslibColdAtoms.TimeOfFlight.relPotential ω b m u W I t -
          (∑ j, PhyslibColdAtoms.TimeOfFlight.deviation ω b m u W t j +
              2 * PhyslibColdAtoms.TimeOfFlight.deviation ω b m u W t i) *
            (1 / ∏ j, b t j)) -
      v t i / b t i * PhyslibColdAtoms.TimeOfFlight.drift ω b v m W S t i)
    t
```

Hypotheses:

- `hM : PhyslibColdAtoms.TimeOfFlight.Moments ω b v m u E W S T I`
- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v`
- `hm : 0 < m`

### `PhyslibColdAtoms.TimeOfFlight.Moments.hasDerivAt_deviationEnergy`

**The balance of the energy of the deviations.**

```lean
theorem PhyslibColdAtoms.TimeOfFlight.Moments.hasDerivAt_deviationEnergy {ω : Fin 3 → ℝ}
  {b v : ℝ → Fin 3 → ℝ} {m u E : ℝ} {W S T : ℝ → Fin 3 → ℝ} {I : ℝ → ℝ}
  (hM : PhyslibColdAtoms.TimeOfFlight.Moments ω b v m u E W S T I)
  (h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v) (hm : 0 < m) (t : ℝ) :
  HasDerivAt (PhyslibColdAtoms.TimeOfFlight.deviationEnergy ω b v m u W S)
    (∑ i,
          ω i / b t i * PhyslibColdAtoms.TimeOfFlight.drift ω b v m W S t i *
            (2 * PhyslibColdAtoms.TimeOfFlight.relKinetic b v m W S T t i +
              PhyslibColdAtoms.TimeOfFlight.relPotential ω b m u W I t) -
        ∑ i, v t i / b t i * PhyslibColdAtoms.TimeOfFlight.drift ω b v m W S t i ^ 2 -
      (∑ i, v t i / b t i) *
        (((∑ i, PhyslibColdAtoms.TimeOfFlight.deviation ω b m u W t i) ^ 2 +
            2 * ∑ i, PhyslibColdAtoms.TimeOfFlight.deviation ω b m u W t i ^ 2) /
          (2 * ∏ j, b t j)))
    t
```

Hypotheses:

- `hM : PhyslibColdAtoms.TimeOfFlight.Moments ω b v m u E W S T I`
- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v`
- `hm : 0 < m`

### `PhyslibColdAtoms.TimeOfFlight.Moments.sqrt_le_of_slope`

A quantity `q ≥ 0` with `q̇ ≤ 2c L' √q` has `√q ≤ √q(0) + cL`.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.Moments.sqrt_le_of_slope {q q' L L' : ℝ → ℝ} {c t : ℝ} (hc : 0 ≤ c)
  (ht : 0 ≤ t) (hq : ContinuousOn q (Set.Icc 0 t)) (hL : ContinuousOn L (Set.Icc 0 t))
  (dq : ∀ s ∈ Set.Ioo 0 t, HasDerivAt q (q' s) s) (dL : ∀ s ∈ Set.Ioo 0 t, HasDerivAt L (L' s) s)
  (h0 : ∀ s ∈ Set.Icc 0 t, 0 ≤ q s) (hL' : ∀ s ∈ Set.Ioo 0 t, 0 ≤ L' s)
  (h : ∀ s ∈ Set.Ioo 0 t, q' s ≤ 2 * c * L' s * √(q s)) : √(q t) ≤ √(q 0) + c * (L t - L 0)
```

Hypotheses:

- `hc : 0 ≤ c`
- `ht : 0 ≤ t`
- `hq : ContinuousOn q (Set.Icc 0 t)`
- `hL : ContinuousOn L (Set.Icc 0 t)`
- `dq : ∀ s ∈ Set.Ioo 0 t, HasDerivAt q (q' s) s`
- `dL : ∀ s ∈ Set.Ioo 0 t, HasDerivAt L (L' s) s`
- `h0 : ∀ s ∈ Set.Icc 0 t, 0 ≤ q s`
- `hL' : ∀ s ∈ Set.Ioo 0 t, 0 ≤ L' s`
- `h : ∀ s ∈ Set.Ioo 0 t, q' s ≤ 2 * c * L' s * √(q s)`

### `PhyslibColdAtoms.TimeOfFlight.Moments.deviationEnergy_nonneg`

```lean
theorem PhyslibColdAtoms.TimeOfFlight.Moments.deviationEnergy_nonneg {ω : Fin 3 → ℝ} {b v : ℝ → Fin 3 → ℝ}
  {m u : ℝ} {W S : ℝ → Fin 3 → ℝ} (h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v) (t : ℝ) :
  0 ≤ PhyslibColdAtoms.TimeOfFlight.deviationEnergy ω b v m u W S t
```

Hypotheses:

- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v`

### `PhyslibColdAtoms.TimeOfFlight.Moments.sum_drift_sq_le`

```lean
theorem PhyslibColdAtoms.TimeOfFlight.Moments.sum_drift_sq_le {ω : Fin 3 → ℝ} {b v : ℝ → Fin 3 → ℝ}
  {m u : ℝ} {W S : ℝ → Fin 3 → ℝ} (h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v) (t : ℝ) :
  ∑ i, PhyslibColdAtoms.TimeOfFlight.drift ω b v m W S t i ^ 2 ≤
    2 * PhyslibColdAtoms.TimeOfFlight.deviationEnergy ω b v m u W S t
```

Hypotheses:

- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v`

### `PhyslibColdAtoms.TimeOfFlight.Moments.slope_nonneg`

```lean
theorem PhyslibColdAtoms.TimeOfFlight.Moments.slope_nonneg {ω : Fin 3 → ℝ} {b v : ℝ → Fin 3 → ℝ}
  {G G' L L' : ℝ → ℝ} (h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v)
  (hω : ∀ (i : Fin 3), 0 < ω i) (hC : PhyslibColdAtoms.TimeOfFlight.Comparison ω b v G G' L L')
  {t : ℝ} (ht : 0 < t) : 0 ≤ L' t
```

Hypotheses:

- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v`
- `hω : ∀ (i : Fin 3), 0 < ω i`
- `hC : PhyslibColdAtoms.TimeOfFlight.Comparison ω b v G G' L L'`
- `ht : 0 < t`

### `PhyslibColdAtoms.TimeOfFlight.Moments.sqrt_deviationEnergy_le`

The energy of the deviations stays of the order of `η²`.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.Moments.sqrt_deviationEnergy_le {ω : Fin 3 → ℝ} {b v : ℝ → Fin 3 → ℝ}
  {m u E : ℝ} {W S T : ℝ → Fin 3 → ℝ} {I G G' L L' : ℝ → ℝ}
  (hM : PhyslibColdAtoms.TimeOfFlight.Moments ω b v m u E W S T I)
  (h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v) (hω : ∀ (i : Fin 3), 0 < ω i) (hm : 0 < m)
  (hC : PhyslibColdAtoms.TimeOfFlight.Comparison ω b v G G' L L') {t : ℝ} (ht : 0 ≤ t) :
  √(G t ^ 2 * PhyslibColdAtoms.TimeOfFlight.deviationEnergy ω b v m u W S t) ≤
    √(PhyslibColdAtoms.TimeOfFlight.deviationEnergy ω b v m u W S 0) +
      √2 * PhyslibColdAtoms.TimeOfFlight.excess ω b v m u W S T I 0 * L t
```

Hypotheses:

- `hM : PhyslibColdAtoms.TimeOfFlight.Moments ω b v m u E W S T I`
- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v`
- `hω : ∀ (i : Fin 3), 0 < ω i`
- `hm : 0 < m`
- `hC : PhyslibColdAtoms.TimeOfFlight.Comparison ω b v G G' L L'`
- `ht : 0 ≤ t`

### `PhyslibColdAtoms.TimeOfFlight.Moments.abs_slope_le`

The slope of the deviation.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.Moments.abs_slope_le {ω : Fin 3 → ℝ} {b v : ℝ → Fin 3 → ℝ} {m u E : ℝ}
  {W S T : ℝ → Fin 3 → ℝ} {I G G' L L' : ℝ → ℝ}
  (hM : PhyslibColdAtoms.TimeOfFlight.Moments ω b v m u E W S T I)
  (h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v) (hω : ∀ (i : Fin 3), 0 < ω i) (hm : 0 < m)
  (hC : PhyslibColdAtoms.TimeOfFlight.Comparison ω b v G G' L L') {s : ℝ} (hs : 0 < s) (i : Fin 3) :
  |ω i / b s i * PhyslibColdAtoms.TimeOfFlight.drift ω b v m W S s i| ≤
    √2 * √(PhyslibColdAtoms.TimeOfFlight.deviationEnergy ω b v m u W S 0) * L' s +
      PhyslibColdAtoms.TimeOfFlight.excess ω b v m u W S T I 0 * (2 * L s * L' s)
```

Hypotheses:

- `hM : PhyslibColdAtoms.TimeOfFlight.Moments ω b v m u E W S T I`
- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v`
- `hω : ∀ (i : Fin 3), 0 < ω i`
- `hm : 0 < m`
- `hC : PhyslibColdAtoms.TimeOfFlight.Comparison ω b v G G' L L'`
- `hs : 0 < s`

### `PhyslibColdAtoms.TimeOfFlight.Moments.deviation_sub_le`

**The mean squares follow the scaling solution at all times.** The deviation changes by at most
`√(2Q₀) L + η L²`, with `Q₀` the energy of the deviations at the start.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.Moments.deviation_sub_le {ω : Fin 3 → ℝ} {b v : ℝ → Fin 3 → ℝ}
  {m u E : ℝ} {W S T : ℝ → Fin 3 → ℝ} {I G G' L L' : ℝ → ℝ}
  (hM : PhyslibColdAtoms.TimeOfFlight.Moments ω b v m u E W S T I)
  (h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v) (hω : ∀ (i : Fin 3), 0 < ω i) (hm : 0 < m)
  (hC : PhyslibColdAtoms.TimeOfFlight.Comparison ω b v G G' L L') {t : ℝ} (ht : 0 ≤ t) (i : Fin 3) :
  |PhyslibColdAtoms.TimeOfFlight.deviation ω b m u W t i -
        PhyslibColdAtoms.TimeOfFlight.deviation ω b m u W 0 i| ≤
    √2 * √(PhyslibColdAtoms.TimeOfFlight.deviationEnergy ω b v m u W S 0) * L t +
      PhyslibColdAtoms.TimeOfFlight.excess ω b v m u W S T I 0 * L t ^ 2
```

Hypotheses:

- `hM : PhyslibColdAtoms.TimeOfFlight.Moments ω b v m u E W S T I`
- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v`
- `hω : ∀ (i : Fin 3), 0 < ω i`
- `hm : 0 < m`
- `hC : PhyslibColdAtoms.TimeOfFlight.Comparison ω b v G G' L L'`
- `ht : 0 ≤ t`

## C. A cloud that starts from rest in the trap

### `PhyslibColdAtoms.TimeOfFlight.Moments.InBalance`

The cloud at the start is a ground state in the trap: no current, and the forces along each axis
are in balance, `2Tᵢ + I = mωᵢ² Wᵢ`.

```lean
structure PhyslibColdAtoms.TimeOfFlight.Moments.InBalance (ω : Fin 3 → ℝ) (m : ℝ) (W S T : ℝ → Fin 3 → ℝ)
  (I : ℝ → ℝ) : Prop
```

Definition:

```lean
structure InBalance (ω : Fin 3 → ℝ) (m : ℝ) (W S T : ℝ → Fin 3 → ℝ) (I : ℝ → ℝ) : Prop where
  rest : ∀ i, S 0 i = 0
  virial : ∀ i, 2 * T 0 i + I 0 = m * ω i ^ 2 * W 0 i
```

### `PhyslibColdAtoms.TimeOfFlight.Moments.initial`

For a ground state the deviations are of the order of `η`, not of its root.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.Moments.initial {ω : Fin 3 → ℝ} {b v : ℝ → Fin 3 → ℝ} {m u E : ℝ}
  {W S T : ℝ → Fin 3 → ℝ} {I : ℝ → ℝ}
  (hM : PhyslibColdAtoms.TimeOfFlight.Moments ω b v m u E W S T I)
  (h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v)
  (hB : PhyslibColdAtoms.TimeOfFlight.Moments.InBalance ω m W S T I) (i : Fin 3) :
  |PhyslibColdAtoms.TimeOfFlight.deviation ω b m u W 0 i| ≤
      4 / 5 * PhyslibColdAtoms.TimeOfFlight.excess ω b v m u W S T I 0 ∧
    PhyslibColdAtoms.TimeOfFlight.deviationEnergy ω b v m u W S 0 ≤
      4 / 5 * PhyslibColdAtoms.TimeOfFlight.excess ω b v m u W S T I 0 ^ 2
```

Hypotheses:

- `hM : PhyslibColdAtoms.TimeOfFlight.Moments ω b v m u E W S T I`
- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v`
- `hB : PhyslibColdAtoms.TimeOfFlight.Moments.InBalance ω m W S T I`

### `PhyslibColdAtoms.TimeOfFlight.Moments.deviation_le`

**The mean squares of a released ground state**, at all times and along every axis:
`|zᵢ| ≤ (2 + √5 L)²/5 · η`.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.Moments.deviation_le {ω : Fin 3 → ℝ} {b v : ℝ → Fin 3 → ℝ} {m u E : ℝ}
  {W S T : ℝ → Fin 3 → ℝ} {I G G' L L' : ℝ → ℝ}
  (hM : PhyslibColdAtoms.TimeOfFlight.Moments ω b v m u E W S T I)
  (h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v) (hω : ∀ (i : Fin 3), 0 < ω i) (hm : 0 < m)
  (hC : PhyslibColdAtoms.TimeOfFlight.Comparison ω b v G G' L L')
  (hB : PhyslibColdAtoms.TimeOfFlight.Moments.InBalance ω m W S T I) {t : ℝ} (ht : 0 ≤ t)
  (hL : 0 ≤ L t) (i : Fin 3) :
  |PhyslibColdAtoms.TimeOfFlight.deviation ω b m u W t i| ≤
    (2 + √5 * L t) ^ 2 / 5 * PhyslibColdAtoms.TimeOfFlight.excess ω b v m u W S T I 0
```

Hypotheses:

- `hM : PhyslibColdAtoms.TimeOfFlight.Moments ω b v m u E W S T I`
- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v`
- `hω : ∀ (i : Fin 3), 0 < ω i`
- `hm : 0 < m`
- `hC : PhyslibColdAtoms.TimeOfFlight.Comparison ω b v G G' L L'`
- `hB : PhyslibColdAtoms.TimeOfFlight.Moments.InBalance ω m W S T I`
- `ht : 0 ≤ t`
- `hL : 0 ≤ L t`
