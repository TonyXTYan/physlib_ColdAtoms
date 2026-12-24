# Hard sphere, square well and square barrier

Module `PhyslibColdAtoms.Scattering.Examples`, source [`PhyslibColdAtoms/Scattering/Examples.lean`](../../../PhyslibColdAtoms/Scattering/Examples.lean).

## Key results

* `hardSphere_scatteringLength` : a hard sphere has `a = R`; `hardSphere_phaseShift` : its phase
  shift is `-kR` at every energy (up to a multiple of `π`); `hardSphere_crossSection` :
  `σ = 4π sin²(kR)/k²`.
* `well_scatteringLength` : a square well of depth `ħ²q²/m` has `a = R - tan(qR)/q`.
* `well_resonance_iff` : its zero-energy resonances are `qR = (n + 1/2)π`.
* `well_scatteringLength_neg` : below the first resonance `a < 0`;
  `tendsto_well_below`, `tendsto_well_above` : `a → -∞` just below it and `a → +∞` just above.
* `barrier_scatteringLength` : a square barrier of height `ħ²κ²/m` has `a = R - tanh(κR)/κ`;
  `tendsto_barrier` : it becomes the hard sphere as `κ → ∞`.

## A. The hard sphere

### `PhyslibColdAtoms.Scattering.hardSphere`

Two hard spheres that touch at distance `R`: only a core.

```lean
def PhyslibColdAtoms.Scattering.hardSphere (R : ℝ) (hR : 0 ≤ R) : PhyslibColdAtoms.Scattering.ShortRange
```

Definition:

```lean
@[simps] def hardSphere (R : ℝ) (hR : 0 ≤ R) : ShortRange where
  U _ := 0
  core := R
  range := R
  bound := 0
  core_nonneg := hR
  core_le := le_rfl
  boundedBy := ⟨measurable_const, fun _ => by simp⟩
  eq_zero _ _ := rfl
```

### `PhyslibColdAtoms.Scattering.hardSphere_U`

```lean
theorem PhyslibColdAtoms.Scattering.hardSphere_U (R : ℝ) (hR : 0 ≤ R) (x✝ : ℝ) :
  (PhyslibColdAtoms.Scattering.hardSphere R hR).U x✝ = 0
```

Hypotheses:

- `hR : 0 ≤ R`

### `PhyslibColdAtoms.Scattering.hardSphere_bound`

```lean
theorem PhyslibColdAtoms.Scattering.hardSphere_bound (R : ℝ) (hR : 0 ≤ R) :
  (PhyslibColdAtoms.Scattering.hardSphere R hR).bound = 0
```

Hypotheses:

- `hR : 0 ≤ R`

### `PhyslibColdAtoms.Scattering.hardSphere_core`

```lean
theorem PhyslibColdAtoms.Scattering.hardSphere_core (R : ℝ) (hR : 0 ≤ R) :
  (PhyslibColdAtoms.Scattering.hardSphere R hR).core = R
```

Hypotheses:

- `hR : 0 ≤ R`

### `PhyslibColdAtoms.Scattering.hardSphere_range`

```lean
theorem PhyslibColdAtoms.Scattering.hardSphere_range (R : ℝ) (hR : 0 ≤ R) :
  (PhyslibColdAtoms.Scattering.hardSphere R hR).range = R
```

Hypotheses:

- `hR : 0 ≤ R`

### `PhyslibColdAtoms.Scattering.hardSphere_u`

```lean
theorem PhyslibColdAtoms.Scattering.hardSphere_u {R : ℝ} (hR : 0 ≤ R) (k : ℝ) :
  (PhyslibColdAtoms.Scattering.hardSphere R hR).u k R = 0
```

Hypotheses:

- `hR : 0 ≤ R`

### `PhyslibColdAtoms.Scattering.hardSphere_p`

```lean
theorem PhyslibColdAtoms.Scattering.hardSphere_p {R : ℝ} (hR : 0 ≤ R) (k : ℝ) :
  (PhyslibColdAtoms.Scattering.hardSphere R hR).p k R = 1
```

Hypotheses:

- `hR : 0 ≤ R`

### `PhyslibColdAtoms.Scattering.hardSphere_scatteringLength`

**The scattering length of a hard sphere is its radius.**

```lean
theorem PhyslibColdAtoms.Scattering.hardSphere_scatteringLength {R : ℝ} (hR : 0 ≤ R) :
  (PhyslibColdAtoms.Scattering.hardSphere R hR).scatteringLength = R
```

Hypotheses:

- `hR : 0 ≤ R`

### `PhyslibColdAtoms.Scattering.hardSphere_phaseShift`

The wave outside a hard sphere is `sin(k(r - R))/k`, so its phase shift is `-kR` at every
energy, up to a multiple of `π`.

```lean
theorem PhyslibColdAtoms.Scattering.hardSphere_phaseShift {R : ℝ} (hR : 0 ≤ R) {k : ℝ} (hk : k ≠ 0) :
  (∀ (r : ℝ),
      R ≤ r →
        (PhyslibColdAtoms.Scattering.hardSphere R hR).u k r = 1 / k * Real.sin (k * r + -(k * R))) ∧
    ∃ n, -(k * R) = (PhyslibColdAtoms.Scattering.hardSphere R hR).phaseShift k + ↑n * Real.pi
```

Hypotheses:

- `hR : 0 ≤ R`
- `hk : k ≠ 0`

### `PhyslibColdAtoms.Scattering.hardSphere_crossSection`

`σ = 4π sin²(kR)/k²` for the s-wave of a hard sphere.

```lean
theorem PhyslibColdAtoms.Scattering.hardSphere_crossSection {R : ℝ} (hR : 0 ≤ R) (k : ℝ) :
  (PhyslibColdAtoms.Scattering.hardSphere R hR).crossSection k =
    4 * Real.pi * (Real.sin (k * R) / k) ^ 2
```

Hypotheses:

- `hR : 0 ≤ R`

## B. Square potentials

### `PhyslibColdAtoms.Scattering.square`

A flat potential `U = v` for `r ≤ R`, zero outside, without core.

```lean
def PhyslibColdAtoms.Scattering.square (v R : ℝ) (hR : 0 ≤ R) : PhyslibColdAtoms.Scattering.ShortRange
```

Definition:

```lean
@[simps] noncomputable def square (v R : ℝ) (hR : 0 ≤ R) : ShortRange where
  U r := if r ≤ R then v else 0
  core := 0
  range := R
  bound := |v|
  core_nonneg := le_rfl
  core_le := hR
  boundedBy := ⟨Measurable.ite measurableSet_Iic measurable_const measurable_const, fun r => by
    split_ifs <;> simp⟩
  eq_zero r hr := by simp [not_le.2 hr]
```

### `PhyslibColdAtoms.Scattering.square_U`

```lean
theorem PhyslibColdAtoms.Scattering.square_U (v R : ℝ) (hR : 0 ≤ R) (r : ℝ) :
  (PhyslibColdAtoms.Scattering.square v R hR).U r = if r ≤ R then v else 0
```

Hypotheses:

- `hR : 0 ≤ R`

### `PhyslibColdAtoms.Scattering.square_bound`

```lean
theorem PhyslibColdAtoms.Scattering.square_bound (v R : ℝ) (hR : 0 ≤ R) :
  (PhyslibColdAtoms.Scattering.square v R hR).bound = |v|
```

Hypotheses:

- `hR : 0 ≤ R`

### `PhyslibColdAtoms.Scattering.square_core`

```lean
theorem PhyslibColdAtoms.Scattering.square_core (v R : ℝ) (hR : 0 ≤ R) :
  (PhyslibColdAtoms.Scattering.square v R hR).core = 0
```

Hypotheses:

- `hR : 0 ≤ R`

### `PhyslibColdAtoms.Scattering.square_range`

```lean
theorem PhyslibColdAtoms.Scattering.square_range (v R : ℝ) (hR : 0 ≤ R) :
  (PhyslibColdAtoms.Scattering.square v R hR).range = R
```

Hypotheses:

- `hR : 0 ≤ R`

### `PhyslibColdAtoms.Scattering.well_wave`

Inside a square well of depth `ħ²q²/m` the zero-energy wave is `sin(qr)/q`.

```lean
theorem PhyslibColdAtoms.Scattering.well_wave {R : ℝ} (hR : 0 ≤ R) {q : ℝ} (hq : q ≠ 0) {r : ℝ}
  (hr : r ∈ Set.Icc 0 R) :
  (PhyslibColdAtoms.Scattering.square (-q ^ 2) R hR).u 0 r = Real.sin (q * r) / q ∧
    (PhyslibColdAtoms.Scattering.square (-q ^ 2) R hR).p 0 r = Real.cos (q * r)
```

Hypotheses:

- `hR : 0 ≤ R`
- `hq : q ≠ 0`
- `hr : r ∈ Set.Icc 0 R`

### `PhyslibColdAtoms.Scattering.well_scatteringLength`

**Scattering length of a square well** of depth `ħ²q²/m` and radius `R`: `a = R - tan(qR)/q`.

```lean
theorem PhyslibColdAtoms.Scattering.well_scatteringLength {R : ℝ} (hR : 0 ≤ R) {q : ℝ} (hq : q ≠ 0) :
  (PhyslibColdAtoms.Scattering.square (-q ^ 2) R hR).scatteringLength = R - Real.tan (q * R) / q
```

Hypotheses:

- `hR : 0 ≤ R`
- `hq : q ≠ 0`

### `PhyslibColdAtoms.Scattering.well_resonance_iff`

**Resonances of the square well**: the zero-energy wave is flat outside exactly when
`qR = (n + 1/2)π`.

```lean
theorem PhyslibColdAtoms.Scattering.well_resonance_iff {R : ℝ} (hR : 0 ≤ R) {q : ℝ} (hq : q ≠ 0) :
  (PhyslibColdAtoms.Scattering.square (-q ^ 2) R hR).p 0 R = 0 ↔
    ∃ n, q * R = (2 * ↑n + 1) * Real.pi / 2
```

Hypotheses:

- `hR : 0 ≤ R`
- `hq : q ≠ 0`

### `PhyslibColdAtoms.Scattering.well_scatteringLength_neg`

A well too shallow for a resonance has a negative scattering length: weak attraction.

```lean
theorem PhyslibColdAtoms.Scattering.well_scatteringLength_neg {R : ℝ} (hR : 0 ≤ R) {q : ℝ} (hq : 0 < q)
  (hR' : 0 < R) (h : q * R < Real.pi / 2) :
  (PhyslibColdAtoms.Scattering.square (-q ^ 2) R hR).scatteringLength < 0
```

Hypotheses:

- `hR : 0 ≤ R`
- `hq : 0 < q`
- `hR' : 0 < R`
- `h : q * R < Real.pi / 2`

### `PhyslibColdAtoms.Scattering.tendsto_well_below`

Just below the depth of the first resonance `a → -∞`.

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_well_below {R : ℝ} (hR : 0 ≤ R) (hR' : 0 < R) :
  Filter.Tendsto (fun q => (PhyslibColdAtoms.Scattering.square (-q ^ 2) R hR).scatteringLength)
    (nhdsWithin (Real.pi / (2 * R)) (Set.Iio (Real.pi / (2 * R)))) Filter.atBot
```

Hypotheses:

- `hR : 0 ≤ R`
- `hR' : 0 < R`

### `PhyslibColdAtoms.Scattering.tendsto_well_above`

Just above it `a → +∞`: tuning the depth through a resonance gives any scattering length.

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_well_above {R : ℝ} (hR : 0 ≤ R) (hR' : 0 < R) :
  Filter.Tendsto (fun q => (PhyslibColdAtoms.Scattering.square (-q ^ 2) R hR).scatteringLength)
    (nhdsWithin (Real.pi / (2 * R)) (Set.Ioi (Real.pi / (2 * R)))) Filter.atTop
```

Hypotheses:

- `hR : 0 ≤ R`
- `hR' : 0 < R`

### `PhyslibColdAtoms.Scattering.barrier_wave`

Inside a square barrier of height `ħ²κ²/m` the zero-energy wave is `sinh(κr)/κ`.

```lean
theorem PhyslibColdAtoms.Scattering.barrier_wave {R : ℝ} (hR : 0 ≤ R) {κ : ℝ} (hκ : κ ≠ 0) {r : ℝ}
  (hr : r ∈ Set.Icc 0 R) :
  (PhyslibColdAtoms.Scattering.square (κ ^ 2) R hR).u 0 r = Real.sinh (κ * r) / κ ∧
    (PhyslibColdAtoms.Scattering.square (κ ^ 2) R hR).p 0 r = Real.cosh (κ * r)
```

Hypotheses:

- `hR : 0 ≤ R`
- `hκ : κ ≠ 0`
- `hr : r ∈ Set.Icc 0 R`

### `PhyslibColdAtoms.Scattering.barrier_scatteringLength`

**Scattering length of a square barrier** of height `ħ²κ²/m`: `a = R - tanh(κR)/κ`.

```lean
theorem PhyslibColdAtoms.Scattering.barrier_scatteringLength {R : ℝ} (hR : 0 ≤ R) {κ : ℝ} (hκ : κ ≠ 0) :
  (PhyslibColdAtoms.Scattering.square (κ ^ 2) R hR).scatteringLength = R - Real.tanh (κ * R) / κ
```

Hypotheses:

- `hR : 0 ≤ R`
- `hκ : κ ≠ 0`

### `PhyslibColdAtoms.Scattering.tendsto_barrier`

A high barrier is a hard sphere: `R - 1/κ ≤ a ≤ R`, so `a → R` as `κ → ∞`.

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_barrier {R : ℝ} (hR : 0 ≤ R) :
  Filter.Tendsto (fun κ => (PhyslibColdAtoms.Scattering.square (κ ^ 2) R hR).scatteringLength)
    Filter.atTop (nhds (PhyslibColdAtoms.Scattering.hardSphere R hR).scatteringLength)
```

Hypotheses:

- `hR : 0 ≤ R`
