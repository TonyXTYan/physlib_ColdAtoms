# The scattering length

Module `PhyslibColdAtoms.Scattering.ScatteringLength`, source [`PhyslibColdAtoms/Scattering/ScatteringLength.lean`](../../../PhyslibColdAtoms/Scattering/ScatteringLength.lean).

## Overview

A short-range potential is a function `U = mV/ħ²` that is bounded and measurable outside a hard
core of radius `c ≥ 0` (no core: `c = 0`) and zero beyond a range `R`. The radial wave starts from
`u(c) = 0`, `u'(c) = 1`, and solves `u'' = (U - k²) u`.

At zero energy the wave is a straight line beyond the range. The scattering length `a` is where that
line crosses zero.

## Key results

* `ShortRange` : the potential; `ShortRange.u`, `ShortRange.p` : its radial wave and slope at wave
  number `k`, unique up to a factor (`ShortRange.eq_mul_u`).
* `scatteringLength`, `u_zero_eq` : `u(r) = u'(R) (r - a)` for all `r ≥ R`, if `u'(R) ≠ 0`.
* `eq_scatteringLength` : `a` is the only number with this property, for any zero-energy wave.
* `u_zero_resonance` : if `u'(R) = 0` the zero-energy wave is flat outside: a resonance, no finite
  `a`.
* `slope_mul_scatteringLength` : `u'(R) a = c + ∫ s U(s) u(s) ds`.
* `core_le_scatteringLength`, `scatteringLength_le_range`, `scatteringLength_le_born` : a repulsive
  potential has `c ≤ a ≤ R`, and `a ≤ c + ∫ s (s - c) U(s) ds`.
* `tendsto_born` : **first Born approximation**. For the potential `λU` without core,
  `a(λ)/λ → ∫₀ᴿ s² U(s) ds` as `λ → 0`, for either sign of `U`.

### `PhyslibColdAtoms.Scattering.IsRadialWave.integral_id_mul`

For a radial wave, `∫ₐᵇ s W u = (b u'(b) - u(b)) - (a u'(a) - u(a))`.

```lean
theorem PhyslibColdAtoms.Scattering.IsRadialWave.integral_id_mul {W u p : ℝ → ℝ} {M : ℝ}
  (h : PhyslibColdAtoms.Scattering.IsRadialWave W u p)
  (hW : PhyslibColdAtoms.Scattering.BoundedBy W M) (a b : ℝ) :
  ∫ (s : ℝ) in a..b, s * (W s * u s) = b * p b - u b - (a * p a - u a)
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsRadialWave W u p`
- `hW : PhyslibColdAtoms.Scattering.BoundedBy W M`

### `PhyslibColdAtoms.Scattering.ShortRange`

A short-range potential in the form `U = mV/ħ²`: hard for `r < core`, bounded and measurable
from there on, and zero for `r > range`. The values of `U` inside the core are never used.

```lean
structure PhyslibColdAtoms.Scattering.ShortRange : Type
```

Definition:

```lean
structure ShortRange where
  /-- The potential times `m/ħ²`, an inverse length squared. -/
  U : ℝ → ℝ
  /-- Radius of the hard core; `0` for no core. -/
  core : ℝ
  /-- Beyond this radius the potential is zero. -/
  range : ℝ
  /-- A bound on `|U|`. -/
  bound : ℝ
  core_nonneg : 0 ≤ core
  core_le : core ≤ range
  boundedBy : BoundedBy U bound
  eq_zero : ∀ r, range < r → U r = 0
```

## A. The radial wave

### `PhyslibColdAtoms.Scattering.ShortRange.coeff`

The coefficient `U - k²` of the radial equation at wave number `k`.

```lean
def PhyslibColdAtoms.Scattering.ShortRange.coeff (S : PhyslibColdAtoms.Scattering.ShortRange)
  (k r : ℝ) : ℝ
```

Definition:

```lean
def coeff (k r : ℝ) : ℝ := S.U r - k ^ 2
```

### `PhyslibColdAtoms.Scattering.ShortRange.coeff_boundedBy`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.coeff_boundedBy (S : PhyslibColdAtoms.Scattering.ShortRange)
  (k : ℝ) : PhyslibColdAtoms.Scattering.BoundedBy (S.coeff k) (S.bound + k ^ 2)
```

### `PhyslibColdAtoms.Scattering.ShortRange.coeff_zero`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.coeff_zero (S : PhyslibColdAtoms.Scattering.ShortRange)
  (r : ℝ) : S.coeff 0 r = S.U r
```

### `PhyslibColdAtoms.Scattering.ShortRange.coeff_outside`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.coeff_outside (S : PhyslibColdAtoms.Scattering.ShortRange)
  (k : ℝ) {r : ℝ} (hr : S.range < r) : S.coeff k r = -k ^ 2
```

Hypotheses:

- `hr : S.range < r`

### `PhyslibColdAtoms.Scattering.ShortRange.u`

The radial wave at wave number `k`: zero at the core, with slope `1` there.

```lean
def PhyslibColdAtoms.Scattering.ShortRange.u (S : PhyslibColdAtoms.Scattering.ShortRange) (k : ℝ) :
  ℝ → ℝ
```

Definition:

```lean
noncomputable def u (k : ℝ) : ℝ → ℝ := wave (S.coeff k) S.core
```

### `PhyslibColdAtoms.Scattering.ShortRange.p`

Slope of the radial wave.

```lean
def PhyslibColdAtoms.Scattering.ShortRange.p (S : PhyslibColdAtoms.Scattering.ShortRange) (k : ℝ) :
  ℝ → ℝ
```

Definition:

```lean
noncomputable def p (k : ℝ) : ℝ → ℝ := waveSlope (S.coeff k) S.core
```

### `PhyslibColdAtoms.Scattering.ShortRange.isRadialWave`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.isRadialWave (S : PhyslibColdAtoms.Scattering.ShortRange)
  (k : ℝ) : PhyslibColdAtoms.Scattering.IsRadialWave (S.coeff k) (S.u k) (S.p k)
```

### `PhyslibColdAtoms.Scattering.ShortRange.u_core`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.u_core (S : PhyslibColdAtoms.Scattering.ShortRange) (k : ℝ) :
  S.u k S.core = 0
```

### `PhyslibColdAtoms.Scattering.ShortRange.p_core`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.p_core (S : PhyslibColdAtoms.Scattering.ShortRange) (k : ℝ) :
  S.p k S.core = 1
```

### `PhyslibColdAtoms.Scattering.ShortRange.eq_mul_u`

Any wave at the same energy that vanishes at the core is a multiple of `S.u k`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.eq_mul_u (S : PhyslibColdAtoms.Scattering.ShortRange) {k : ℝ}
  {v q : ℝ → ℝ} (h : PhyslibColdAtoms.Scattering.IsRadialWave (S.coeff k) v q) (h0 : v S.core = 0)
  (r : ℝ) : v r = q S.core * S.u k r ∧ q r = q S.core * S.p k r
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsRadialWave (S.coeff k) v q`
- `h0 : v S.core = 0`

### `PhyslibColdAtoms.Scattering.ShortRange.u_ne_zero_or_p_ne_zero`

The wave and its slope never vanish together.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.u_ne_zero_or_p_ne_zero
  (S : PhyslibColdAtoms.Scattering.ShortRange) (k r : ℝ) : S.u k r ≠ 0 ∨ S.p k r ≠ 0
```

### `PhyslibColdAtoms.Scattering.ShortRange.u_zero_outside`

Waves outside the range, at zero energy: a straight line.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.u_zero_outside (S : PhyslibColdAtoms.Scattering.ShortRange)
  {r : ℝ} (hr : S.range ≤ r) :
  S.u 0 r = S.u 0 S.range + S.p 0 S.range * (r - S.range) ∧ S.p 0 r = S.p 0 S.range
```

Hypotheses:

- `hr : S.range ≤ r`

### `PhyslibColdAtoms.Scattering.ShortRange.u_outside`

Waves outside the range, at wave number `k ≠ 0`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.u_outside (S : PhyslibColdAtoms.Scattering.ShortRange)
  {k : ℝ} (hk : k ≠ 0) {r : ℝ} (hr : S.range ≤ r) :
  S.u k r =
      S.u k S.range * Real.cos (k * (r - S.range)) +
        S.p k S.range / k * Real.sin (k * (r - S.range)) ∧
    S.p k r =
      k *
        (S.p k S.range / k * Real.cos (k * (r - S.range)) -
          S.u k S.range * Real.sin (k * (r - S.range)))
```

Hypotheses:

- `hk : k ≠ 0`
- `hr : S.range ≤ r`

## B. The scattering length

### `PhyslibColdAtoms.Scattering.ShortRange.scatteringLength`

**The scattering length**: where the straight line of the zero-energy wave crosses zero. It is
meaningful when `S.p 0 S.range ≠ 0`, that is, away from a resonance.

```lean
def PhyslibColdAtoms.Scattering.ShortRange.scatteringLength
  (S : PhyslibColdAtoms.Scattering.ShortRange) : ℝ
```

Definition:

```lean
noncomputable def scatteringLength : ℝ := S.range - S.u 0 S.range / S.p 0 S.range
```

### `PhyslibColdAtoms.Scattering.ShortRange.u_zero_eq`

Beyond the range the zero-energy wave is proportional to `r - a`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.u_zero_eq (S : PhyslibColdAtoms.Scattering.ShortRange)
  (hp : S.p 0 S.range ≠ 0) {r : ℝ} (hr : S.range ≤ r) :
  S.u 0 r = S.p 0 S.range * (r - S.scatteringLength)
```

Hypotheses:

- `hp : S.p 0 S.range ≠ 0`
- `hr : S.range ≤ r`

### `PhyslibColdAtoms.Scattering.ShortRange.scatteringLength_eq`

The same length comes out of the wave at any radius beyond the range.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.scatteringLength_eq
  (S : PhyslibColdAtoms.Scattering.ShortRange) (hp : S.p 0 S.range ≠ 0) {r : ℝ} (hr : S.range ≤ r) :
  r - S.u 0 r / S.p 0 r = S.scatteringLength
```

Hypotheses:

- `hp : S.p 0 S.range ≠ 0`
- `hr : S.range ≤ r`

### `PhyslibColdAtoms.Scattering.ShortRange.eq_scatteringLength`

**The scattering length is unique**: if some zero-energy wave that vanishes at the core is
`C (r - b)` beyond the range, with `C ≠ 0`, then `b = a`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.eq_scatteringLength
  (S : PhyslibColdAtoms.Scattering.ShortRange) {v q : ℝ → ℝ}
  (h : PhyslibColdAtoms.Scattering.IsRadialWave (S.coeff 0) v q) (h0 : v S.core = 0) {b C : ℝ}
  (hC : C ≠ 0) (hv : ∀ (r : ℝ), S.range ≤ r → v r = C * (r - b)) :
  S.p 0 S.range ≠ 0 ∧ b = S.scatteringLength
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsRadialWave (S.coeff 0) v q`
- `h0 : v S.core = 0`
- `hC : C ≠ 0`
- `hv : ∀ (r : ℝ), S.range ≤ r → v r = C * (r - b)`

### `PhyslibColdAtoms.Scattering.ShortRange.u_zero_resonance`

**At a resonance**, `u'(R) = 0`, the zero-energy wave is flat outside and not zero, so it never
crosses zero: the scattering length is infinite.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.u_zero_resonance (S : PhyslibColdAtoms.Scattering.ShortRange)
  (hp : S.p 0 S.range = 0) {r : ℝ} (hr : S.range ≤ r) : S.u 0 r = S.u 0 S.range ∧ S.u 0 S.range ≠ 0
```

Hypotheses:

- `hp : S.p 0 S.range = 0`
- `hr : S.range ≤ r`

### `PhyslibColdAtoms.Scattering.ShortRange.slope_mul_scatteringLength`

`u'(R) a = c + ∫ s U(s) u(s) ds`: the scattering length from the wave inside the range.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.slope_mul_scatteringLength
  (S : PhyslibColdAtoms.Scattering.ShortRange) (hp : S.p 0 S.range ≠ 0) :
  S.p 0 S.range * S.scatteringLength = S.core + ∫ (s : ℝ) in S.core..S.range, s * (S.U s * S.u 0 s)
```

Hypotheses:

- `hp : S.p 0 S.range ≠ 0`

## C. Repulsive potentials

### `PhyslibColdAtoms.Scattering.ShortRange.one_le_p`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.one_le_p (S : PhyslibColdAtoms.Scattering.ShortRange)
  (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) {r : ℝ} (hr : S.core ≤ r) : 1 ≤ S.p 0 r
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hr : S.core ≤ r`

### `PhyslibColdAtoms.Scattering.ShortRange.le_u`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.le_u (S : PhyslibColdAtoms.Scattering.ShortRange)
  (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) {r : ℝ} (hr : S.core ≤ r) : r - S.core ≤ S.u 0 r
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hr : S.core ≤ r`

### `PhyslibColdAtoms.Scattering.ShortRange.p_mono`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.p_mono (S : PhyslibColdAtoms.Scattering.ShortRange)
  (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) {r r' : ℝ} (hr : S.core ≤ r) (hrr : r ≤ r') :
  S.p 0 r ≤ S.p 0 r'
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hr : S.core ≤ r`
- `hrr : r ≤ r'`

### `PhyslibColdAtoms.Scattering.ShortRange.p_ne_zero`

A repulsive potential has no zero-energy resonance.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.p_ne_zero (S : PhyslibColdAtoms.Scattering.ShortRange)
  (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) : S.p 0 S.range ≠ 0
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`

### `PhyslibColdAtoms.Scattering.ShortRange.u_le`

`u(r) ≤ (r - c) u'(R)` inside the range.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.u_le (S : PhyslibColdAtoms.Scattering.ShortRange)
  (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) {r : ℝ} (hr : S.core ≤ r) (hr' : r ≤ S.range) :
  S.u 0 r ≤ (r - S.core) * S.p 0 S.range
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hr : S.core ≤ r`
- `hr' : r ≤ S.range`

### `PhyslibColdAtoms.Scattering.ShortRange.core_le_scatteringLength`

A repulsive potential scatters at least as strongly as its core.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.core_le_scatteringLength
  (S : PhyslibColdAtoms.Scattering.ShortRange) (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) :
  S.core ≤ S.scatteringLength
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`

### `PhyslibColdAtoms.Scattering.ShortRange.scatteringLength_le_range`

A repulsive potential scatters at most like a hard sphere of its range.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.scatteringLength_le_range
  (S : PhyslibColdAtoms.Scattering.ShortRange) (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) :
  S.scatteringLength ≤ S.range
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`

### `PhyslibColdAtoms.Scattering.ShortRange.scatteringLength_le_born`

**The Born value is an upper bound** for a repulsive potential:
`a ≤ c + ∫ s (s - c) U(s) ds`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.scatteringLength_le_born
  (S : PhyslibColdAtoms.Scattering.ShortRange) (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) :
  S.scatteringLength ≤ S.core + ∫ (s : ℝ) in S.core..S.range, s * (s - S.core) * S.U s
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`

## D. Weak potentials

### `PhyslibColdAtoms.Scattering.ShortRange.scale`

The potential times a number, with the same core and range.

```lean
def PhyslibColdAtoms.Scattering.ShortRange.scale (S : PhyslibColdAtoms.Scattering.ShortRange) (l : ℝ) :
  PhyslibColdAtoms.Scattering.ShortRange
```

Definition:

```lean
@[simps] def scale (l : ℝ) : ShortRange where
  U r := l * S.U r
  core := S.core
  range := S.range
  bound := |l| * S.bound
  core_nonneg := S.core_nonneg
  core_le := S.core_le
  boundedBy := ⟨S.boundedBy.meas.const_mul l, fun r => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (S.boundedBy.abs_le r) (abs_nonneg l)⟩
  eq_zero r hr := by simp [S.eq_zero r hr]
```

### `PhyslibColdAtoms.Scattering.ShortRange.scale_U`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.scale_U (S : PhyslibColdAtoms.Scattering.ShortRange)
  (l r : ℝ) : (S.scale l).U r = l * S.U r
```

### `PhyslibColdAtoms.Scattering.ShortRange.scale_bound`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.scale_bound (S : PhyslibColdAtoms.Scattering.ShortRange)
  (l : ℝ) : (S.scale l).bound = |l| * S.bound
```

### `PhyslibColdAtoms.Scattering.ShortRange.scale_core`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.scale_core (S : PhyslibColdAtoms.Scattering.ShortRange)
  (l : ℝ) : (S.scale l).core = S.core
```

### `PhyslibColdAtoms.Scattering.ShortRange.scale_range`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.scale_range (S : PhyslibColdAtoms.Scattering.ShortRange)
  (l : ℝ) : (S.scale l).range = S.range
```

### `PhyslibColdAtoms.Scattering.ShortRange.exists_scale_bound`

A weak potential changes the zero-energy wave little: the change is at most `C |l|`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.exists_scale_bound
  (S : PhyslibColdAtoms.Scattering.ShortRange) :
  ∃ C,
    0 ≤ C ∧
      ∀ (l : ℝ),
        |l| ≤ 1 →
          ∀ r ∈ Set.Icc S.core S.range,
            |(S.scale l).u 0 r - (r - S.core)| + |(S.scale l).p 0 r - 1| ≤ C * |l|
```

### `PhyslibColdAtoms.Scattering.ShortRange.tendsto_scale_p`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.tendsto_scale_p
  (S : PhyslibColdAtoms.Scattering.ShortRange) :
  Filter.Tendsto (fun l => (S.scale l).p 0 S.range) (nhds 0) (nhds 1)
```

### `PhyslibColdAtoms.Scattering.ShortRange.tendsto_born`

**First Born approximation.** Without a core, the scattering length of `lU` is
`l ∫₀ᴿ s² U(s) ds` to first order in `l`, for a potential of any sign.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.tendsto_born (S : PhyslibColdAtoms.Scattering.ShortRange)
  (hc : S.core = 0) :
  Filter.Tendsto (fun l => (S.scale l).scatteringLength / l) (nhdsWithin 0 {0}ᶜ)
    (nhds (∫ (s : ℝ) in 0..S.range, s ^ 2 * S.U s))
```

Hypotheses:

- `hc : S.core = 0`
