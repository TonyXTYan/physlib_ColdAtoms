# The wave of a short-range potential with any angular momentum

Module `PhyslibColdAtoms.Scattering.RegularSolution`, source [`PhyslibColdAtoms/Scattering/RegularSolution.lean`](../../../PhyslibColdAtoms/Scattering/RegularSolution.lean).

## Overview

`RegularWave` solves `(rᵈv')' = rᵈ W v` for given initial data. Here `W = U - k²` belongs to a
short-range potential, with or without a hard core, and the initial data are those of the physical
wave: `v(0) = 1` without a core, `v = 0` at a core. With `d = 2l + 2` this is the wave with `l`
units of angular momentum, `r^{l+1}v(r)` being the usual radial function.

## Key results

* `ShortRange.regular`, `ShortRange.flux` : the wave `v` and `rᵈv'`.
* `ShortRange.hasDerivAt_regular`, `ShortRange.flux_sub` : the equation they solve.
* `ShortRange.regular_ne_zero_or_flux_ne_zero` : they never vanish together.

## A. The wave of a short-range potential

### `PhyslibColdAtoms.Scattering.ShortRange.regStart`

Initial data of the wave: `1` without a core, `∫_c^r t⁻ᵈ dt` with one, so that it vanishes at
the core.

```lean
def PhyslibColdAtoms.Scattering.ShortRange.regStart (S : PhyslibColdAtoms.Scattering.ShortRange) (d : ℕ)
  (r : ℝ) : ℝ
```

Definition:

```lean
noncomputable def regStart (d : ℕ) (r : ℝ) : ℝ :=
  if S.core = 0 then 1 else ∫ t in S.core..r, (max t S.core ^ d)⁻¹
```

### `PhyslibColdAtoms.Scattering.ShortRange.slopeStart`

`rᵈv'` at the start.

```lean
def PhyslibColdAtoms.Scattering.ShortRange.slopeStart (S : PhyslibColdAtoms.Scattering.ShortRange) : ℝ
```

Definition:

```lean
noncomputable def slopeStart : ℝ := if S.core = 0 then 0 else 1
```

### `PhyslibColdAtoms.Scattering.ShortRange.continuous_inv_max`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.continuous_inv_max
  (S : PhyslibColdAtoms.Scattering.ShortRange) (d : ℕ) (h : S.core ≠ 0) :
  Continuous fun t => (max t S.core ^ d)⁻¹
```

Hypotheses:

- `h : S.core ≠ 0`

### `PhyslibColdAtoms.Scattering.ShortRange.hasDerivAt_regStart`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.hasDerivAt_regStart
  (S : PhyslibColdAtoms.Scattering.ShortRange) (d : ℕ) {r : ℝ} (hr : S.core ≤ r) :
  HasDerivAt (S.regStart d) (S.slopeStart / r ^ d) r
```

Hypotheses:

- `hr : S.core ≤ r`

### `PhyslibColdAtoms.Scattering.ShortRange.continuous_regStart`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.continuous_regStart
  (S : PhyslibColdAtoms.Scattering.ShortRange) (d : ℕ) : Continuous (S.regStart d)
```

### `PhyslibColdAtoms.Scattering.ShortRange.regular`

**The radial part `v(r)` of the p wave** `k`.

```lean
def PhyslibColdAtoms.Scattering.ShortRange.regular (S : PhyslibColdAtoms.Scattering.ShortRange) (d : ℕ)
  (k : ℝ) : ℝ → ℝ
```

Definition:

```lean
noncomputable def regular (d : ℕ) (k : ℝ) : ℝ → ℝ := regWave d (S.coeff k) S.core (S.regStart d)
```

### `PhyslibColdAtoms.Scattering.ShortRange.flux`

`rᵈ v'(r)`.

```lean
def PhyslibColdAtoms.Scattering.ShortRange.flux (S : PhyslibColdAtoms.Scattering.ShortRange) (d : ℕ)
  (k r : ℝ) : ℝ
```

Definition:

```lean
noncomputable def flux (d : ℕ) (k r : ℝ) : ℝ := S.slopeStart + gained d (S.coeff k) (S.regular d k) S.core r
```

### `PhyslibColdAtoms.Scattering.ShortRange.continuous_regular`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.continuous_regular
  (S : PhyslibColdAtoms.Scattering.ShortRange) (d : ℕ) (k : ℝ) : Continuous (S.regular d k)
```

### `PhyslibColdAtoms.Scattering.ShortRange.continuous_flux`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.continuous_flux (S : PhyslibColdAtoms.Scattering.ShortRange)
  (d : ℕ) (k : ℝ) : Continuous (S.flux d k)
```

### `PhyslibColdAtoms.Scattering.ShortRange.hasDerivAt_regular`

`v' = r⁻ᵈ (rᵈv')`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.hasDerivAt_regular
  (S : PhyslibColdAtoms.Scattering.ShortRange) (d : ℕ) (k : ℝ) {r : ℝ} (hr : S.core ≤ r) :
  HasDerivAt (S.regular d k) (S.flux d k r / r ^ d) r
```

Hypotheses:

- `hr : S.core ≤ r`

### `PhyslibColdAtoms.Scattering.ShortRange.flux_sub`

`(rᵈv')' = rᵈ(U - k²)v`, integrated.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.flux_sub (S : PhyslibColdAtoms.Scattering.ShortRange) (d : ℕ)
  (k a b : ℝ) :
  S.flux d k b - S.flux d k a = ∫ (s : ℝ) in a..b, s ^ d * (S.coeff k s * S.regular d k s)
```

### `PhyslibColdAtoms.Scattering.ShortRange.hasDerivAt_flux`

`(rᵈv')' = rᵈ(U - k²)v` where the potential is continuous.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.hasDerivAt_flux (S : PhyslibColdAtoms.Scattering.ShortRange)
  (d : ℕ) (k : ℝ) {r : ℝ} (hc : ContinuousAt S.U r) :
  HasDerivAt (S.flux d k) (r ^ d * (S.coeff k r * S.regular d k r)) r
```

Hypotheses:

- `hc : ContinuousAt S.U r`

### `PhyslibColdAtoms.Scattering.ShortRange.hasDerivWithinAt_flux`

Outside the range only the kinetic term is left.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.hasDerivWithinAt_flux
  (S : PhyslibColdAtoms.Scattering.ShortRange) (d : ℕ) (k : ℝ) {r : ℝ} (hr : S.range ≤ r) :
  HasDerivWithinAt (S.flux d k) (r ^ d * (-k ^ 2 * S.regular d k r)) (Set.Ici r) r
```

Hypotheses:

- `hr : S.range ≤ r`

### `PhyslibColdAtoms.Scattering.ShortRange.regular_core`

The wave vanishes at a hard core.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.regular_core (S : PhyslibColdAtoms.Scattering.ShortRange)
  (d : ℕ) (k : ℝ) (h : S.core ≠ 0) : S.regular d k S.core = 0
```

Hypotheses:

- `h : S.core ≠ 0`

### `PhyslibColdAtoms.Scattering.ShortRange.flux_core`

It leaves the core with `rᵈv' = 1`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.flux_core (S : PhyslibColdAtoms.Scattering.ShortRange)
  (d : ℕ) (k : ℝ) (h : S.core ≠ 0) : S.flux d k S.core = 1
```

Hypotheses:

- `h : S.core ≠ 0`

### `PhyslibColdAtoms.Scattering.ShortRange.regular_zero`

Without a core the wave starts at `1`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.regular_zero (S : PhyslibColdAtoms.Scattering.ShortRange)
  (d : ℕ) (k : ℝ) (h : S.core = 0) : S.regular d k 0 = 1
```

Hypotheses:

- `h : S.core = 0`

### `PhyslibColdAtoms.Scattering.ShortRange.flux_zero`

Without a core `rᵈv'` starts at `0`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.flux_zero (S : PhyslibColdAtoms.Scattering.ShortRange)
  (d : ℕ) (k : ℝ) (h : S.core = 0) : S.flux d k 0 = 0
```

Hypotheses:

- `h : S.core = 0`

### `PhyslibColdAtoms.Scattering.ShortRange.regular_ne_zero_or_flux_ne_zero`

Value and flux of the wave never vanish together.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.regular_ne_zero_or_flux_ne_zero
  (S : PhyslibColdAtoms.Scattering.ShortRange) (d : ℕ) (k : ℝ) {R : ℝ} (hR : 0 < R)
  (hcR : S.core ≤ R) : S.regular d k R ≠ 0 ∨ S.flux d k R ≠ 0
```

Hypotheses:

- `hR : 0 < R`
- `hcR : S.core ≤ R`
