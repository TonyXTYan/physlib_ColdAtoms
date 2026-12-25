# The coupling `g = 4πħ²a/m` from two atoms

Module `PhyslibColdAtoms.Scattering.Coupling`, source [`PhyslibColdAtoms/Scattering/Coupling.lean`](../../../PhyslibColdAtoms/Scattering/Coupling.lean).

## Overview

A contact term `g δ(x₁ - x₂)` acts on a wave that is `1` at contact with strength `g`. The true
potential `V` acts on the true zero-energy pair wave `ψ₀`, which is `1` far away but is bent at
short distance, with total strength `∫ V ψ₀ d³x`. This file proves that this number is exactly
`4πħ²a/m`, for every short-range potential without core. With a hard core the integral has no
meaning; the same number is then the flux of `∇ψ₀` through any sphere outside the range.

What is **not** proved here: that a gas of many atoms with potential `V` may be described by the contact
term. For repulsion and the lowest energy, `DiluteGas.GasLimit` proves it for a uniform dilute gas,
`DiluteGas.BoxLimit` for a fixed number of atoms in a large box, and `DiluteGas.TrapLimit` for a gas in a trap.
For excited states and for motion the step stays a hypothesis of the Gross-Pitaevskii and Bogoliubov files.

## Key results

* `pairWave_eq` : `ψ₀ = 1 - a/r` beyond the range; `tendsto_pairWave` : `ψ₀ → 1` far away.
* `integral_potential_mul_pairWave` : **`∫ V ψ₀ d³x = 4πħ²a/m`**, the `coupling` used for the
  condensate.
* `flux_pairWave` : `(ħ²/m) 4πr² ψ₀'(r) = 4πħ²a/m` for every `r > R`, hard core or not.
* `coupling_le_integral` : for repulsion `g ≤ ∫ V d³x`.
* `tendsto_coupling_born` : **Born approximation**: for the potential `lV`, `g(l)/l → ∫ V d³x`.

### `PhyslibColdAtoms.Scattering.integral_radial`

`∫ f(|x|) d³x = 4π ∫₀^∞ r² f(r) dr`.

```lean
theorem PhyslibColdAtoms.Scattering.integral_radial (f : ℝ → ℝ) :
  ∫ (x : PhyslibColdAtoms.Scattering.Space3), f ‖x‖ =
    4 * Real.pi * ∫ (r : ℝ) in Set.Ioi 0, r ^ 2 * f r
```

### `PhyslibColdAtoms.Scattering.integral_radial_of_range`

The same for a function that vanishes beyond `R`.

```lean
theorem PhyslibColdAtoms.Scattering.integral_radial_of_range {f : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
  (hf : ∀ (r : ℝ), R < r → f r = 0) :
  ∫ (x : PhyslibColdAtoms.Scattering.Space3), f ‖x‖ = 4 * Real.pi * ∫ (r : ℝ) in 0..R, r ^ 2 * f r
```

Hypotheses:

- `hR : 0 ≤ R`
- `hf : ∀ (r : ℝ), R < r → f r = 0`

### `PhyslibColdAtoms.Scattering.ShortRange.pairWave`

The zero-energy wave of a pair at distance `r`, scaled to `1` far away.

```lean
def PhyslibColdAtoms.Scattering.ShortRange.pairWave (S : PhyslibColdAtoms.Scattering.ShortRange)
  (r : ℝ) : ℝ
```

Definition:

```lean
noncomputable def pairWave (r : ℝ) : ℝ := S.u 0 r / (S.p 0 S.range * r)
```

### `PhyslibColdAtoms.Scattering.ShortRange.pairWave_eq`

Beyond the range `ψ₀ = 1 - a/r`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.pairWave_eq (S : PhyslibColdAtoms.Scattering.ShortRange)
  (hp : S.p 0 S.range ≠ 0) {r : ℝ} (hr : S.range ≤ r) (h0 : r ≠ 0) :
  S.pairWave r = 1 - S.scatteringLength / r
```

Hypotheses:

- `hp : S.p 0 S.range ≠ 0`
- `hr : S.range ≤ r`
- `h0 : r ≠ 0`

### `PhyslibColdAtoms.Scattering.ShortRange.tendsto_pairWave`

`ψ₀ → 1` far away.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.tendsto_pairWave (S : PhyslibColdAtoms.Scattering.ShortRange)
  (hp : S.p 0 S.range ≠ 0) : Filter.Tendsto S.pairWave Filter.atTop (nhds 1)
```

Hypotheses:

- `hp : S.p 0 S.range ≠ 0`

### `PhyslibColdAtoms.Scattering.ShortRange.integral_potential_mul_pairWave`

**The coupling from two atoms.** For a short-range potential without core,
`∫ V(|x|) ψ₀(|x|) d³x = 4πħ²a/m`, with `ψ₀` the zero-energy pair wave that is `1` far away.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.integral_potential_mul_pairWave
  (S : PhyslibColdAtoms.Scattering.ShortRange) {m : ℝ} (hc : S.core = 0) (hp : S.p 0 S.range ≠ 0) :
  ∫ (x : PhyslibColdAtoms.Scattering.Space3), S.potential m ‖x‖ * S.pairWave ‖x‖ =
    4 * Real.pi * ↑Constants.ℏ ^ 2 * S.scatteringLength / m
```

Hypotheses:

- `hc : S.core = 0`
- `hp : S.p 0 S.range ≠ 0`

### `PhyslibColdAtoms.Scattering.ShortRange.coupling_eq_integral`

**The coupling of the condensate files is this number**: `coupling T a = ∫ V ψ₀ d³x`, for atoms
of the mass in the trap `T`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.coupling_eq_integral
  (S : PhyslibColdAtoms.Scattering.ShortRange) (T : PhyslibColdAtoms.HarmonicTrap 3)
  (hc : S.core = 0) (hp : S.p 0 S.range ≠ 0) :
  PhyslibColdAtoms.ThomasFermi.coupling T S.scatteringLength =
    ∫ (x : PhyslibColdAtoms.Scattering.Space3), S.potential T.m ‖x‖ * S.pairWave ‖x‖
```

Hypotheses:

- `hc : S.core = 0`
- `hp : S.p 0 S.range ≠ 0`

### `PhyslibColdAtoms.Scattering.ShortRange.flux_pairWave`

**With or without a core**: `(ħ²/m)` times the flux `4πr² ψ₀'(r)` of the zero-energy wave
through a sphere of any radius `r > R` is `4πħ²a/m`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.flux_pairWave (S : PhyslibColdAtoms.Scattering.ShortRange)
  (m : ℝ) (hp : S.p 0 S.range ≠ 0) {r : ℝ} (hr : S.range < r) :
  ∃ s,
    HasDerivAt S.pairWave s r ∧
      ↑Constants.ℏ ^ 2 / m * (4 * Real.pi * r ^ 2 * s) =
        4 * Real.pi * ↑Constants.ℏ ^ 2 * S.scatteringLength / m
```

Hypotheses:

- `hp : S.p 0 S.range ≠ 0`
- `hr : S.range < r`

### `PhyslibColdAtoms.Scattering.ShortRange.integral_potential`

`∫ V d³x = (4πħ²/m) ∫₀ᴿ r² U dr`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.integral_potential
  (S : PhyslibColdAtoms.Scattering.ShortRange) (m : ℝ) (hR : 0 ≤ S.range) :
  ∫ (x : PhyslibColdAtoms.Scattering.Space3), S.potential m ‖x‖ =
    4 * Real.pi * ↑Constants.ℏ ^ 2 / m * ∫ (s : ℝ) in 0..S.range, s ^ 2 * S.U s
```

Hypotheses:

- `hR : 0 ≤ S.range`

### `PhyslibColdAtoms.Scattering.ShortRange.coupling_le_integral`

**For repulsion the bare potential overestimates the coupling**: `4πħ²a/m ≤ ∫ V d³x`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.coupling_le_integral
  (S : PhyslibColdAtoms.Scattering.ShortRange) {m : ℝ} (hm : 0 < m) (hc : S.core = 0)
  (hU : ∀ (r : ℝ), 0 ≤ r → 0 ≤ S.U r) :
  4 * Real.pi * ↑Constants.ℏ ^ 2 * S.scatteringLength / m ≤
    ∫ (x : PhyslibColdAtoms.Scattering.Space3), S.potential m ‖x‖
```

Hypotheses:

- `hm : 0 < m`
- `hc : S.core = 0`
- `hU : ∀ (r : ℝ), 0 ≤ r → 0 ≤ S.U r`

### `PhyslibColdAtoms.Scattering.ShortRange.tendsto_coupling_born`

**Born approximation of the coupling.** For the potential `lV` without core, of either sign,
the coupling divided by `l` tends to `∫ V d³x` as `l → 0`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.tendsto_coupling_born
  (S : PhyslibColdAtoms.Scattering.ShortRange) (m : ℝ) (hc : S.core = 0) :
  Filter.Tendsto (fun l => 4 * Real.pi * ↑Constants.ℏ ^ 2 * (S.scale l).scatteringLength / m / l)
    (nhdsWithin 0 {0}ᶜ) (nhds (∫ (x : PhyslibColdAtoms.Scattering.Space3), S.potential m ‖x‖))
```

Hypotheses:

- `hc : S.core = 0`
