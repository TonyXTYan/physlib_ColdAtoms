# Two atoms in a large sphere: the energy that the contact term reproduces

Module `PhyslibColdAtoms.Scattering.PairLevels`, source [`PhyslibColdAtoms/Scattering/PairLevels.lean`](../../../PhyslibColdAtoms/Scattering/PairLevels.lean).

## Overview

Two atoms are kept within a distance `L` of each other: the relative wave vanishes at `r = L`.
Without interaction the s-wave levels are `E⁰ₙ = ħ²(nπ/L)²/m`. This file finds the levels with the
true potential for large `L` and compares the shift with first-order perturbation theory for a
contact term `g δ(x₁ - x₂)`, which is `g |φₙ(0)|²`.

The two agree exactly when `g = 4πħ²a/m`. This is a second, independent reading of the coupling: the
first is `∫ V ψ₀ d³x` in `Coupling.lean`. It holds with a hard core too, where `V` itself could
never be treated as a small perturbation.

## Key results

* `ShortRange.exists_level` : for large `L` there is a level with `kL` within `1` of `nπ`.
* `ShortRange.tendsto_level_shift` : for any such levels, `L³(k² - (nπ/L)²) → 2π²n²a`.
* `freePairWave`, `integral_freePairWave_sq`, `tendsto_freePairWave` : the free level is normalised
  and has `|φₙ(0)|² = πn²/(2L³)`.
* `ShortRange.tendsto_energy_sub_contact` : **`L³ (Eₙ - E⁰ₙ - g|φₙ(0)|²) → 0` for `g = 4πħ²a/m`**.
* `ShortRange.eq_coupling_of_tendsto` : no other `g` does this.

## A. The levels with the true potential

### `PhyslibColdAtoms.Scattering.ShortRange.level_iff`

The condition for a level in terms of the distance `θ = kL - nπ` to the free level.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.level_iff (S : PhyslibColdAtoms.Scattering.ShortRange)
  {k : ℝ} (hk : k ≠ 0) (n : ℕ) {L : ℝ} (hL : S.range ≤ L) :
  S.u k L = 0 ↔
    S.cosPart k * Real.sin (k * L - ↑n * Real.pi) + S.sinPart k * Real.cos (k * L - ↑n * Real.pi) =
      0
```

Hypotheses:

- `hk : k ≠ 0`
- `hL : S.range ≤ L`

### `PhyslibColdAtoms.Scattering.ShortRange.one_lt_nat_mul_pi`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.one_lt_nat_mul_pi {n : ℕ} (hn : 1 ≤ n) : 1 < ↑n * Real.pi
```

Hypotheses:

- `hn : 1 ≤ n`

### `PhyslibColdAtoms.Scattering.ShortRange.exists_level`

**Levels exist**: for `n ≥ 1` and every large enough `L` there is a level with `kL` within `1`
of its free value `nπ`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.exists_level (S : PhyslibColdAtoms.Scattering.ShortRange)
  (hp : S.p 0 S.range ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
  ∀ᶠ (L : ℝ) in Filter.atTop, ∃ k, 0 < k ∧ |k * L - ↑n * Real.pi| ≤ 1 ∧ S.u k L = 0
```

Hypotheses:

- `hp : S.p 0 S.range ≠ 0`
- `hn : 1 ≤ n`

### `PhyslibColdAtoms.Scattering.ShortRange.tendsto_level_shift`

**The shift of the levels**: `L³ (k² - (nπ/L)²) → 2π²n²a`. It holds for any choice of levels
`k(L)` with `kL` within `1` of `nπ`, and depends on the potential only through `a`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.tendsto_level_shift
  (S : PhyslibColdAtoms.Scattering.ShortRange) (hp : S.p 0 S.range ≠ 0) {n : ℕ} (hn : 1 ≤ n)
  {k : ℝ → ℝ} (h1 : ∀ᶠ (L : ℝ) in Filter.atTop, |k L * L - ↑n * Real.pi| ≤ 1)
  (h0 : ∀ᶠ (L : ℝ) in Filter.atTop, S.u (k L) L = 0) :
  Filter.Tendsto (fun L => L ^ 3 * (k L ^ 2 - (↑n * Real.pi / L) ^ 2)) Filter.atTop
    (nhds (2 * Real.pi ^ 2 * ↑n ^ 2 * S.scatteringLength))
```

Hypotheses:

- `hp : S.p 0 S.range ≠ 0`
- `hn : 1 ≤ n`
- `h1 : ∀ᶠ (L : ℝ) in Filter.atTop, |k L * L - ↑n * Real.pi| ≤ 1`
- `h0 : ∀ᶠ (L : ℝ) in Filter.atTop, S.u (k L) L = 0`

## B. The free levels and the contact term

### `PhyslibColdAtoms.Scattering.freePairWave`

The `n`-th s-wave of two free atoms within a distance `L`: `sin(nπr/L)/(r√(2πL))`.

```lean
def PhyslibColdAtoms.Scattering.freePairWave (n : ℕ) (L r : ℝ) : ℝ
```

Definition:

```lean
noncomputable def freePairWave (n : ℕ) (L r : ℝ) : ℝ :=
  Real.sin (n * Real.pi / L * r) / (r * √(2 * Real.pi * L))
```

### `PhyslibColdAtoms.Scattering.integral_freePairWave_sq`

It is normalised: `∫_{|x| ≤ L} φₙ² d³x = 1`.

```lean
theorem PhyslibColdAtoms.Scattering.integral_freePairWave_sq {n : ℕ} (hn : 1 ≤ n) {L : ℝ} (hL : 0 < L) :
  ∫ (x : PhyslibColdAtoms.Scattering.Space3) in Metric.closedBall 0 L,
      PhyslibColdAtoms.Scattering.freePairWave n L ‖x‖ ^ 2 =
    1
```

Hypotheses:

- `hn : 1 ≤ n`
- `hL : 0 < L`

### `PhyslibColdAtoms.Scattering.tendsto_freePairWave`

Its value at contact: `φₙ(0) = nπ/(L√(2πL))`.

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_freePairWave (n : ℕ) (L : ℝ) :
  Filter.Tendsto (PhyslibColdAtoms.Scattering.freePairWave n L) (nhdsWithin 0 {0}ᶜ)
    (nhds (↑n * Real.pi / L / √(2 * Real.pi * L)))
```

### `PhyslibColdAtoms.Scattering.contactEnergy`

First-order energy of the contact term `g δ(x₁ - x₂)` in the `n`-th free level:
`g |φₙ(0)|²`.

```lean
def PhyslibColdAtoms.Scattering.contactEnergy (g : ℝ) (n : ℕ) (L : ℝ) : ℝ
```

Definition:

```lean
noncomputable def contactEnergy (g : ℝ) (n : ℕ) (L : ℝ) : ℝ :=
  g * (n * Real.pi / L / √(2 * Real.pi * L)) ^ 2
```

### `PhyslibColdAtoms.Scattering.contactEnergy_eq`

```lean
theorem PhyslibColdAtoms.Scattering.contactEnergy_eq (g : ℝ) (n : ℕ) {L : ℝ} (hL : 0 < L) :
  PhyslibColdAtoms.Scattering.contactEnergy g n L = g * (Real.pi * ↑n ^ 2 / (2 * L ^ 3))
```

Hypotheses:

- `hL : 0 < L`

### `PhyslibColdAtoms.Scattering.ShortRange.tendsto_energy_sub_contact_aux`

The energy shift, compared with a contact term of any strength `g`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.tendsto_energy_sub_contact_aux
  (S : PhyslibColdAtoms.Scattering.ShortRange) (hp : S.p 0 S.range ≠ 0) (m g : ℝ) {n : ℕ}
  (hn : 1 ≤ n) {k : ℝ → ℝ} (h1 : ∀ᶠ (L : ℝ) in Filter.atTop, |k L * L - ↑n * Real.pi| ≤ 1)
  (h0 : ∀ᶠ (L : ℝ) in Filter.atTop, S.u (k L) L = 0) :
  Filter.Tendsto
    (fun L =>
      L ^ 3 *
        (↑Constants.ℏ ^ 2 * k L ^ 2 / m - ↑Constants.ℏ ^ 2 * (↑n * Real.pi / L) ^ 2 / m -
          PhyslibColdAtoms.Scattering.contactEnergy g n L))
    Filter.atTop
    (nhds (Real.pi * ↑n ^ 2 / 2 * (4 * Real.pi * ↑Constants.ℏ ^ 2 * S.scatteringLength / m - g)))
```

Hypotheses:

- `hp : S.p 0 S.range ≠ 0`
- `hn : 1 ≤ n`
- `h1 : ∀ᶠ (L : ℝ) in Filter.atTop, |k L * L - ↑n * Real.pi| ≤ 1`
- `h0 : ∀ᶠ (L : ℝ) in Filter.atTop, S.u (k L) L = 0`

### `PhyslibColdAtoms.Scattering.ShortRange.tendsto_energy_sub_contact`

**The contact term reproduces the energy of two atoms.** With `g = 4πħ²a/m`, the true energy
shift of each s-wave level in a large sphere equals the first-order shift `g|φₙ(0)|²`, up to terms
smaller than `1/L³`. This holds for every short-range potential, with or without a hard core.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.tendsto_energy_sub_contact
  (S : PhyslibColdAtoms.Scattering.ShortRange) (hp : S.p 0 S.range ≠ 0) (m : ℝ) {n : ℕ} (hn : 1 ≤ n)
  {k : ℝ → ℝ} (h1 : ∀ᶠ (L : ℝ) in Filter.atTop, |k L * L - ↑n * Real.pi| ≤ 1)
  (h0 : ∀ᶠ (L : ℝ) in Filter.atTop, S.u (k L) L = 0) :
  Filter.Tendsto
    (fun L =>
      L ^ 3 *
        (↑Constants.ℏ ^ 2 * k L ^ 2 / m - ↑Constants.ℏ ^ 2 * (↑n * Real.pi / L) ^ 2 / m -
          PhyslibColdAtoms.Scattering.contactEnergy
            (4 * Real.pi * ↑Constants.ℏ ^ 2 * S.scatteringLength / m) n L))
    Filter.atTop (nhds 0)
```

Hypotheses:

- `hp : S.p 0 S.range ≠ 0`
- `hn : 1 ≤ n`
- `h1 : ∀ᶠ (L : ℝ) in Filter.atTop, |k L * L - ↑n * Real.pi| ≤ 1`
- `h0 : ∀ᶠ (L : ℝ) in Filter.atTop, S.u (k L) L = 0`

### `PhyslibColdAtoms.Scattering.ShortRange.eq_coupling_of_tendsto`

**No other coupling does**: if a contact term of strength `g` reproduces the shift of one level,
then `g = 4πħ²a/m`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.eq_coupling_of_tendsto
  (S : PhyslibColdAtoms.Scattering.ShortRange) (hp : S.p 0 S.range ≠ 0) (m : ℝ) {g : ℝ} {n : ℕ}
  (hn : 1 ≤ n) {k : ℝ → ℝ} (h1 : ∀ᶠ (L : ℝ) in Filter.atTop, |k L * L - ↑n * Real.pi| ≤ 1)
  (h0 : ∀ᶠ (L : ℝ) in Filter.atTop, S.u (k L) L = 0)
  (hg :
    Filter.Tendsto
      (fun L =>
        L ^ 3 *
          (↑Constants.ℏ ^ 2 * k L ^ 2 / m - ↑Constants.ℏ ^ 2 * (↑n * Real.pi / L) ^ 2 / m -
            PhyslibColdAtoms.Scattering.contactEnergy g n L))
      Filter.atTop (nhds 0)) :
  g = 4 * Real.pi * ↑Constants.ℏ ^ 2 * S.scatteringLength / m
```

Hypotheses:

- `hp : S.p 0 S.range ≠ 0`
- `hn : 1 ≤ n`
- `h1 : ∀ᶠ (L : ℝ) in Filter.atTop, |k L * L - ↑n * Real.pi| ≤ 1`
- `h0 : ∀ᶠ (L : ℝ) in Filter.atTop, S.u (k L) L = 0`
- `hg : Filter.Tendsto (fun L => L ^ 3 * (↑Constants.ℏ ^ 2 * k L ^ 2 / m - ↑Constants.ℏ ^ 2 * (↑n * Real.pi / L) ^ 2 / m - PhyslibColdAtoms.Scattering.contactEnergy g n L)) Filter.atTop (nhds 0)`

### `PhyslibColdAtoms.Scattering.ShortRange.exists_levels`

Levels as in `tendsto_energy_sub_contact` do exist, for every `n ≥ 1`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.exists_levels (S : PhyslibColdAtoms.Scattering.ShortRange)
  (hp : S.p 0 S.range ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
  ∃ k,
    (∀ᶠ (L : ℝ) in Filter.atTop, 0 < k L) ∧
      (∀ᶠ (L : ℝ) in Filter.atTop, |k L * L - ↑n * Real.pi| ≤ 1) ∧
        ∀ᶠ (L : ℝ) in Filter.atTop, S.u (k L) L = 0
```

Hypotheses:

- `hp : S.p 0 S.range ≠ 0`
- `hn : 1 ≤ n`
