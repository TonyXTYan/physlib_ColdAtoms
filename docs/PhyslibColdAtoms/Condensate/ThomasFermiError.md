# How good the Thomas-Fermi energy is

Module `PhyslibColdAtoms.Condensate.ThomasFermiError`, source [`PhyslibColdAtoms/Condensate/ThomasFermiError.lean`](../../../PhyslibColdAtoms/Condensate/ThomasFermiError.lean).

## Overview

`Condensate/ThomasFermi` drops the kinetic term of the Gross-Pitaevskii energy. Here the term is kept,

`𝓔[φ] = ∫ (ħ²/2m |∇φ|² + V |φ|² + ½ g |φ|⁴)`, `∫ |φ|² = N`,

and the lowest value of `𝓔` is compared with the Thomas-Fermi energy `𝓔_TF`. It is never smaller, and
with `μ` the Thomas-Fermi chemical potential and `δ = ħ²(ω₁² + ω₂² + ω₃²)/μ²` it exceeds `𝓔_TF` by a
factor of at most `(1 + 21 δ log(1 + 1/δ))/(1 - 15δ/2)²`. In terms of the number of atoms `δ` is
proportional to `(N a/a_ho)^{-4/5}`, so the ratio tends to one when `N a/a_ho` is large.

The upper bound comes from a trial wave. The Thomas-Fermi wave itself does not work, since its slope
at the edge of the cloud makes the kinetic energy infinite. It is replaced by the wave of
`Condensate/SmoothedProfile`. The numbers 21 and 15/2 are not optimal.

## Key results

* `IsWave`, `gpGround` : the waves of `N` atoms, and the lowest value of the energy
  `ManyAtoms.gpEnergy` over them.
* `energy_add_le_gpEnergy` : `𝓔_TF + kinetic energy + ½g ∫ (|φ|² - n_TF)² ≤ 𝓔[φ]` for every wave.
* `exists_trial` : a wave with `𝓔` at most the bound above.
* `gpGround_ge`, `gpGround_le` : the two bounds on the lowest energy.
* `density_error` : any wave with energy at most `𝓔_TF + η` has `½g ∫ (|φ|² - n_TF)² ≤ η`.
* `gpEnergy_of_minimiser`, `minimiser_density_error` : a minimiser in the sense of
  `Condensate/GrossPitaevskii` has the energy `gpGround`, and its density is this close to `n_TF`.
* `tendsto_energy_ratio` : `gpGround / 𝓔_TF → 1` as `N a / a_ho → ∞`.

## A. The Gross-Pitaevskii energy

### `PhyslibColdAtoms.ThomasFermi.gradSq_nonneg`

```lean
theorem PhyslibColdAtoms.ThomasFermi.gradSq_nonneg (φ : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ) :
  0 ≤ PhyslibColdAtoms.ManyAtoms.gradSq φ x
```

### `PhyslibColdAtoms.ThomasFermi.IsWave`

A wave of `N` atoms with finite kinetic, trap and interaction energy.

```lean
structure PhyslibColdAtoms.ThomasFermi.IsWave (T : PhyslibColdAtoms.HarmonicTrap 3) (N : ℝ)
  (φ : (Fin 3 → ℝ) → ℂ) : Prop
```

Definition:

```lean
structure IsWave (N : ℝ) (φ : (Fin 3 → ℝ) → ℂ) : Prop where
  contDiff : ContDiff ℝ 1 φ
  finite : FiniteEnergy (potential T) φ
  norm_eq : ∫ x, ‖φ x‖ ^ 2 = N
```

### `PhyslibColdAtoms.ThomasFermi.gpGround`

The lowest Gross-Pitaevskii energy of `N` atoms.

```lean
def PhyslibColdAtoms.ThomasFermi.gpGround (T : PhyslibColdAtoms.HarmonicTrap 3) (g N : ℝ) : ℝ
```

Definition:

```lean
noncomputable def gpGround (g N : ℝ) : ℝ :=
  sInf (gpEnergy T.m g (potential T) '' {φ | IsWave T N φ})
```

### `PhyslibColdAtoms.ThomasFermi.gpEnergy_eq`

The energy is the kinetic energy plus the functional without kinetic term.

```lean
theorem PhyslibColdAtoms.ThomasFermi.gpEnergy_eq {T : PhyslibColdAtoms.HarmonicTrap 3} {N : ℝ}
  {φ : (Fin 3 → ℝ) → ℂ} (h : PhyslibColdAtoms.ThomasFermi.IsWave T N φ) (g : ℝ) :
  PhyslibColdAtoms.ManyAtoms.gpEnergy T.m g (PhyslibColdAtoms.ThomasFermi.potential T) φ =
    (↑Constants.ℏ ^ 2 / (2 * T.m) *
        ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), PhyslibColdAtoms.ManyAtoms.gradSq φ x) +
      PhyslibColdAtoms.ThomasFermi.energy T g fun x => ‖φ x‖ ^ 2
```

Hypotheses:

- `h : PhyslibColdAtoms.ThomasFermi.IsWave T N φ`

### `PhyslibColdAtoms.ThomasFermi.energy_add_le_gpEnergy`

**Lower bound.** With as many atoms as the Thomas-Fermi cloud, every wave pays at least the
Thomas-Fermi energy, its kinetic energy, and `½ g ∫ (|φ|² - n_TF)²`.

```lean
theorem PhyslibColdAtoms.ThomasFermi.energy_add_le_gpEnergy {T : PhyslibColdAtoms.HarmonicTrap 3} {g μ : ℝ}
  {φ : (Fin 3 → ℝ) → ℂ} (hg : 0 < g) (hμ : 0 < μ)
  (h :
    PhyslibColdAtoms.ThomasFermi.IsWave T
      (∫ (x : Fin 3 → ℝ), PhyslibColdAtoms.ThomasFermi.density T g μ x) φ) :
  (PhyslibColdAtoms.ThomasFermi.energy T g (PhyslibColdAtoms.ThomasFermi.density T g μ) +
        ↑Constants.ℏ ^ 2 / (2 * T.m) *
          ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), PhyslibColdAtoms.ManyAtoms.gradSq φ x) +
      g / 2 * ∫ (x : Fin 3 → ℝ), (‖φ x‖ ^ 2 - PhyslibColdAtoms.ThomasFermi.density T g μ x) ^ 2 ≤
    PhyslibColdAtoms.ManyAtoms.gpEnergy T.m g (PhyslibColdAtoms.ThomasFermi.potential T) φ
```

Hypotheses:

- `hg : 0 < g`
- `hμ : 0 < μ`
- `h : PhyslibColdAtoms.ThomasFermi.IsWave T (∫ (x : Fin 3 → ℝ), PhyslibColdAtoms.ThomasFermi.density T g μ x) φ`

### `PhyslibColdAtoms.ThomasFermi.kinetic_nonneg`

```lean
theorem PhyslibColdAtoms.ThomasFermi.kinetic_nonneg (T : PhyslibColdAtoms.HarmonicTrap 3)
  (φ : (Fin 3 → ℝ) → ℂ) :
  0 ≤
    ↑Constants.ℏ ^ 2 / (2 * T.m) *
      ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), PhyslibColdAtoms.ManyAtoms.gradSq φ x
```

### `PhyslibColdAtoms.ThomasFermi.energy_le_gpEnergy`

```lean
theorem PhyslibColdAtoms.ThomasFermi.energy_le_gpEnergy {T : PhyslibColdAtoms.HarmonicTrap 3} {g μ : ℝ}
  {φ : (Fin 3 → ℝ) → ℂ} (hg : 0 < g) (hμ : 0 < μ)
  (h :
    PhyslibColdAtoms.ThomasFermi.IsWave T
      (∫ (x : Fin 3 → ℝ), PhyslibColdAtoms.ThomasFermi.density T g μ x) φ) :
  PhyslibColdAtoms.ThomasFermi.energy T g (PhyslibColdAtoms.ThomasFermi.density T g μ) ≤
    PhyslibColdAtoms.ManyAtoms.gpEnergy T.m g (PhyslibColdAtoms.ThomasFermi.potential T) φ
```

Hypotheses:

- `hg : 0 < g`
- `hμ : 0 < μ`
- `h : PhyslibColdAtoms.ThomasFermi.IsWave T (∫ (x : Fin 3 → ℝ), PhyslibColdAtoms.ThomasFermi.density T g μ x) φ`

### `PhyslibColdAtoms.ThomasFermi.density_error`

**The density is close to the Thomas-Fermi density** whenever the energy is.

```lean
theorem PhyslibColdAtoms.ThomasFermi.density_error {T : PhyslibColdAtoms.HarmonicTrap 3} {g μ : ℝ}
  {φ : (Fin 3 → ℝ) → ℂ} (hg : 0 < g) (hμ : 0 < μ)
  (h :
    PhyslibColdAtoms.ThomasFermi.IsWave T
      (∫ (x : Fin 3 → ℝ), PhyslibColdAtoms.ThomasFermi.density T g μ x) φ)
  {η : ℝ}
  (he :
    PhyslibColdAtoms.ManyAtoms.gpEnergy T.m g (PhyslibColdAtoms.ThomasFermi.potential T) φ ≤
      PhyslibColdAtoms.ThomasFermi.energy T g (PhyslibColdAtoms.ThomasFermi.density T g μ) + η) :
  g / 2 * ∫ (x : Fin 3 → ℝ), (‖φ x‖ ^ 2 - PhyslibColdAtoms.ThomasFermi.density T g μ x) ^ 2 ≤ η
```

Hypotheses:

- `hg : 0 < g`
- `hμ : 0 < μ`
- `h : PhyslibColdAtoms.ThomasFermi.IsWave T (∫ (x : Fin 3 → ℝ), PhyslibColdAtoms.ThomasFermi.density T g μ x) φ`
- `he : PhyslibColdAtoms.ManyAtoms.gpEnergy T.m g (PhyslibColdAtoms.ThomasFermi.potential T) φ ≤ PhyslibColdAtoms.ThomasFermi.energy T g (PhyslibColdAtoms.ThomasFermi.density T g μ) + η`

## B. The trial wave

### `PhyslibColdAtoms.ThomasFermi.sumSq`

`ω₁² + ω₂² + ω₃²`.

```lean
def PhyslibColdAtoms.ThomasFermi.sumSq (T : PhyslibColdAtoms.HarmonicTrap 3) : ℝ
```

Definition:

```lean
noncomputable def sumSq (T : HarmonicTrap 3) : ℝ := ∑ i, T.ω i ^ 2
```

### `PhyslibColdAtoms.ThomasFermi.sumSq_pos`

```lean
theorem PhyslibColdAtoms.ThomasFermi.sumSq_pos (T : PhyslibColdAtoms.HarmonicTrap 3) :
  0 < PhyslibColdAtoms.ThomasFermi.sumSq T
```

### `PhyslibColdAtoms.ThomasFermi.smoothWave`

The Thomas-Fermi wave with its edge smoothed, before normalisation.

```lean
def PhyslibColdAtoms.ThomasFermi.smoothWave (T : PhyslibColdAtoms.HarmonicTrap 3) (g μ ε : ℝ)
  (x : Fin 3 → ℝ) : ℝ
```

Definition:

```lean
noncomputable def smoothWave (g μ ε : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  √(μ / g) * cap ε (1 - potential T x / μ)
```

### `PhyslibColdAtoms.ThomasFermi.contDiff_potential`

```lean
theorem PhyslibColdAtoms.ThomasFermi.contDiff_potential {T : PhyslibColdAtoms.HarmonicTrap 3} :
  ContDiff ℝ 1 (PhyslibColdAtoms.ThomasFermi.potential T)
```

### `PhyslibColdAtoms.ThomasFermi.contDiff_smoothWave`

```lean
theorem PhyslibColdAtoms.ThomasFermi.contDiff_smoothWave {T : PhyslibColdAtoms.HarmonicTrap 3} {g μ ε : ℝ}
  (hε : 0 < ε) : ContDiff ℝ 1 (PhyslibColdAtoms.ThomasFermi.smoothWave T g μ ε)
```

Hypotheses:

- `hε : 0 < ε`

### `PhyslibColdAtoms.ThomasFermi.potential_slice`

```lean
theorem PhyslibColdAtoms.ThomasFermi.potential_slice {T : PhyslibColdAtoms.HarmonicTrap 3} (x : Fin 3 → ℝ)
  (i : Fin 3) (y : ℝ) :
  PhyslibColdAtoms.ThomasFermi.potential T (Function.update x i y) =
    PhyslibColdAtoms.ThomasFermi.potential T x + T.m / 2 * T.ω i ^ 2 * (y ^ 2 - x i ^ 2)
```

### `PhyslibColdAtoms.ThomasFermi.partialD_smooth`

Slope of the trial wave along axis `i`.

```lean
theorem PhyslibColdAtoms.ThomasFermi.partialD_smooth {T : PhyslibColdAtoms.HarmonicTrap 3} {g μ : ℝ} (l : ℝ)
  {ε : ℝ} (hε : 0 < ε) (x : Fin 3 → ℝ) (i : Fin 3) :
  PhyslibColdAtoms.ManyAtoms.partialD i
      (fun x => ↑(l * PhyslibColdAtoms.ThomasFermi.smoothWave T g μ ε x)) x =
    ↑(l *
        (√(μ / g) *
          (PhyslibColdAtoms.ThomasFermi.capSlope ε
              (1 - PhyslibColdAtoms.ThomasFermi.potential T x / μ) *
            (-(T.m * T.ω i ^ 2 * x i) / μ))))
```

Hypotheses:

- `hε : 0 < ε`

### `PhyslibColdAtoms.ThomasFermi.gradSq_smooth`

```lean
theorem PhyslibColdAtoms.ThomasFermi.gradSq_smooth {T : PhyslibColdAtoms.HarmonicTrap 3} {g μ : ℝ} (l : ℝ)
  (hg : 0 < g) (hμ : 0 < μ) {ε : ℝ} (hε : 0 < ε) (x : Fin 3 → ℝ) :
  PhyslibColdAtoms.ManyAtoms.gradSq
      (fun x => ↑(l * PhyslibColdAtoms.ThomasFermi.smoothWave T g μ ε x)) x =
    l ^ 2 *
      (T.m ^ 2 / (μ * g) *
          PhyslibColdAtoms.ThomasFermi.capSlope ε
              (1 - PhyslibColdAtoms.ThomasFermi.potential T x / μ) ^
            2 *
        ∑ i, T.ω i ^ 4 * x i ^ 2)
```

Hypotheses:

- `hg : 0 < g`
- `hμ : 0 < μ`
- `hε : 0 < ε`

### `PhyslibColdAtoms.ThomasFermi.sum_pow_four_le`

`∑ ωᵢ⁴ xᵢ² ≤ (∑ ωᵢ²) · 2V/m`.

```lean
theorem PhyslibColdAtoms.ThomasFermi.sum_pow_four_le {T : PhyslibColdAtoms.HarmonicTrap 3} (x : Fin 3 → ℝ) :
  ∑ i, T.ω i ^ 4 * x i ^ 2 ≤
    PhyslibColdAtoms.ThomasFermi.sumSq T * (2 * PhyslibColdAtoms.ThomasFermi.potential T x / T.m)
```

## C. Three radial integrals

## D. Bounds on the trial wave

### `PhyslibColdAtoms.ThomasFermi.smooth_sq_le`

The trial density is nowhere above the Thomas-Fermi density.

```lean
theorem PhyslibColdAtoms.ThomasFermi.smooth_sq_le {T : PhyslibColdAtoms.HarmonicTrap 3} {g μ ε : ℝ}
  (hg : 0 < g) (hμ : 0 < μ) (hε : 0 < ε) (x : Fin 3 → ℝ) :
  PhyslibColdAtoms.ThomasFermi.smoothWave T g μ ε x ^ 2 ≤
    PhyslibColdAtoms.ThomasFermi.density T g μ x
```

Hypotheses:

- `hg : 0 < g`
- `hμ : 0 < μ`
- `hε : 0 < ε`

## E. The upper bound

### `PhyslibColdAtoms.ThomasFermi.number_pos`

```lean
theorem PhyslibColdAtoms.ThomasFermi.number_pos {T : PhyslibColdAtoms.HarmonicTrap 3} {g μ : ℝ} (hg : 0 < g)
  (hμ : 0 < μ) : 0 < ∫ (x : Fin 3 → ℝ), PhyslibColdAtoms.ThomasFermi.density T g μ x
```

Hypotheses:

- `hg : 0 < g`
- `hμ : 0 < μ`

### `PhyslibColdAtoms.ThomasFermi.energy_density_pos`

```lean
theorem PhyslibColdAtoms.ThomasFermi.energy_density_pos {T : PhyslibColdAtoms.HarmonicTrap 3} {g μ : ℝ}
  (hg : 0 < g) (hμ : 0 < μ) :
  0 < PhyslibColdAtoms.ThomasFermi.energy T g (PhyslibColdAtoms.ThomasFermi.density T g μ)
```

Hypotheses:

- `hg : 0 < g`
- `hμ : 0 < μ`

### `PhyslibColdAtoms.ThomasFermi.exists_trial`

**A trial wave** with as many atoms as the Thomas-Fermi cloud and little more energy.

```lean
theorem PhyslibColdAtoms.ThomasFermi.exists_trial {T : PhyslibColdAtoms.HarmonicTrap 3} {g μ : ℝ}
  (hg : 0 < g) (hμ : 0 < μ) {ε : ℝ} (hε : 0 < ε) (hε1 : 15 / 2 * ε < 1) :
  ∃ φ,
    PhyslibColdAtoms.ThomasFermi.IsWave T
        (∫ (x : Fin 3 → ℝ), PhyslibColdAtoms.ThomasFermi.density T g μ x) φ ∧
      HasCompactSupport φ ∧
        PhyslibColdAtoms.ManyAtoms.gpEnergy T.m g (PhyslibColdAtoms.ThomasFermi.potential T) φ ≤
          (1 +
                21 * (↑Constants.ℏ ^ 2 * PhyslibColdAtoms.ThomasFermi.sumSq T / μ ^ 2) *
                  Real.log (1 + 1 / ε)) /
              (1 - 15 / 2 * ε) ^ 2 *
            PhyslibColdAtoms.ThomasFermi.energy T g (PhyslibColdAtoms.ThomasFermi.density T g μ)
```

Hypotheses:

- `hg : 0 < g`
- `hμ : 0 < μ`
- `hε : 0 < ε`
- `hε1 : 15 / 2 * ε < 1`

### `PhyslibColdAtoms.ThomasFermi.gpGround_ge`

**Lower bound on the lowest energy.**

```lean
theorem PhyslibColdAtoms.ThomasFermi.gpGround_ge {T : PhyslibColdAtoms.HarmonicTrap 3} {g μ : ℝ}
  (hg : 0 < g) (hμ : 0 < μ) :
  PhyslibColdAtoms.ThomasFermi.energy T g (PhyslibColdAtoms.ThomasFermi.density T g μ) ≤
    PhyslibColdAtoms.ThomasFermi.gpGround T g
      (∫ (x : Fin 3 → ℝ), PhyslibColdAtoms.ThomasFermi.density T g μ x)
```

Hypotheses:

- `hg : 0 < g`
- `hμ : 0 < μ`

### `PhyslibColdAtoms.ThomasFermi.gpGround_le`

**Upper bound on the lowest energy**, for every `0 < ε < 2/15`.

```lean
theorem PhyslibColdAtoms.ThomasFermi.gpGround_le {T : PhyslibColdAtoms.HarmonicTrap 3} {g μ : ℝ}
  (hg : 0 < g) (hμ : 0 < μ) {ε : ℝ} (hε : 0 < ε) (hε1 : 15 / 2 * ε < 1) :
  PhyslibColdAtoms.ThomasFermi.gpGround T g
      (∫ (x : Fin 3 → ℝ), PhyslibColdAtoms.ThomasFermi.density T g μ x) ≤
    (1 +
          21 * (↑Constants.ℏ ^ 2 * PhyslibColdAtoms.ThomasFermi.sumSq T / μ ^ 2) *
            Real.log (1 + 1 / ε)) /
        (1 - 15 / 2 * ε) ^ 2 *
      PhyslibColdAtoms.ThomasFermi.energy T g (PhyslibColdAtoms.ThomasFermi.density T g μ)
```

Hypotheses:

- `hg : 0 < g`
- `hμ : 0 < μ`
- `hε : 0 < ε`
- `hε1 : 15 / 2 * ε < 1`

### `PhyslibColdAtoms.ThomasFermi.gpEnergy_of_minimiser`

A minimiser, as in `Condensate/GrossPitaevskii`, has the lowest energy.

```lean
theorem PhyslibColdAtoms.ThomasFermi.gpEnergy_of_minimiser {T : PhyslibColdAtoms.HarmonicTrap 3} {g N : ℝ}
  {φ : (Fin 3 → ℝ) → ℂ} (h : PhyslibColdAtoms.ThomasFermi.IsWave T N φ)
  (hm :
    PhyslibColdAtoms.GrossPitaevskii.IsMinimiser T.m g (PhyslibColdAtoms.ThomasFermi.potential T)
      φ) :
  PhyslibColdAtoms.ManyAtoms.gpEnergy T.m g (PhyslibColdAtoms.ThomasFermi.potential T) φ =
    PhyslibColdAtoms.ThomasFermi.gpGround T g N
```

Hypotheses:

- `h : PhyslibColdAtoms.ThomasFermi.IsWave T N φ`
- `hm : PhyslibColdAtoms.GrossPitaevskii.IsMinimiser T.m g (PhyslibColdAtoms.ThomasFermi.potential T) φ`

### `PhyslibColdAtoms.ThomasFermi.minimiser_density_error`

**Density of a minimiser**: `½g ∫ (|φ|² - n_TF)²` is at most the excess of the upper bound.

```lean
theorem PhyslibColdAtoms.ThomasFermi.minimiser_density_error {T : PhyslibColdAtoms.HarmonicTrap 3} {g μ : ℝ}
  {φ : (Fin 3 → ℝ) → ℂ} (hg : 0 < g) (hμ : 0 < μ)
  (h :
    PhyslibColdAtoms.ThomasFermi.IsWave T
      (∫ (x : Fin 3 → ℝ), PhyslibColdAtoms.ThomasFermi.density T g μ x) φ)
  (hm :
    PhyslibColdAtoms.GrossPitaevskii.IsMinimiser T.m g (PhyslibColdAtoms.ThomasFermi.potential T) φ)
  {ε : ℝ} (hε : 0 < ε) (hε1 : 15 / 2 * ε < 1) :
  g / 2 * ∫ (x : Fin 3 → ℝ), (‖φ x‖ ^ 2 - PhyslibColdAtoms.ThomasFermi.density T g μ x) ^ 2 ≤
    ((1 +
            21 * (↑Constants.ℏ ^ 2 * PhyslibColdAtoms.ThomasFermi.sumSq T / μ ^ 2) *
              Real.log (1 + 1 / ε)) /
          (1 - 15 / 2 * ε) ^ 2 -
        1) *
      PhyslibColdAtoms.ThomasFermi.energy T g (PhyslibColdAtoms.ThomasFermi.density T g μ)
```

Hypotheses:

- `hg : 0 < g`
- `hμ : 0 < μ`
- `h : PhyslibColdAtoms.ThomasFermi.IsWave T (∫ (x : Fin 3 → ℝ), PhyslibColdAtoms.ThomasFermi.density T g μ x) φ`
- `hm : PhyslibColdAtoms.GrossPitaevskii.IsMinimiser T.m g (PhyslibColdAtoms.ThomasFermi.potential T) φ`
- `hε : 0 < ε`
- `hε1 : 15 / 2 * ε < 1`

## F. Many atoms

### `PhyslibColdAtoms.ThomasFermi.errorFactor`

The bound with `ε = δ = ħ²(ω₁² + ω₂² + ω₃²)/μ²`.

```lean
def PhyslibColdAtoms.ThomasFermi.errorFactor («δ» : ℝ) : ℝ
```

Definition:

```lean
noncomputable def errorFactor (δ : ℝ) : ℝ :=
  (1 + 21 * δ * Real.log (1 + 1 / δ)) / (1 - 15 / 2 * δ) ^ 2
```

### `PhyslibColdAtoms.ThomasFermi.tendsto_errorFactor`

```lean
theorem PhyslibColdAtoms.ThomasFermi.tendsto_errorFactor :
  Filter.Tendsto PhyslibColdAtoms.ThomasFermi.errorFactor (nhdsWithin 0 (Set.Ioi 0)) (nhds 1)
```

### `PhyslibColdAtoms.ThomasFermi.meanFreq`

The geometric mean `ω̄ = (ω₁ω₂ω₃)^{1/3}`.

```lean
def PhyslibColdAtoms.ThomasFermi.meanFreq (T : PhyslibColdAtoms.HarmonicTrap 3) : ℝ
```

Definition:

```lean
noncomputable def meanFreq : ℝ := (T.ω 0 * T.ω 1 * T.ω 2) ^ ((3 : ℝ)⁻¹)
```

### `PhyslibColdAtoms.ThomasFermi.oscLength`

The oscillator length `a_ho = √(ħ/mω̄)`.

```lean
def PhyslibColdAtoms.ThomasFermi.oscLength (T : PhyslibColdAtoms.HarmonicTrap 3) : ℝ
```

Definition:

```lean
noncomputable def oscLength : ℝ := √(ℏ / (T.m * meanFreq T))
```

### `PhyslibColdAtoms.ThomasFermi.chemPot`

The Thomas-Fermi chemical potential `(ħω̄/2)(15 N a/a_ho)^{2/5}` of `N` atoms.

```lean
def PhyslibColdAtoms.ThomasFermi.chemPot (T : PhyslibColdAtoms.HarmonicTrap 3) (a N : ℝ) : ℝ
```

Definition:

```lean
noncomputable def chemPot (a N : ℝ) : ℝ :=
  ℏ * meanFreq T / 2 * (15 * N * a / oscLength T) ^ ((2 : ℝ) / 5)
```

### `PhyslibColdAtoms.ThomasFermi.meanFreq_pos`

```lean
theorem PhyslibColdAtoms.ThomasFermi.meanFreq_pos (T : PhyslibColdAtoms.HarmonicTrap 3) :
  0 < PhyslibColdAtoms.ThomasFermi.meanFreq T
```

### `PhyslibColdAtoms.ThomasFermi.oscLength_pos`

```lean
theorem PhyslibColdAtoms.ThomasFermi.oscLength_pos (T : PhyslibColdAtoms.HarmonicTrap 3) :
  0 < PhyslibColdAtoms.ThomasFermi.oscLength T
```

### `PhyslibColdAtoms.ThomasFermi.coupling_pos`

```lean
theorem PhyslibColdAtoms.ThomasFermi.coupling_pos {T : PhyslibColdAtoms.HarmonicTrap 3} {a : ℝ}
  (ha : 0 < a) : 0 < PhyslibColdAtoms.ThomasFermi.coupling T a
```

Hypotheses:

- `ha : 0 < a`

### `PhyslibColdAtoms.ThomasFermi.chemPot_pos`

```lean
theorem PhyslibColdAtoms.ThomasFermi.chemPot_pos {T : PhyslibColdAtoms.HarmonicTrap 3} {a N : ℝ}
  (ha : 0 < a) (hN : 0 < N) : 0 < PhyslibColdAtoms.ThomasFermi.chemPot T a N
```

Hypotheses:

- `ha : 0 < a`
- `hN : 0 < N`

### `PhyslibColdAtoms.ThomasFermi.integral_density_chemPot`

**This chemical potential does give `N` atoms.**

```lean
theorem PhyslibColdAtoms.ThomasFermi.integral_density_chemPot {T : PhyslibColdAtoms.HarmonicTrap 3}
  {a N : ℝ} (ha : 0 < a) (hN : 0 < N) :
  ∫ (x : Fin 3 → ℝ),
      PhyslibColdAtoms.ThomasFermi.density T (PhyslibColdAtoms.ThomasFermi.coupling T a)
        (PhyslibColdAtoms.ThomasFermi.chemPot T a N) x =
    N
```

Hypotheses:

- `ha : 0 < a`
- `hN : 0 < N`

### `PhyslibColdAtoms.ThomasFermi.delta_eq`

`δ = 4 (ω₁² + ω₂² + ω₃²)/ω̄² · (15 N a/a_ho)^{-4/5}`.

```lean
theorem PhyslibColdAtoms.ThomasFermi.delta_eq {T : PhyslibColdAtoms.HarmonicTrap 3} {a N : ℝ} (ha : 0 < a)
  (hN : 0 < N) :
  ↑Constants.ℏ ^ 2 * PhyslibColdAtoms.ThomasFermi.sumSq T /
      PhyslibColdAtoms.ThomasFermi.chemPot T a N ^ 2 =
    4 * PhyslibColdAtoms.ThomasFermi.sumSq T / PhyslibColdAtoms.ThomasFermi.meanFreq T ^ 2 *
      (15 * N * a / PhyslibColdAtoms.ThomasFermi.oscLength T) ^ (-(4 / 5))
```

Hypotheses:

- `ha : 0 < a`
- `hN : 0 < N`

### `PhyslibColdAtoms.ThomasFermi.tendsto_energy_ratio`

**The Gross-Pitaevskii energy tends to the Thomas-Fermi energy.** In a fixed trap let `N` atoms
have scattering length `a > 0`, with `N a / a_ho → ∞` in any way. Then the lowest Gross-Pitaevskii
energy divided by the Thomas-Fermi energy tends to one.

```lean
theorem PhyslibColdAtoms.ThomasFermi.tendsto_energy_ratio.{u_1} {T : PhyslibColdAtoms.HarmonicTrap 3}
  {ι : Type u_1} {l : Filter ι} {N a : ι → ℝ} (hN : ∀ (i : ι), 0 < N i) (ha : ∀ (i : ι), 0 < a i)
  (h :
    Filter.Tendsto (fun i => N i * a i / PhyslibColdAtoms.ThomasFermi.oscLength T) l Filter.atTop) :
  Filter.Tendsto
    (fun i =>
      PhyslibColdAtoms.ThomasFermi.gpGround T (PhyslibColdAtoms.ThomasFermi.coupling T (a i))
          (N i) /
        PhyslibColdAtoms.ThomasFermi.energy T (PhyslibColdAtoms.ThomasFermi.coupling T (a i))
          (PhyslibColdAtoms.ThomasFermi.density T (PhyslibColdAtoms.ThomasFermi.coupling T (a i))
            (PhyslibColdAtoms.ThomasFermi.chemPot T (a i) (N i))))
    l (nhds 1)
```

Hypotheses:

- `hN : ∀ (i : ι), 0 < N i`
- `ha : ∀ (i : ι), 0 < a i`
- `h : Filter.Tendsto (fun i => N i * a i / PhyslibColdAtoms.ThomasFermi.oscLength T) l Filter.atTop`
