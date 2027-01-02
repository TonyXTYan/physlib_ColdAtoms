# Hanbury Brown and Twiss correlations of a gas released from a trap

Module `PhyslibColdAtoms.Correlations.TrappedGas`, source [`PhyslibColdAtoms/Correlations/TrappedGas.lean`](../../../PhyslibColdAtoms/Correlations/TrappedGas.lean).

## Overview

An ideal gas in thermal equilibrium in a harmonic trap is released and falls on a detector. The chance
to count two atoms at `x` and `y` at time `t`, compared with independent atoms, is
`g⁽²⁾(x, y) = 1 + |g⁽¹⁾(x, y)|²` for bosons and `1 - |g⁽¹⁾(x, y)|²` for fermions. Here `g⁽¹⁾` is found
exactly, at any temperature and any time: the sum over all levels of the trap is a sum of Gaussians.
For a dilute gas one Gaussian is left,

  `|g⁽¹⁾(x, y)|² = exp(-∑ᵢ (xᵢ - yᵢ)²/Lᵢ²)`,  `Lᵢ² = (1 + ωᵢ²t²) ξᵢ² sinh(ħωᵢ/k_BT)`,

with `ξᵢ² = ħ/mωᵢ`. This is `Lᵢ = (ħt/m sᵢ) √(1 + 1/ωᵢ²t²) cosh(ħωᵢ/2k_BT)` with `sᵢ` the size of the
cloud in the trap: the textbook length `ħt/ms` of a source of size `s`, times two factors that tend to
one after a long flight and for a warm gas.

## Key results

* `conj_released_mul` : during the flight the levels only stretch and pick up a common phase.
* `hasSum_occ_wave` : the sum over levels for the Bose and Fermi occupations is a sum of Gaussians.
* `norm_sq_g1_released` : `|g⁽¹⁾|²` of the released gas, exact.
* `tendsto_g2_released_bose`, `tendsto_g2_released_fermi` : `g⁽²⁾` of the released gas, from the thermal
  state on the Fock space; `coherence_self` : it is `2` or `0` at one point.
* `tendsto_coherence` : a dilute gas, `z → 0`; `norm_sq_g1_classical` : Boltzmann weights.
* `sourceDensity`, `hbtLength_sq`, `le_hbtLength` : the length in terms of the size of the source.

## Hypotheses

No interactions, before or after the release. The atoms are in thermal equilibrium in the trap with a
fugacity `0 < z < 1` (energies counted from the lowest level), so there is no condensate. Both atoms are
seen at the same time `t`, with perfect resolution. The field contains finitely many levels, and `g⁽²⁾`
is the limit in which all are included.

## A. From sums over levels to `g⁽¹⁾`

### `PhyslibColdAtoms.Correlations.norm_sq_modeG1Inf`

If the sums over the modes are known, up to a phase `c`, so is `|g⁽¹⁾|²`.

```lean
theorem PhyslibColdAtoms.Correlations.norm_sq_modeG1Inf.{u_1, u_2} {K : Type u_1} {X : Type u_2} {n : K → ℝ}
  {u : K → X → ℂ} {r r' : X} {c : ℂ} (hc : ‖c‖ = 1) {a ρ ρ' : ℝ}
  (h : HasSum (fun p => ↑(n p) * ((starRingEnd ℂ) (u p r) * u p r')) (c * ↑a))
  (h1 : HasSum (fun p => n p * ‖u p r‖ ^ 2) ρ) (h2 : HasSum (fun p => n p * ‖u p r'‖ ^ 2) ρ')
  (hρ : 0 < ρ) (hρ' : 0 < ρ') :
  ‖PhyslibQuantumMechanics.ManyParticles.modeG1Inf n u r r'‖ ^ 2 = a ^ 2 / (ρ * ρ')
```

Hypotheses:

- `hc : ‖c‖ = 1`
- `h : HasSum (fun p => ↑(n p) * ((starRingEnd ℂ) (u p r) * u p r')) (c * ↑a)`
- `h1 : HasSum (fun p => n p * ‖u p r‖ ^ 2) ρ`
- `h2 : HasSum (fun p => n p * ‖u p r'‖ ^ 2) ρ'`
- `hρ : 0 < ρ`
- `hρ' : 0 < ρ'`

## B. The sum over levels

### `PhyslibColdAtoms.Correlations.cloudSum`

The sum of Gaussians `∑ₗ ε (εz)^{l+1} K_{τ^{l+1}}(x, y)`, with `ε = 1` for bosons and `-1` for
fermions. The term `l` belongs to clusters of `l + 1` atoms.

```lean
def PhyslibColdAtoms.Correlations.cloudSum {d : ℕ} (ξ τ : Fin d → ℝ) (ε z : ℝ) (x y : Fin d → ℝ) : ℝ
```

Definition:

```lean
noncomputable def cloudSum (ξ τ : Fin d → ℝ) (ε z : ℝ) (x y : Fin d → ℝ) : ℝ :=
  ε * ∑' l : ℕ, (ε * z) ^ (l + 1) * mehlerD ξ (fun i => τ i ^ (l + 1)) x y
```

### `PhyslibColdAtoms.Correlations.cloudSum_comm`

```lean
theorem PhyslibColdAtoms.Correlations.cloudSum_comm {d : ℕ} (ξ τ : Fin d → ℝ) (ε z : ℝ) (x y : Fin d → ℝ) :
  PhyslibColdAtoms.Correlations.cloudSum ξ τ ε z x y =
    PhyslibColdAtoms.Correlations.cloudSum ξ τ ε z y x
```

### `PhyslibColdAtoms.Correlations.hasSum_occ_wave`

**The sum over all levels** with the occupations `n = zq/(1 - εzq)`, `q = ∏ τᵢ^{nᵢ}`: Bose-Einstein
for `ε = 1` and Fermi-Dirac for `ε = -1`.

```lean
theorem PhyslibColdAtoms.Correlations.hasSum_occ_wave {d : ℕ} {ξ τ : Fin d → ℝ} {ε z : ℝ}
  (hξ : ∀ (i : Fin d), 0 < ξ i) (h0 : ∀ (i : Fin d), 0 ≤ τ i) (h1 : ∀ (i : Fin d), τ i < 1)
  (hε : ε = 1 ∨ ε = -1) (hz : 0 ≤ z) (hz1 : z < 1) (x y : Fin d → ℝ) :
  HasSum
    (fun n =>
      PhyslibQuantumMechanics.ManyParticles.IsThermal.occ ε
          (fun n => z * PhyslibQuantumMechanics.Oscillator.boltzD τ n) n *
        (PhyslibQuantumMechanics.Oscillator.waveD ξ n x *
          PhyslibQuantumMechanics.Oscillator.waveD ξ n y))
    (PhyslibColdAtoms.Correlations.cloudSum ξ τ ε z x y)
```

Hypotheses:

- `hξ : ∀ (i : Fin d), 0 < ξ i`
- `h0 : ∀ (i : Fin d), 0 ≤ τ i`
- `h1 : ∀ (i : Fin d), τ i < 1`
- `hε : ε = 1 ∨ ε = -1`
- `hz : 0 ≤ z`
- `hz1 : z < 1`

### `PhyslibColdAtoms.Correlations.waveD_zero_ne`

The lowest level has no zeros.

```lean
theorem PhyslibColdAtoms.Correlations.waveD_zero_ne {d : ℕ} {ξ : Fin d → ℝ} (hξ : ∀ (i : Fin d), 0 < ξ i)
  (x : Fin d → ℝ) : PhyslibQuantumMechanics.Oscillator.waveD ξ 0 x ≠ 0
```

Hypotheses:

- `hξ : ∀ (i : Fin d), 0 < ξ i`

### `PhyslibColdAtoms.Correlations.cloudSum_pos`

The density is positive everywhere: the lowest level has no zeros.

```lean
theorem PhyslibColdAtoms.Correlations.cloudSum_pos {d : ℕ} {ξ τ : Fin d → ℝ} {ε z : ℝ}
  (hξ : ∀ (i : Fin d), 0 < ξ i) (h0 : ∀ (i : Fin d), 0 ≤ τ i) (h1 : ∀ (i : Fin d), τ i < 1)
  (hε : ε = 1 ∨ ε = -1) (hz : 0 < z) (hz1 : z < 1) (x : Fin d → ℝ) :
  0 < PhyslibColdAtoms.Correlations.cloudSum ξ τ ε z x x
```

Hypotheses:

- `hξ : ∀ (i : Fin d), 0 < ξ i`
- `h0 : ∀ (i : Fin d), 0 ≤ τ i`
- `h1 : ∀ (i : Fin d), τ i < 1`
- `hε : ε = 1 ∨ ε = -1`
- `hz : 0 < z`
- `hz1 : z < 1`

### `PhyslibColdAtoms.Correlations.coherence`

`|g⁽¹⁾|²` of the gas in the trap, `K(x, y)²/(K(x, x)K(y, y))` with the sums of Gaussians.

```lean
def PhyslibColdAtoms.Correlations.coherence {d : ℕ} (ξ τ : Fin d → ℝ) (ε z : ℝ) (x y : Fin d → ℝ) : ℝ
```

Definition:

```lean
noncomputable def coherence (ξ τ : Fin d → ℝ) (ε z : ℝ) (x y : Fin d → ℝ) : ℝ :=
  cloudSum ξ τ ε z x y ^ 2 / (cloudSum ξ τ ε z x x * cloudSum ξ τ ε z y y)
```

### `PhyslibColdAtoms.Correlations.coherence_self`

At one point the coherence is one, so `g⁽²⁾` is `2` for bosons and `0` for fermions.

```lean
theorem PhyslibColdAtoms.Correlations.coherence_self {d : ℕ} {ξ τ : Fin d → ℝ} {ε z : ℝ}
  (hξ : ∀ (i : Fin d), 0 < ξ i) (h0 : ∀ (i : Fin d), 0 ≤ τ i) (h1 : ∀ (i : Fin d), τ i < 1)
  (hε : ε = 1 ∨ ε = -1) (hz : 0 < z) (hz1 : z < 1) (x : Fin d → ℝ) :
  PhyslibColdAtoms.Correlations.coherence ξ τ ε z x x = 1
```

Hypotheses:

- `hξ : ∀ (i : Fin d), 0 < ξ i`
- `h0 : ∀ (i : Fin d), 0 ≤ τ i`
- `h1 : ∀ (i : Fin d), τ i < 1`
- `hε : ε = 1 ∨ ε = -1`
- `hz : 0 < z`
- `hz1 : z < 1`

### `PhyslibColdAtoms.Correlations.mehlerD_sq_div`

The square of `mehlerD_ratio`.

```lean
theorem PhyslibColdAtoms.Correlations.mehlerD_sq_div {d : ℕ} {ξ τ : Fin d → ℝ} (hξ : ∀ (i : Fin d), 0 < ξ i)
  (h : ∀ (i : Fin d), |τ i| < 1) (x y : Fin d → ℝ) :
  PhyslibQuantumMechanics.Oscillator.mehlerD ξ τ x y ^ 2 /
      (PhyslibQuantumMechanics.Oscillator.mehlerD ξ τ x x *
        PhyslibQuantumMechanics.Oscillator.mehlerD ξ τ y y) =
    Real.exp (-∑ i, 2 * τ i / (1 - τ i ^ 2) * (x i - y i) ^ 2 / ξ i ^ 2)
```

Hypotheses:

- `hξ : ∀ (i : Fin d), 0 < ξ i`
- `h : ∀ (i : Fin d), |τ i| < 1`

### `PhyslibColdAtoms.Correlations.tendsto_coherence`

**A dilute gas**: for `z → 0` one Gaussian is left, for bosons and for fermions.

```lean
theorem PhyslibColdAtoms.Correlations.tendsto_coherence {d : ℕ} {ξ τ : Fin d → ℝ} {ε : ℝ}
  (hξ : ∀ (i : Fin d), 0 < ξ i) (h0 : ∀ (i : Fin d), 0 ≤ τ i) (h1 : ∀ (i : Fin d), τ i < 1)
  (hε : ε = 1 ∨ ε = -1) (x y : Fin d → ℝ) :
  Filter.Tendsto (fun z => PhyslibColdAtoms.Correlations.coherence ξ τ ε z x y)
    (nhdsWithin 0 (Set.Ioi 0))
    (nhds (Real.exp (-∑ i, 2 * τ i / (1 - τ i ^ 2) * (x i - y i) ^ 2 / ξ i ^ 2)))
```

Hypotheses:

- `hξ : ∀ (i : Fin d), 0 < ξ i`
- `h0 : ∀ (i : Fin d), 0 ≤ τ i`
- `h1 : ∀ (i : Fin d), τ i < 1`
- `hε : ε = 1 ∨ ε = -1`

## C. The released gas

### `PhyslibColdAtoms.Correlations.trapLength`

The length `ξᵢ = √(ħ/mωᵢ)` of the trap along axis `i`.

```lean
def PhyslibColdAtoms.Correlations.trapLength {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d) (i : Fin d) :
  ℝ
```

Definition:

```lean
noncomputable def trapLength (i : Fin d) : ℝ := (T.axis i).ξ
```

### `PhyslibColdAtoms.Correlations.quantumFactor`

The factor `e^{-ħωᵢ/k_BT}` for one quantum along axis `i`.

```lean
def PhyslibColdAtoms.Correlations.quantumFactor {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d) (kT : ℝ)
  (i : Fin d) : ℝ
```

Definition:

```lean
noncomputable def quantumFactor (i : Fin d) : ℝ := Real.exp (-(T.quantum i / kT))
```

### `PhyslibColdAtoms.Correlations.levelFactor`

The Boltzmann factor `z e^{-E/k_BT}` of a level, with `E` counted from the lowest level.

```lean
def PhyslibColdAtoms.Correlations.levelFactor {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d) (kT z : ℝ)
  (n : Fin d → ℕ) : ℝ
```

Definition:

```lean
noncomputable def levelFactor (n : Fin d → ℕ) : ℝ :=
  z * Real.exp (-excitation (fun i => T.quantum i / kT) n)
```

### `PhyslibColdAtoms.Correlations.shrink`

The place in the trap that is stretched to `x` after the time `t`.

```lean
def PhyslibColdAtoms.Correlations.shrink {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d) (t : ℝ)
  (x : Fin d → ℝ) (i : Fin d) : ℝ
```

Definition:

```lean
noncomputable def shrink (x : Fin d → ℝ) (i : Fin d) : ℝ := x i / growth (T.ω i) t
```

### `PhyslibColdAtoms.Correlations.flightPhase`

The phase that all levels have in common after the flight.

```lean
def PhyslibColdAtoms.Correlations.flightPhase {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d) (t : ℝ)
  (x y : Fin d → ℝ) : ℂ
```

Definition:

```lean
noncomputable def flightPhase (x y : Fin d → ℝ) : ℂ := ∏ i, cexp (I * (T.m * (T.ω i ^ 2 * t /
  growth (T.ω i) t) / (2 * ℏ * growth (T.ω i) t) * (y i ^ 2 - x i ^ 2) : ℝ))
```

### `PhyslibColdAtoms.Correlations.trapLength_pos`

```lean
theorem PhyslibColdAtoms.Correlations.trapLength_pos {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (i : Fin d) : 0 < PhyslibColdAtoms.Correlations.trapLength T i
```

### `PhyslibColdAtoms.Correlations.quantumFactor_pos`

```lean
theorem PhyslibColdAtoms.Correlations.quantumFactor_pos {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (kT : ℝ) (i : Fin d) : 0 < PhyslibColdAtoms.Correlations.quantumFactor T kT i
```

### `PhyslibColdAtoms.Correlations.quantumFactor_lt_one`

```lean
theorem PhyslibColdAtoms.Correlations.quantumFactor_lt_one {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (kT : ℝ) (hT : 0 < kT) (i : Fin d) : PhyslibColdAtoms.Correlations.quantumFactor T kT i < 1
```

Hypotheses:

- `hT : 0 < kT`

### `PhyslibColdAtoms.Correlations.levelFactor_eq`

```lean
theorem PhyslibColdAtoms.Correlations.levelFactor_eq {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (kT z : ℝ) (n : Fin d → ℕ) :
  PhyslibColdAtoms.Correlations.levelFactor T kT z n =
    z *
      PhyslibQuantumMechanics.Oscillator.boltzD (PhyslibColdAtoms.Correlations.quantumFactor T kT) n
```

### `PhyslibColdAtoms.Correlations.norm_flightPhase`

```lean
theorem PhyslibColdAtoms.Correlations.norm_flightPhase {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d) (t : ℝ)
  (x y : Fin d → ℝ) : ‖PhyslibColdAtoms.Correlations.flightPhase T t x y‖ = 1
```

### `PhyslibColdAtoms.Correlations.conj_released_mul`

**During the flight the levels only stretch**: products of two waves of one level keep their form,
with a phase that is the same for all levels.

```lean
theorem PhyslibColdAtoms.Correlations.conj_released_mul {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (t : ℝ) (n : Fin d → ℕ) (x y : Fin d → ℝ) :
  (starRingEnd ℂ) (PhyslibColdAtoms.TimeOfFlight.released T n x t) *
      PhyslibColdAtoms.TimeOfFlight.released T n y t =
    PhyslibColdAtoms.Correlations.flightPhase T t x y *
      ↑((∏ i, PhyslibColdAtoms.TimeOfFlight.growth (T.ω i) t)⁻¹ *
          (PhyslibQuantumMechanics.Oscillator.waveD (PhyslibColdAtoms.Correlations.trapLength T) n
              (PhyslibColdAtoms.Correlations.shrink T t x) *
            PhyslibQuantumMechanics.Oscillator.waveD (PhyslibColdAtoms.Correlations.trapLength T) n
              (PhyslibColdAtoms.Correlations.shrink T t y)))
```

### `PhyslibColdAtoms.Correlations.flightWave`

The waves of the released levels, with the levels counted by `K`.

```lean
def PhyslibColdAtoms.Correlations.flightWave.{u_1} {d : ℕ} {K : Type u_1}
  (T : PhyslibColdAtoms.HarmonicTrap d) (t : ℝ) (e : K ≃ (Fin d → ℕ)) (k : K) (x : Fin d → ℝ) : ℂ
```

Definition:

```lean
noncomputable def flightWave (T : HarmonicTrap d) (t : ℝ) (e : K ≃ (Fin d → ℕ)) (k : K)
    (x : Fin d → ℝ) : ℂ := released T (e k) x t
```

### `PhyslibColdAtoms.Correlations.hasSum_flight`

**`G⁽¹⁾` of the released gas** as a sum of Gaussians.

```lean
theorem PhyslibColdAtoms.Correlations.hasSum_flight.{u_1} {d : ℕ} {T : PhyslibColdAtoms.HarmonicTrap d}
  {kT z : ℝ} (t : ℝ) {K : Type u_1} (e : K ≃ (Fin d → ℕ)) {ε : ℝ} (hT : 0 < kT)
  (hε : ε = 1 ∨ ε = -1) (hz : 0 < z) (hz1 : z < 1) (x y : Fin d → ℝ) :
  HasSum
    (fun k =>
      ↑(PhyslibQuantumMechanics.ManyParticles.IsThermal.occ ε
            (fun k => PhyslibColdAtoms.Correlations.levelFactor T kT z (e k)) k) *
        ((starRingEnd ℂ) (PhyslibColdAtoms.Correlations.flightWave T t e k x) *
          PhyslibColdAtoms.Correlations.flightWave T t e k y))
    (PhyslibColdAtoms.Correlations.flightPhase T t x y *
      ↑((∏ i, PhyslibColdAtoms.TimeOfFlight.growth (T.ω i) t)⁻¹ *
          PhyslibColdAtoms.Correlations.cloudSum (PhyslibColdAtoms.Correlations.trapLength T)
            (PhyslibColdAtoms.Correlations.quantumFactor T kT) ε z
            (PhyslibColdAtoms.Correlations.shrink T t x)
            (PhyslibColdAtoms.Correlations.shrink T t y)))
```

Hypotheses:

- `hT : 0 < kT`
- `hε : ε = 1 ∨ ε = -1`
- `hz : 0 < z`
- `hz1 : z < 1`

### `PhyslibColdAtoms.Correlations.hasSum_flight_density`

The density of the released gas.

```lean
theorem PhyslibColdAtoms.Correlations.hasSum_flight_density.{u_1} {d : ℕ}
  {T : PhyslibColdAtoms.HarmonicTrap d} {kT z : ℝ} (t : ℝ) {K : Type u_1} (e : K ≃ (Fin d → ℕ))
  {ε : ℝ} (hT : 0 < kT) (hε : ε = 1 ∨ ε = -1) (hz : 0 < z) (hz1 : z < 1) (x : Fin d → ℝ) :
  HasSum
    (fun k =>
      PhyslibQuantumMechanics.ManyParticles.IsThermal.occ ε
          (fun k => PhyslibColdAtoms.Correlations.levelFactor T kT z (e k)) k *
        ‖PhyslibColdAtoms.Correlations.flightWave T t e k x‖ ^ 2)
    ((∏ i, PhyslibColdAtoms.TimeOfFlight.growth (T.ω i) t)⁻¹ *
      PhyslibColdAtoms.Correlations.cloudSum (PhyslibColdAtoms.Correlations.trapLength T)
        (PhyslibColdAtoms.Correlations.quantumFactor T kT) ε z
        (PhyslibColdAtoms.Correlations.shrink T t x) (PhyslibColdAtoms.Correlations.shrink T t x))
```

Hypotheses:

- `hT : 0 < kT`
- `hε : ε = 1 ∨ ε = -1`
- `hz : 0 < z`
- `hz1 : z < 1`

### `PhyslibColdAtoms.Correlations.flight_density_pos`

```lean
theorem PhyslibColdAtoms.Correlations.flight_density_pos {d : ℕ} {T : PhyslibColdAtoms.HarmonicTrap d}
  {kT z : ℝ} (t : ℝ) {ε : ℝ} (hT : 0 < kT) (hε : ε = 1 ∨ ε = -1) (hz : 0 < z) (hz1 : z < 1)
  (x : Fin d → ℝ) :
  0 <
    (∏ i, PhyslibColdAtoms.TimeOfFlight.growth (T.ω i) t)⁻¹ *
      PhyslibColdAtoms.Correlations.cloudSum (PhyslibColdAtoms.Correlations.trapLength T)
        (PhyslibColdAtoms.Correlations.quantumFactor T kT) ε z
        (PhyslibColdAtoms.Correlations.shrink T t x) (PhyslibColdAtoms.Correlations.shrink T t x)
```

Hypotheses:

- `hT : 0 < kT`
- `hε : ε = 1 ∨ ε = -1`
- `hz : 0 < z`
- `hz1 : z < 1`

### `PhyslibColdAtoms.Correlations.norm_sq_g1_released`

**`|g⁽¹⁾|²` of the released gas**, exact at any temperature and any time: that of the gas in the trap
at the places that are stretched to `x` and `y`.

```lean
theorem PhyslibColdAtoms.Correlations.norm_sq_g1_released.{u_1} {d : ℕ}
  {T : PhyslibColdAtoms.HarmonicTrap d} {kT z : ℝ} (t : ℝ) {K : Type u_1} (e : K ≃ (Fin d → ℕ))
  {ε : ℝ} (hT : 0 < kT) (hε : ε = 1 ∨ ε = -1) (hz : 0 < z) (hz1 : z < 1) (x y : Fin d → ℝ) :
  ‖PhyslibQuantumMechanics.ManyParticles.modeG1Inf
          (PhyslibQuantumMechanics.ManyParticles.IsThermal.occ ε fun k =>
            PhyslibColdAtoms.Correlations.levelFactor T kT z (e k))
          (PhyslibColdAtoms.Correlations.flightWave T t e) x y‖ ^
      2 =
    PhyslibColdAtoms.Correlations.coherence (PhyslibColdAtoms.Correlations.trapLength T)
      (PhyslibColdAtoms.Correlations.quantumFactor T kT) ε z
      (PhyslibColdAtoms.Correlations.shrink T t x) (PhyslibColdAtoms.Correlations.shrink T t y)
```

Hypotheses:

- `hT : 0 < kT`
- `hε : ε = 1 ∨ ε = -1`
- `hz : 0 < z`
- `hz1 : z < 1`

### `PhyslibColdAtoms.Correlations.summable_levelFactor`

The Boltzmann factors of the levels define a thermal state.

```lean
theorem PhyslibColdAtoms.Correlations.summable_levelFactor.{u_1} {d : ℕ}
  {T : PhyslibColdAtoms.HarmonicTrap d} {kT z : ℝ} {K : Type u_1} (e : K ≃ (Fin d → ℕ))
  (hT : 0 < kT) : Summable fun k => PhyslibColdAtoms.Correlations.levelFactor T kT z (e k)
```

Hypotheses:

- `hT : 0 < kT`

### `PhyslibColdAtoms.Correlations.levelFactor_nonneg`

```lean
theorem PhyslibColdAtoms.Correlations.levelFactor_nonneg {d : ℕ} {T : PhyslibColdAtoms.HarmonicTrap d}
  {kT z : ℝ} (hz : 0 < z) (n : Fin d → ℕ) : 0 ≤ PhyslibColdAtoms.Correlations.levelFactor T kT z n
```

Hypotheses:

- `hz : 0 < z`

### `PhyslibColdAtoms.Correlations.levelFactor_lt_one`

```lean
theorem PhyslibColdAtoms.Correlations.levelFactor_lt_one {d : ℕ} {T : PhyslibColdAtoms.HarmonicTrap d}
  {kT z : ℝ} (hT : 0 < kT) (hz : 0 < z) (hz1 : z < 1) (n : Fin d → ℕ) :
  PhyslibColdAtoms.Correlations.levelFactor T kT z n < 1
```

Hypotheses:

- `hT : 0 < kT`
- `hz : 0 < z`
- `hz1 : z < 1`

### `PhyslibColdAtoms.Correlations.tendsto_g2_released_bose`

**Bunching of a released Bose gas**: in the thermal state of the atoms in the trap, `g⁽²⁾(x, y)` at
time `t` tends to `1 + |g⁽¹⁾|²` as all levels are included in the field.

```lean
theorem PhyslibColdAtoms.Correlations.tendsto_g2_released_bose.{u_1} {d : ℕ}
  {T : PhyslibColdAtoms.HarmonicTrap d} {kT z : ℝ} (t : ℝ) {K : Type u_1} (e : K ≃ (Fin d → ℕ))
  [DecidableEq K] (hT : 0 < kT) (hz : 0 < z) (hz1 : z < 1) (x y : Fin d → ℝ) :
  Filter.Tendsto
    (fun S =>
      PhyslibQuantumMechanics.ManyParticles.Fock.thermalG2
        (fun k => PhyslibColdAtoms.Correlations.levelFactor T kT z (e k)) (fun x => 0)
        (PhyslibQuantumMechanics.ManyParticles.fieldDag S
          (PhyslibColdAtoms.Correlations.flightWave T t e)
          PhyslibQuantumMechanics.ManyParticles.Fock.raise)
        (PhyslibQuantumMechanics.ManyParticles.field S
          (PhyslibColdAtoms.Correlations.flightWave T t e)
          PhyslibQuantumMechanics.ManyParticles.Fock.lower)
        x y)
    Filter.atTop
    (nhds
      ↑(1 +
          PhyslibColdAtoms.Correlations.coherence (PhyslibColdAtoms.Correlations.trapLength T)
            (PhyslibColdAtoms.Correlations.quantumFactor T kT) 1 z
            (PhyslibColdAtoms.Correlations.shrink T t x)
            (PhyslibColdAtoms.Correlations.shrink T t y)))
```

Hypotheses:

- `hT : 0 < kT`
- `hz : 0 < z`
- `hz1 : z < 1`

### `PhyslibColdAtoms.Correlations.tendsto_g2_released_fermi`

**Antibunching of a released Fermi gas**: `g⁽²⁾(x, y)` tends to `1 - |g⁽¹⁾|²`. The levels may be
taken in any order.

```lean
theorem PhyslibColdAtoms.Correlations.tendsto_g2_released_fermi.{u_1} {d : ℕ}
  {T : PhyslibColdAtoms.HarmonicTrap d} {kT z : ℝ} (t : ℝ) {K : Type u_1} (e : K ≃ (Fin d → ℕ))
  [LinearOrder K] (hT : 0 < kT) (hz : 0 < z) (hz1 : z < 1) (x y : Fin d → ℝ) :
  Filter.Tendsto
    (fun S =>
      PhyslibQuantumMechanics.ManyParticles.Fock.thermalG2 (fun x => 0)
        (fun k => PhyslibColdAtoms.Correlations.levelFactor T kT z (e k))
        (PhyslibQuantumMechanics.ManyParticles.fieldDag S
          (PhyslibColdAtoms.Correlations.flightWave T t e)
          PhyslibQuantumMechanics.ManyParticles.Fock.fill)
        (PhyslibQuantumMechanics.ManyParticles.field S
          (PhyslibColdAtoms.Correlations.flightWave T t e)
          PhyslibQuantumMechanics.ManyParticles.Fock.empty)
        x y)
    Filter.atTop
    (nhds
      ↑(1 -
          PhyslibColdAtoms.Correlations.coherence (PhyslibColdAtoms.Correlations.trapLength T)
            (PhyslibColdAtoms.Correlations.quantumFactor T kT) (-1) z
            (PhyslibColdAtoms.Correlations.shrink T t x)
            (PhyslibColdAtoms.Correlations.shrink T t y)))
```

Hypotheses:

- `hT : 0 < kT`
- `hz : 0 < z`
- `hz1 : z < 1`

## D. The length of the correlations

### `PhyslibColdAtoms.Correlations.hbtLength`

The length `Lᵢ = √(1 + ωᵢ²t²) ξᵢ √(sinh(ħωᵢ/k_BT))` over which two atoms are correlated.

```lean
def PhyslibColdAtoms.Correlations.hbtLength {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d) (kT t : ℝ)
  (i : Fin d) : ℝ
```

Definition:

```lean
noncomputable def hbtLength (i : Fin d) : ℝ :=
  growth (T.ω i) t * trapLength T i * √(Real.sinh (T.quantum i / kT))
```

### `PhyslibColdAtoms.Correlations.sourceSize`

The root mean square size `sᵢ = ξᵢ √(coth(ħωᵢ/2k_BT)/2)` of a dilute cloud in the trap.

```lean
def PhyslibColdAtoms.Correlations.sourceSize {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d) (kT : ℝ)
  (i : Fin d) : ℝ
```

Definition:

```lean
noncomputable def sourceSize (i : Fin d) : ℝ :=
  trapLength T i * √(Real.cosh (T.quantum i / kT / 2) / (2 * Real.sinh (T.quantum i / kT / 2)))
```

### `PhyslibColdAtoms.Correlations.hbtLength_pos`

```lean
theorem PhyslibColdAtoms.Correlations.hbtLength_pos {d : ℕ} {T : PhyslibColdAtoms.HarmonicTrap d} {kT : ℝ}
  (t : ℝ) (hT : 0 < kT) (i : Fin d) : 0 < PhyslibColdAtoms.Correlations.hbtLength T kT t i
```

Hypotheses:

- `hT : 0 < kT`

### `PhyslibColdAtoms.Correlations.sourceSize_pos`

```lean
theorem PhyslibColdAtoms.Correlations.sourceSize_pos {d : ℕ} {T : PhyslibColdAtoms.HarmonicTrap d} {kT : ℝ}
  (hT : 0 < kT) (i : Fin d) : 0 < PhyslibColdAtoms.Correlations.sourceSize T kT i
```

Hypotheses:

- `hT : 0 < kT`

### `PhyslibColdAtoms.Correlations.abs_quantumFactor_lt_one`

```lean
theorem PhyslibColdAtoms.Correlations.abs_quantumFactor_lt_one {d : ℕ} {T : PhyslibColdAtoms.HarmonicTrap d}
  {kT : ℝ} (hT : 0 < kT) (i : Fin d) : |PhyslibColdAtoms.Correlations.quantumFactor T kT i| < 1
```

Hypotheses:

- `hT : 0 < kT`

### `PhyslibColdAtoms.Correlations.two_mul_div_eq_sinh`

`2q/(1 - q²) = 1/sinh a` for `q = e^{-a}`.

```lean
theorem PhyslibColdAtoms.Correlations.two_mul_div_eq_sinh (a : ℝ) :
  2 * Real.exp (-a) / (1 - Real.exp (-a) ^ 2) = (Real.sinh a)⁻¹
```

### `PhyslibColdAtoms.Correlations.sum_eq_hbtLength`

The sum over the axes in terms of the correlation lengths.

```lean
theorem PhyslibColdAtoms.Correlations.sum_eq_hbtLength {d : ℕ} {T : PhyslibColdAtoms.HarmonicTrap d}
  {kT : ℝ} (t : ℝ) (hT : 0 < kT) (x y : Fin d → ℝ) :
  ∑ i,
      2 * PhyslibColdAtoms.Correlations.quantumFactor T kT i /
            (1 - PhyslibColdAtoms.Correlations.quantumFactor T kT i ^ 2) *
          (PhyslibColdAtoms.Correlations.shrink T t x i -
              PhyslibColdAtoms.Correlations.shrink T t y i) ^
            2 /
        PhyslibColdAtoms.Correlations.trapLength T i ^ 2 =
    ∑ i, (x i - y i) ^ 2 / PhyslibColdAtoms.Correlations.hbtLength T kT t i ^ 2
```

Hypotheses:

- `hT : 0 < kT`

### `PhyslibColdAtoms.Correlations.tendsto_released_coherence`

**A dilute released gas**: `|g⁽¹⁾|² → exp(-∑ (xᵢ - yᵢ)²/Lᵢ²)` for `z → 0`, for bosons and fermions.

```lean
theorem PhyslibColdAtoms.Correlations.tendsto_released_coherence {d : ℕ}
  {T : PhyslibColdAtoms.HarmonicTrap d} {kT : ℝ} (t : ℝ) (hT : 0 < kT) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
  (x y : Fin d → ℝ) :
  Filter.Tendsto
    (fun z =>
      PhyslibColdAtoms.Correlations.coherence (PhyslibColdAtoms.Correlations.trapLength T)
        (PhyslibColdAtoms.Correlations.quantumFactor T kT) ε z
        (PhyslibColdAtoms.Correlations.shrink T t x) (PhyslibColdAtoms.Correlations.shrink T t y))
    (nhdsWithin 0 (Set.Ioi 0))
    (nhds (Real.exp (-∑ i, (x i - y i) ^ 2 / PhyslibColdAtoms.Correlations.hbtLength T kT t i ^ 2)))
```

Hypotheses:

- `hT : 0 < kT`
- `hε : ε = 1 ∨ ε = -1`

### `PhyslibColdAtoms.Correlations.hasSum_classical`

`G⁽¹⁾` of the released gas with Boltzmann weights is one Gaussian.

```lean
theorem PhyslibColdAtoms.Correlations.hasSum_classical {d : ℕ} {T : PhyslibColdAtoms.HarmonicTrap d}
  {kT : ℝ} (t : ℝ) (hT : 0 < kT) (z : ℝ) (x y : Fin d → ℝ) :
  HasSum
    (fun n =>
      ↑(PhyslibColdAtoms.Correlations.levelFactor T kT z n) *
        ((starRingEnd ℂ) (PhyslibColdAtoms.TimeOfFlight.released T n x t) *
          PhyslibColdAtoms.TimeOfFlight.released T n y t))
    (PhyslibColdAtoms.Correlations.flightPhase T t x y *
      ↑((∏ i, PhyslibColdAtoms.TimeOfFlight.growth (T.ω i) t)⁻¹ *
          (z *
            PhyslibQuantumMechanics.Oscillator.mehlerD (PhyslibColdAtoms.Correlations.trapLength T)
              (PhyslibColdAtoms.Correlations.quantumFactor T kT)
              (PhyslibColdAtoms.Correlations.shrink T t x)
              (PhyslibColdAtoms.Correlations.shrink T t y))))
```

Hypotheses:

- `hT : 0 < kT`

### `PhyslibColdAtoms.Correlations.hasSum_density_classical`

The density with Boltzmann weights is the diagonal of the released kernel.

```lean
theorem PhyslibColdAtoms.Correlations.hasSum_density_classical {d : ℕ} {T : PhyslibColdAtoms.HarmonicTrap d}
  {kT : ℝ} (t : ℝ) (hT : 0 < kT) (z : ℝ) (x : Fin d → ℝ) :
  HasSum
    (fun n =>
      PhyslibColdAtoms.Correlations.levelFactor T kT z n *
        ‖PhyslibColdAtoms.TimeOfFlight.released T n x t‖ ^ 2)
    ((∏ i, PhyslibColdAtoms.TimeOfFlight.growth (T.ω i) t)⁻¹ *
      (z *
        PhyslibQuantumMechanics.Oscillator.mehlerD (PhyslibColdAtoms.Correlations.trapLength T)
          (PhyslibColdAtoms.Correlations.quantumFactor T kT)
          (PhyslibColdAtoms.Correlations.shrink T t x)
          (PhyslibColdAtoms.Correlations.shrink T t x)))
```

Hypotheses:

- `hT : 0 < kT`

### `PhyslibColdAtoms.Correlations.norm_sq_g1_classical`

**Boltzmann weights**: with `z e^{-E/k_BT}` atoms in each level, `|g⁽¹⁾|²` is this Gaussian exactly.

```lean
theorem PhyslibColdAtoms.Correlations.norm_sq_g1_classical {d : ℕ} {T : PhyslibColdAtoms.HarmonicTrap d}
  {kT : ℝ} (t : ℝ) (hT : 0 < kT) {z : ℝ} (hz : 0 < z) (x y : Fin d → ℝ) :
  ‖PhyslibQuantumMechanics.ManyParticles.modeG1Inf
          (PhyslibColdAtoms.Correlations.levelFactor T kT z)
          (fun n x => PhyslibColdAtoms.TimeOfFlight.released T n x t) x y‖ ^
      2 =
    Real.exp (-∑ i, (x i - y i) ^ 2 / PhyslibColdAtoms.Correlations.hbtLength T kT t i ^ 2)
```

Hypotheses:

- `hT : 0 < kT`
- `hz : 0 < z`

### `PhyslibColdAtoms.Correlations.sourceDensity`

**The dilute cloud in the trap** is a Gaussian of the size `sᵢ` along each axis.

```lean
theorem PhyslibColdAtoms.Correlations.sourceDensity {d : ℕ} {T : PhyslibColdAtoms.HarmonicTrap d} {kT : ℝ}
  (hT : 0 < kT) (x : Fin d → ℝ) :
  PhyslibQuantumMechanics.Oscillator.mehlerD (PhyslibColdAtoms.Correlations.trapLength T)
      (PhyslibColdAtoms.Correlations.quantumFactor T kT) x x =
    PhyslibQuantumMechanics.Oscillator.mehlerD (PhyslibColdAtoms.Correlations.trapLength T)
        (PhyslibColdAtoms.Correlations.quantumFactor T kT) 0 0 *
      Real.exp (-∑ i, x i ^ 2 / (2 * PhyslibColdAtoms.Correlations.sourceSize T kT i ^ 2))
```

Hypotheses:

- `hT : 0 < kT`

### `PhyslibColdAtoms.Correlations.hbtLength_sq`

**The correlation length from the size of the source**:
`L² = (ħt/ms)² (1 + 1/ω²t²) cosh²(ħω/2k_BT)`.

```lean
theorem PhyslibColdAtoms.Correlations.hbtLength_sq {d : ℕ} {T : PhyslibColdAtoms.HarmonicTrap d} {kT : ℝ}
  (t : ℝ) (hT : 0 < kT) (ht : t ≠ 0) (i : Fin d) :
  PhyslibColdAtoms.Correlations.hbtLength T kT t i ^ 2 =
    (↑Constants.ℏ * t / (T.m * PhyslibColdAtoms.Correlations.sourceSize T kT i)) ^ 2 *
        (1 + 1 / (T.ω i * t) ^ 2) *
      Real.cosh (T.quantum i / kT / 2) ^ 2
```

Hypotheses:

- `hT : 0 < kT`
- `ht : t ≠ 0`

### `PhyslibColdAtoms.Correlations.le_hbtLength`

**The length is never below `ħt/ms`**, that of a source of size `s` seen from far away.

```lean
theorem PhyslibColdAtoms.Correlations.le_hbtLength {d : ℕ} {T : PhyslibColdAtoms.HarmonicTrap d} {kT : ℝ}
  (t : ℝ) (hT : 0 < kT) (ht : 0 < t) (i : Fin d) :
  ↑Constants.ℏ * t / (T.m * PhyslibColdAtoms.Correlations.sourceSize T kT i) ≤
    PhyslibColdAtoms.Correlations.hbtLength T kT t i
```

Hypotheses:

- `hT : 0 < kT`
- `ht : 0 < t`
