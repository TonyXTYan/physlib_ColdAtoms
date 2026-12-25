# The energy of a gas in any trap that grows at infinity

Module `PhyslibColdAtoms.DiluteGas.GroundLimit`, source [`PhyslibColdAtoms/DiluteGas/GroundLimit.lean`](../../../PhyslibColdAtoms/DiluteGas/GroundLimit.lean).

## Overview

`TrapLimit` proves that the energy of a dilute gas in a trap is the Gross-Pitaevskii energy, once the state `φ` of
that energy exists. `GroundState` proves that it exists. Here both are joined. For every trap `V` that is
continuously differentiable and grows at infinity, and for every repulsive interaction of finite range,

  `L² E₀(N)/N → min_φ ∫ ((ħ²/2m)|∇φ|² + Vφ² + ½ (g/λ) φ⁴)`, with `g = 4πħ²a/m` and `L = λN`.

Nothing is assumed about the state of the atoms or about `φ`.

## Key results

* `exists_gp_state` : **the Gross-Pitaevskii equation has a positive ground state** in such a trap, and it has the
  lowest energy among all states of finite energy.
* `tendsto_trapGround_lowestGP` : **the energy of the gas**, with no assumption about `φ`.
* `tendsto_trapGround_harmonic` : the same for a harmonic trap with three frequencies.

## What is assumed

The interaction is repulsive and of finite range. The trap is continuously differentiable and grows at infinity.
No rate is given. That the atoms condense is proved in `Condensation`.

## References

* E. H. Lieb, R. Seiringer, J. Yngvason, *Phys. Rev. A* **61**, 043602 (2000).

## A. The condensate has the lowest energy of all states

### `PhyslibColdAtoms.DiluteGas.partialD_cutoff_mul`

```lean
theorem PhyslibColdAtoms.DiluteGas.partialD_cutoff_mul {χ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℂ}
  (hχ : ContDiff ℝ 1 χ) (R : ℝ) (x : PhyslibColdAtoms.ManyAtoms.Pos 3) (a : Fin 3) :
  PhyslibColdAtoms.ManyAtoms.partialD a (fun x => ↑(PhyslibColdAtoms.DiluteGas.cutoff R x) * χ x)
      x =
    ↑(PhyslibColdAtoms.DiluteGas.cutoff R x) * PhyslibColdAtoms.ManyAtoms.partialD a χ x +
      χ x *
        PhyslibColdAtoms.ManyAtoms.partialD a (fun y => ↑(PhyslibColdAtoms.DiluteGas.cutoff R y)) x
```

Hypotheses:

- `hχ : ContDiff ℝ 1 χ`

### `PhyslibColdAtoms.DiluteGas.gradSq_cutoff_le`

The gradient of a wave with a cut-off.

```lean
theorem PhyslibColdAtoms.DiluteGas.gradSq_cutoff_le {χ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℂ}
  (hχ : ContDiff ℝ 1 χ) (R : ℝ) (x : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.ManyAtoms.gradSq (fun x => ↑(PhyslibColdAtoms.DiluteGas.cutoff R x) * χ x) x ≤
    2 * PhyslibColdAtoms.ManyAtoms.gradSq χ x +
      2 * ‖χ x‖ ^ 2 *
        PhyslibColdAtoms.ManyAtoms.gradSq (fun y => ↑(PhyslibColdAtoms.DiluteGas.cutoff R y)) x
```

Hypotheses:

- `hχ : ContDiff ℝ 1 χ`

### `PhyslibColdAtoms.DiluteGas.continuous_gradSq_wave`

```lean
theorem PhyslibColdAtoms.DiluteGas.continuous_gradSq_wave {χ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℂ}
  (hχ : ContDiff ℝ 1 χ) : Continuous (PhyslibColdAtoms.ManyAtoms.gradSq χ)
```

Hypotheses:

- `hχ : ContDiff ℝ 1 χ`

### `PhyslibColdAtoms.DiluteGas.tendsto_cutoff_kinetic'`

The kinetic energy of a wave with a cut-off far out.

```lean
theorem PhyslibColdAtoms.DiluteGas.tendsto_cutoff_kinetic' {χ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℂ}
  (hχ : ContDiff ℝ 1 χ) (hn : MeasureTheory.Integrable (fun x => ‖χ x‖ ^ 2) MeasureTheory.volume)
  (hk : MeasureTheory.Integrable (PhyslibColdAtoms.ManyAtoms.gradSq χ) MeasureTheory.volume) :
  Filter.Tendsto
    (fun R =>
      ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3),
        PhyslibColdAtoms.ManyAtoms.gradSq (fun x => ↑(PhyslibColdAtoms.DiluteGas.cutoff R x) * χ x)
          x)
    Filter.atTop
    (nhds (∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), PhyslibColdAtoms.ManyAtoms.gradSq χ x))
```

Hypotheses:

- `hχ : ContDiff ℝ 1 χ`
- `hn : MeasureTheory.Integrable (fun x => ‖χ x‖ ^ 2) MeasureTheory.volume`
- `hk : MeasureTheory.Integrable (PhyslibColdAtoms.ManyAtoms.gradSq χ) MeasureTheory.volume`

### `PhyslibColdAtoms.DiluteGas.IsCondensate.le_energy_of_finite`

**The condensate has the lowest energy among all states of finite energy.**

```lean
theorem PhyslibColdAtoms.DiluteGas.IsCondensate.le_energy_of_finite
  {w : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} {c ν : ℝ} {φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (h : PhyslibColdAtoms.DiluteGas.IsCondensate w c ν φ) (hc0 : 0 ≤ c)
  {χ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℂ} (hχ : ContDiff ℝ 1 χ)
  (hf : PhyslibColdAtoms.GrossPitaevskii.FiniteEnergy w χ)
  (hn : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), ‖χ x‖ ^ 2 = 1) :
  ν - c * ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x ^ 4 ≤
    ((∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), PhyslibColdAtoms.ManyAtoms.gradSq χ x) +
        ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), w x * ‖χ x‖ ^ 2) +
      c * ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), ‖χ x‖ ^ 4
```

Hypotheses:

- `h : PhyslibColdAtoms.DiluteGas.IsCondensate w c ν φ`
- `hc0 : 0 ≤ c`
- `hχ : ContDiff ℝ 1 χ`
- `hf : PhyslibColdAtoms.GrossPitaevskii.FiniteEnergy w χ`
- `hn : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), ‖χ x‖ ^ 2 = 1`

## B. The ground state of the Gross-Pitaevskii equation

### `PhyslibColdAtoms.DiluteGas.gpEnergy_eq_scaled`

The Gross-Pitaevskii energy in units of `ħ²/2m`, with the trap counted from `V₀`.

```lean
theorem PhyslibColdAtoms.DiluteGas.gpEnergy_eq_scaled {m : ℝ} (hm : 0 < m) (g V₀ : ℝ)
  {V : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} {χ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℂ}
  (hf : PhyslibColdAtoms.GrossPitaevskii.FiniteEnergy V χ) :
  PhyslibColdAtoms.GrossPitaevskii.FiniteEnergy (fun x => (V x - V₀) / (↑Constants.ℏ ^ 2 / (2 * m)))
      χ ∧
    PhyslibColdAtoms.ManyAtoms.gpEnergy m g V χ =
      ↑Constants.ℏ ^ 2 / (2 * m) *
          (((∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), PhyslibColdAtoms.ManyAtoms.gradSq χ x) +
              ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3),
                (V x - V₀) / (↑Constants.ℏ ^ 2 / (2 * m)) * ‖χ x‖ ^ 2) +
            g / (2 * (↑Constants.ℏ ^ 2 / (2 * m))) *
              ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), ‖χ x‖ ^ 4) +
        V₀ * ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), ‖χ x‖ ^ 2
```

Hypotheses:

- `hm : 0 < m`
- `hf : PhyslibColdAtoms.GrossPitaevskii.FiniteEnergy V χ`

### `PhyslibColdAtoms.DiluteGas.exists_gp_state`

**The Gross-Pitaevskii equation has a positive ground state**: for `g ≥ 0`, in a trap `V` that is continuously
differentiable and grows at infinity. It has two continuous derivatives, goes to zero far away, and has the lowest
energy among all states of finite energy.

```lean
theorem PhyslibColdAtoms.DiluteGas.exists_gp_state {m : ℝ} (hm : 0 < m) {g : ℝ} (hg : 0 ≤ g)
  {V : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} (hV : ContDiff ℝ 1 V)
  (hinf : Filter.Tendsto V (Filter.cocompact (PhyslibColdAtoms.ManyAtoms.Pos 3)) Filter.atTop) :
  ∃ φ μ,
    ContDiff ℝ 2 φ ∧
      (∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 < φ x) ∧
        (∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3),
            PhyslibColdAtoms.GrossPitaevskii.gpOperator m g V (fun x => ↑(φ x)) x = μ • ↑(φ x)) ∧
          ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x ^ 2 = 1 ∧
            Filter.Tendsto φ (Filter.cocompact (PhyslibColdAtoms.ManyAtoms.Pos 3)) (nhds 0) ∧
              (PhyslibColdAtoms.GrossPitaevskii.FiniteEnergy V fun x => ↑(φ x)) ∧
                PhyslibColdAtoms.GrossPitaevskii.IsMinimiser m g V fun x => ↑(φ x)
```

Hypotheses:

- `hm : 0 < m`
- `hg : 0 ≤ g`
- `hV : ContDiff ℝ 1 V`
- `hinf : Filter.Tendsto V (Filter.cocompact (PhyslibColdAtoms.ManyAtoms.Pos 3)) Filter.atTop`

### `PhyslibColdAtoms.DiluteGas.gpEnergies`

The Gross-Pitaevskii energies of one atom in the trap `V`.

```lean
def PhyslibColdAtoms.DiluteGas.gpEnergies (m g : ℝ) (V : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ) : Set ℝ
```

Definition:

```lean
def gpEnergies (m g : ℝ) (V : Pos 3 → ℝ) : Set ℝ :=
  {E | ∃ χ : Pos 3 → ℂ, ContDiff ℝ 1 χ ∧ FiniteEnergy V χ ∧ ∫ x, ‖χ x‖ ^ 2 = 1 ∧ gpEnergy m g V χ = E}
```

### `PhyslibColdAtoms.DiluteGas.lowestGP`

**The lowest Gross-Pitaevskii energy** of one atom in the trap `V`, as an infimum.

```lean
def PhyslibColdAtoms.DiluteGas.lowestGP (m g : ℝ) (V : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ) : ℝ
```

Definition:

```lean
noncomputable def lowestGP (m g : ℝ) (V : Pos 3 → ℝ) : ℝ := sInf (gpEnergies m g V)
```

### `PhyslibColdAtoms.DiluteGas.lowestGP_eq`

The ground state has the lowest Gross-Pitaevskii energy.

```lean
theorem PhyslibColdAtoms.DiluteGas.lowestGP_eq {m g : ℝ} {V : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  {φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℂ} (hφ : ContDiff ℝ 1 φ)
  (hf : PhyslibColdAtoms.GrossPitaevskii.FiniteEnergy V φ)
  (hn : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), ‖φ x‖ ^ 2 = 1)
  (h : PhyslibColdAtoms.GrossPitaevskii.IsMinimiser m g V φ) :
  PhyslibColdAtoms.DiluteGas.lowestGP m g V = PhyslibColdAtoms.ManyAtoms.gpEnergy m g V φ
```

Hypotheses:

- `hφ : ContDiff ℝ 1 φ`
- `hf : PhyslibColdAtoms.GrossPitaevskii.FiniteEnergy V φ`
- `hn : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), ‖φ x‖ ^ 2 = 1`
- `h : PhyslibColdAtoms.GrossPitaevskii.IsMinimiser m g V φ`

## C. The gas

### `PhyslibColdAtoms.DiluteGas.tendsto_trapGround_lowestGP`

**The energy of a dilute gas in a trap is the lowest Gross-Pitaevskii energy, with `g = 4πħ²a/m`.**

`N` bosons with a repulsive interaction of finite range, of any strength, are in the trap `V` made larger by the
factor `L = λN`. The trap is continuously differentiable and grows at infinity. Then the lowest energy per atom,
times `L²`, tends to the lowest Gross-Pitaevskii energy with the coupling `Ng/L = g/λ`. Nothing is assumed about
the state of the atoms.

```lean
theorem PhyslibColdAtoms.DiluteGas.tendsto_trapGround_lowestGP {m : ℝ}
  {S : PhyslibColdAtoms.Scattering.ShortRange} (hm : 0 < m) (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r)
  {lam : ℝ} (hlam : 0 < lam) {V : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} (hV : ContDiff ℝ 1 V)
  (hinf : Filter.Tendsto V (Filter.cocompact (PhyslibColdAtoms.ManyAtoms.Pos 3)) Filter.atTop) :
  Filter.Tendsto
    (fun N =>
      (lam * ↑N) ^ 2 *
          PhyslibColdAtoms.DiluteGas.trapGround m S
            (PhyslibColdAtoms.DiluteGas.stretch V (lam * ↑N)) N /
        ↑N)
    Filter.atTop
    (nhds
      (PhyslibColdAtoms.DiluteGas.lowestGP m (PhyslibColdAtoms.DiluteGas.pairCoupling m S / lam) V))
```

Hypotheses:

- `hm : 0 < m`
- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hlam : 0 < lam`
- `hV : ContDiff ℝ 1 V`
- `hinf : Filter.Tendsto V (Filter.cocompact (PhyslibColdAtoms.ManyAtoms.Pos 3)) Filter.atTop`

## D. A harmonic trap

### `PhyslibColdAtoms.DiluteGas.harmonicTrap`

A harmonic trap with the frequencies `ω a` along the three axes.

```lean
def PhyslibColdAtoms.DiluteGas.harmonicTrap (m : ℝ) (ω : Fin 3 → ℝ)
  (x : PhyslibColdAtoms.ManyAtoms.Pos 3) : ℝ
```

Definition:

```lean
noncomputable def harmonicTrap (m : ℝ) (ω : Fin 3 → ℝ) (x : Pos 3) : ℝ := ∑ a, m / 2 * ω a ^ 2 * x a ^ 2
```

### `PhyslibColdAtoms.DiluteGas.contDiff_harmonicTrap`

```lean
theorem PhyslibColdAtoms.DiluteGas.contDiff_harmonicTrap (m : ℝ) (ω : Fin 3 → ℝ) :
  ContDiff ℝ 1 (PhyslibColdAtoms.DiluteGas.harmonicTrap m ω)
```

### `PhyslibColdAtoms.DiluteGas.tendsto_harmonicTrap`

```lean
theorem PhyslibColdAtoms.DiluteGas.tendsto_harmonicTrap {m : ℝ} (hm : 0 < m) {ω : Fin 3 → ℝ}
  (hω : ∀ (a : Fin 3), 0 < ω a) :
  Filter.Tendsto (PhyslibColdAtoms.DiluteGas.harmonicTrap m ω)
    (Filter.cocompact (PhyslibColdAtoms.ManyAtoms.Pos 3)) Filter.atTop
```

Hypotheses:

- `hm : 0 < m`
- `hω : ∀ (a : Fin 3), 0 < ω a`

### `PhyslibColdAtoms.DiluteGas.tendsto_trapGround_harmonic`

**The energy of a dilute gas in a harmonic trap** of any three frequencies.

```lean
theorem PhyslibColdAtoms.DiluteGas.tendsto_trapGround_harmonic {m : ℝ}
  {S : PhyslibColdAtoms.Scattering.ShortRange} (hm : 0 < m) (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r)
  {lam : ℝ} (hlam : 0 < lam) {ω : Fin 3 → ℝ} (hω : ∀ (a : Fin 3), 0 < ω a) :
  Filter.Tendsto
    (fun N =>
      (lam * ↑N) ^ 2 *
          PhyslibColdAtoms.DiluteGas.trapGround m S
            (PhyslibColdAtoms.DiluteGas.stretch (PhyslibColdAtoms.DiluteGas.harmonicTrap m ω)
              (lam * ↑N))
            N /
        ↑N)
    Filter.atTop
    (nhds
      (PhyslibColdAtoms.DiluteGas.lowestGP m (PhyslibColdAtoms.DiluteGas.pairCoupling m S / lam)
        (PhyslibColdAtoms.DiluteGas.harmonicTrap m ω)))
```

Hypotheses:

- `hm : 0 < m`
- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hlam : 0 < lam`
- `hω : ∀ (a : Fin 3), 0 < ω a`
