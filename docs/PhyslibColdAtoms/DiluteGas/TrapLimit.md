# The energy of a gas in a trap is the Gross-Pitaevskii energy

Module `PhyslibColdAtoms.DiluteGas.TrapLimit`, source [`PhyslibColdAtoms/DiluteGas/TrapLimit.lean`](../../../PhyslibColdAtoms/DiluteGas/TrapLimit.lean).

## Overview

`N` bosons of mass `m` repel each other with a potential of finite range and scattering length `a`, as strong as
one likes and with or without a hard core. They are in the trap `V`, made larger by the factor `L = λN`:
`V_L(x) = L⁻² V(x/L)`. For a harmonic trap this makes the oscillator length grow in proportion to `N`, so that
`N a/a_ho` stays fixed. Let `E₀(N)` be the lowest energy of the `N` atoms. This file proves

  `L² E₀(N)/N → ∫ ((ħ²/2m)|∇φ|² + Vφ² + ½ (g/λ) φ⁴)`, with `g = 4πħ²a/m`,

which is the Gross-Pitaevskii energy of the state `φ`, with the coupling `g` and `N` atoms: `N g/L = g/λ`.
No assumption is made about the state of the atoms.

## Key results

* `tendsto_trapGround` : **the limit above**, for a positive solution `φ` of the stationary Gross-Pitaevskii
  equation.
* `tendsto_trapGround_of_minimiser` : the same for a state of lowest Gross-Pitaevskii energy.
* `IsCondensate.le_energy` : `φ` has the lowest Gross-Pitaevskii energy among waves of compact support.
* `IsCondensate.energy_eq` : that energy is `ν - c∫φ⁴`.

## What is assumed

The state `φ` is a hypothesis here: positive, twice continuously differentiable, normalised, of finite energy, and
zero at infinity. `GroundLimit` proves that it exists in every continuously differentiable trap that grows at
infinity, and `TrapExample` has a trap where it can be written down. The interaction is repulsive. The
waves of the gas have compact support, as large as one likes. No rate is given. That
the atoms condense is proved in `Condensation`.

## References

* E. H. Lieb, R. Seiringer, J. Yngvason, Phys. Rev. A 61, 043602 (2000).
* E. H. Lieb, R. Seiringer, J. P. Solovej, J. Yngvason, *The Mathematics of the Bose Gas and its
  Condensation* (2005).

## A. The condensate

### `PhyslibColdAtoms.DiluteGas.lap_ofReal`

```lean
theorem PhyslibColdAtoms.DiluteGas.lap_ofReal {φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hφ : ContDiff ℝ 2 φ) (x : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.GrossPitaevskii.lap (fun y => ↑(φ y)) x = ↑(PhyslibColdAtoms.DiluteGas.lapR φ x)
```

Hypotheses:

- `hφ : ContDiff ℝ 2 φ`

### `PhyslibColdAtoms.DiluteGas.gradSq_cutoff_mul_le`

The gradient of a wave with a cut-off.

```lean
theorem PhyslibColdAtoms.DiluteGas.gradSq_cutoff_mul_le {φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hφ : ContDiff ℝ 1 φ) (R : ℝ) (x : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.ManyAtoms.gradSq (fun x => ↑(PhyslibColdAtoms.DiluteGas.cutoff R x * φ x)) x ≤
    2 * PhyslibColdAtoms.ManyAtoms.gradSq (fun x => ↑(φ x)) x +
      2 * φ x ^ 2 *
        PhyslibColdAtoms.ManyAtoms.gradSq (fun y => ↑(PhyslibColdAtoms.DiluteGas.cutoff R y)) x
```

Hypotheses:

- `hφ : ContDiff ℝ 1 φ`

### `PhyslibColdAtoms.DiluteGas.tendsto_cutoff_kinetic`

The kinetic energy of a wave with a cut-off far out.

```lean
theorem PhyslibColdAtoms.DiluteGas.tendsto_cutoff_kinetic {φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hφ : ContDiff ℝ 1 φ) (hn : MeasureTheory.Integrable (fun x => φ x ^ 2) MeasureTheory.volume)
  (hk :
    MeasureTheory.Integrable (PhyslibColdAtoms.ManyAtoms.gradSq fun x => ↑(φ x))
      MeasureTheory.volume) :
  Filter.Tendsto
    (fun R =>
      ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3),
        PhyslibColdAtoms.ManyAtoms.gradSq (fun x => ↑(PhyslibColdAtoms.DiluteGas.cutoff R x * φ x))
          x)
    Filter.atTop
    (nhds
      (∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3),
        PhyslibColdAtoms.ManyAtoms.gradSq (fun x => ↑(φ x)) x))
```

Hypotheses:

- `hφ : ContDiff ℝ 1 φ`
- `hn : MeasureTheory.Integrable (fun x => φ x ^ 2) MeasureTheory.volume`
- `hk : MeasureTheory.Integrable (PhyslibColdAtoms.ManyAtoms.gradSq fun x => ↑(φ x)) MeasureTheory.volume`

### `PhyslibColdAtoms.DiluteGas.IsCondensate.oneBody_eq`

`∫|∇ψ|² + ∫w|ψ|²` for a wave of compact support, with the condensate taken out.

```lean
theorem PhyslibColdAtoms.DiluteGas.IsCondensate.oneBody_eq {w : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  {c ν : ℝ} {φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (h : PhyslibColdAtoms.DiluteGas.IsCondensate w c ν φ) {ψ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℂ}
  (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) :
  (∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), PhyslibColdAtoms.ManyAtoms.gradSq ψ x) +
      ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), w x * ‖ψ x‖ ^ 2 =
    (∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3),
        φ x ^ 2 * PhyslibColdAtoms.ManyAtoms.gradSq (fun y => (φ y)⁻¹ • ψ y) x) +
      ((ν * ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), ‖ψ x‖ ^ 2) -
        2 * c * ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x ^ 2 * ‖ψ x‖ ^ 2)
```

Hypotheses:

- `h : PhyslibColdAtoms.DiluteGas.IsCondensate w c ν φ`
- `hψ : ContDiff ℝ 1 ψ`
- `hc : HasCompactSupport ψ`

### `PhyslibColdAtoms.DiluteGas.IsCondensate.le_energy`

**The condensate has the lowest Gross-Pitaevskii energy**: every other wave of one atom, here of compact
support, has at least the energy `ν - c∫φ⁴`.

```lean
theorem PhyslibColdAtoms.DiluteGas.IsCondensate.le_energy {w : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  {c ν : ℝ} {φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (h : PhyslibColdAtoms.DiluteGas.IsCondensate w c ν φ) (hc0 : 0 ≤ c)
  {ψ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℂ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ)
  (hn : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), ‖ψ x‖ ^ 2 = 1) :
  ν - c * ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x ^ 4 ≤
    ((∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), PhyslibColdAtoms.ManyAtoms.gradSq ψ x) +
        ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), w x * ‖ψ x‖ ^ 2) +
      c * ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), ‖ψ x‖ ^ 4
```

Hypotheses:

- `h : PhyslibColdAtoms.DiluteGas.IsCondensate w c ν φ`
- `hc0 : 0 ≤ c`
- `hψ : ContDiff ℝ 1 ψ`
- `hc : HasCompactSupport ψ`
- `hn : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), ‖ψ x‖ ^ 2 = 1`

### `PhyslibColdAtoms.DiluteGas.IsCondensate.energy_eq`

**The energy of the condensate** is `ν - c∫φ⁴`.

```lean
theorem PhyslibColdAtoms.DiluteGas.IsCondensate.energy_eq {w : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  {c ν : ℝ} {φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (h : PhyslibColdAtoms.DiluteGas.IsCondensate w c ν φ)
  (hk :
    MeasureTheory.Integrable (PhyslibColdAtoms.ManyAtoms.gradSq fun x => ↑(φ x))
      MeasureTheory.volume)
  (hw : MeasureTheory.Integrable (fun x => w x * φ x ^ 2) MeasureTheory.volume) :
  ((∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3),
          PhyslibColdAtoms.ManyAtoms.gradSq (fun x => ↑(φ x)) x) +
        ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), w x * φ x ^ 2) +
      c * ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x ^ 4 =
    ν - c * ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x ^ 4
```

Hypotheses:

- `h : PhyslibColdAtoms.DiluteGas.IsCondensate w c ν φ`
- `hk : MeasureTheory.Integrable (PhyslibColdAtoms.ManyAtoms.gradSq fun x => ↑(φ x)) MeasureTheory.volume`
- `hw : MeasureTheory.Integrable (fun x => w x * φ x ^ 2) MeasureTheory.volume`

## B. Atoms in a trap

### `PhyslibColdAtoms.DiluteGas.trapEnergy`

The energy of atoms of mass `m` in the trap `V`:
`∑ᵢ ((ħ²/2m) ∫|∇ᵢΨ|² + ∫V(xᵢ)|Ψ|²) + ½ ∑_{i≠j} ∫ V₂(xᵢ - xⱼ)|Ψ|²`, integrated over all space.

```lean
def PhyslibColdAtoms.DiluteGas.trapEnergy.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] (m : ℝ)
  (S : PhyslibColdAtoms.Scattering.ShortRange) (V : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ)
  (Ψ : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ) : ℝ
```

Definition:

```lean
noncomputable def trapEnergy (m : ℝ) (S : ShortRange) (V : Pos 3 → ℝ) (Ψ : (ι → Pos 3) → ℂ) : ℝ :=
  ∑ i, (ℏ ^ 2 / (2 * m) * (∫ X, gradAt i Ψ X) + ∫ X, V (X i) * ‖Ψ X‖ ^ 2) +
    1 / 2 * ∑ i, ∑ j ∈ univ.erase i, ∫ X, S.potential m (eucl (X i - X j)) * ‖Ψ X‖ ^ 2
```

### `PhyslibColdAtoms.DiluteGas.trapEnergy_eq`

```lean
theorem PhyslibColdAtoms.DiluteGas.trapEnergy_eq.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  {S : PhyslibColdAtoms.Scattering.ShortRange} {m : ℝ} (hm : 0 < m)
  {V : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} (hV : Continuous V)
  {Ψ : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ} (h : PhyslibColdAtoms.DiluteGas.IsWave S Ψ)
  (hc : HasCompactSupport Ψ) :
  PhyslibColdAtoms.DiluteGas.trapEnergy m S V Ψ =
    ↑Constants.ℏ ^ 2 / (2 * m) *
      ∫ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3),
        ∑ i,
          (PhyslibColdAtoms.DiluteGas.atomDensity S Ψ i X +
            V (X i) / (↑Constants.ℏ ^ 2 / (2 * m)) * ‖Ψ X‖ ^ 2)
```

Hypotheses:

- `hm : 0 < m`
- `hV : Continuous V`
- `h : PhyslibColdAtoms.DiluteGas.IsWave S Ψ`
- `hc : HasCompactSupport Ψ`

### `PhyslibColdAtoms.DiluteGas.trapEnergy_const_mul`

The energy of a wave of any norm.

```lean
theorem PhyslibColdAtoms.DiluteGas.trapEnergy_const_mul.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  {S : PhyslibColdAtoms.Scattering.ShortRange} {m : ℝ} (hm : 0 < m)
  {V : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} (hV : Continuous V)
  {Ψ : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ} (h : PhyslibColdAtoms.DiluteGas.IsWave S Ψ)
  (hc : HasCompactSupport Ψ) (z : ℂ) :
  (PhyslibColdAtoms.DiluteGas.trapEnergy m S V fun X => z * Ψ X) =
    ‖z‖ ^ 2 * PhyslibColdAtoms.DiluteGas.trapEnergy m S V Ψ
```

Hypotheses:

- `hm : 0 < m`
- `hV : Continuous V`
- `h : PhyslibColdAtoms.DiluteGas.IsWave S Ψ`
- `hc : HasCompactSupport Ψ`

### `PhyslibColdAtoms.DiluteGas.trapEnergies`

The energies of `N` bosons of mass `m` in the trap `V`, in all waves of compact support that are symmetric
under exchange and have the norm one.

```lean
def PhyslibColdAtoms.DiluteGas.trapEnergies (m : ℝ) (S : PhyslibColdAtoms.Scattering.ShortRange)
  (V : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ) (N : ℕ) : Set ℝ
```

Definition:

```lean
def trapEnergies (m : ℝ) (S : ShortRange) (V : Pos 3 → ℝ) (N : ℕ) : Set ℝ :=
  {E | ∃ Ψ : (Fin N → Pos 3) → ℂ, IsWave S Ψ ∧ HasCompactSupport Ψ ∧
    (∀ (σ : Equiv.Perm (Fin N)) X, Ψ (X ∘ σ) = Ψ X) ∧ ∫ X, ‖Ψ X‖ ^ 2 = 1 ∧ trapEnergy m S V Ψ = E}
```

### `PhyslibColdAtoms.DiluteGas.trapGround`

**The lowest energy of `N` bosons in the trap `V`**, as an infimum.

```lean
def PhyslibColdAtoms.DiluteGas.trapGround (m : ℝ) (S : PhyslibColdAtoms.Scattering.ShortRange)
  (V : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ) (N : ℕ) : ℝ
```

Definition:

```lean
noncomputable def trapGround (m : ℝ) (S : ShortRange) (V : Pos 3 → ℝ) (N : ℕ) : ℝ := sInf (trapEnergies m S V N)
```

### `PhyslibColdAtoms.DiluteGas.stretch`

The trap `V`, made larger by the factor `L`: `L⁻² V(x/L)`. All energies of one atom in it are smaller by
the factor `L²`. A harmonic trap of frequency `ω` becomes one of frequency `ω/L²`.

```lean
def PhyslibColdAtoms.DiluteGas.stretch (V : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ) (L : ℝ)
  (x : PhyslibColdAtoms.ManyAtoms.Pos 3) : ℝ
```

Definition:

```lean
noncomputable def stretch (V : Pos 3 → ℝ) (L : ℝ) (x : Pos 3) : ℝ := L⁻¹ ^ 2 * V (L⁻¹ • x)
```

## C. The limit

### `PhyslibColdAtoms.DiluteGas.isCondensate_of_gp`

A positive solution of the stationary Gross-Pitaevskii equation is a condensate, in units of `ħ²/2m`.

```lean
theorem PhyslibColdAtoms.DiluteGas.isCondensate_of_gp {m : ℝ} (hm : 0 < m) {g μ : ℝ}
  {V φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} (hV : Continuous V) (hφ : ContDiff ℝ 2 φ)
  (hpos : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 < φ x)
  (heq :
    ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3),
      PhyslibColdAtoms.GrossPitaevskii.gpOperator m g V (fun x => ↑(φ x)) x = μ • ↑(φ x))
  (hn : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x ^ 2 = 1)
  (hdecay : Filter.Tendsto φ (Filter.cocompact (PhyslibColdAtoms.ManyAtoms.Pos 3)) (nhds 0)) :
  PhyslibColdAtoms.DiluteGas.IsCondensate (fun x => V x / (↑Constants.ℏ ^ 2 / (2 * m)))
    (g / (2 * (↑Constants.ℏ ^ 2 / (2 * m)))) (μ / (↑Constants.ℏ ^ 2 / (2 * m))) φ
```

Hypotheses:

- `hm : 0 < m`
- `hV : Continuous V`
- `hφ : ContDiff ℝ 2 φ`
- `hpos : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 < φ x`
- `heq : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), PhyslibColdAtoms.GrossPitaevskii.gpOperator m g V (fun x => ↑(φ x)) x = μ • ↑(φ x)`
- `hn : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x ^ 2 = 1`
- `hdecay : Filter.Tendsto φ (Filter.cocompact (PhyslibColdAtoms.ManyAtoms.Pos 3)) (nhds 0)`

### `PhyslibColdAtoms.DiluteGas.gpEnergy_eq`

The Gross-Pitaevskii energy of a condensate.

```lean
theorem PhyslibColdAtoms.DiluteGas.gpEnergy_eq {m : ℝ} (hm : 0 < m) {g ν : ℝ}
  {V φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (h :
    PhyslibColdAtoms.DiluteGas.IsCondensate (fun x => V x / (↑Constants.ℏ ^ 2 / (2 * m)))
      (g / (2 * (↑Constants.ℏ ^ 2 / (2 * m)))) ν φ)
  (hf : PhyslibColdAtoms.GrossPitaevskii.FiniteEnergy V fun x => ↑(φ x)) :
  (PhyslibColdAtoms.ManyAtoms.gpEnergy m g V fun x => ↑(φ x)) =
    ↑Constants.ℏ ^ 2 / (2 * m) *
      (ν -
        g / (2 * (↑Constants.ℏ ^ 2 / (2 * m))) * ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x ^ 4)
```

Hypotheses:

- `hm : 0 < m`
- `h : PhyslibColdAtoms.DiluteGas.IsCondensate (fun x => V x / (↑Constants.ℏ ^ 2 / (2 * m))) (g / (2 * (↑Constants.ℏ ^ 2 / (2 * m)))) ν φ`
- `hf : PhyslibColdAtoms.GrossPitaevskii.FiniteEnergy V fun x => ↑(φ x)`

### `PhyslibColdAtoms.DiluteGas.tendsto_trapGround`

**The energy of a dilute gas in a trap is the Gross-Pitaevskii energy with `g = 4πħ²a/m`.**

`N` bosons with a repulsive interaction of finite range, of any strength, are in the trap `V` made larger by the
factor `L = λN`. So `Na/L` stays fixed while `N` grows, and the gas gets dilute. Then the lowest energy per atom,
times `L²`, tends to the Gross-Pitaevskii energy `∫((ħ²/2m)|∇φ|² + Vφ² + ½(Ng/L)φ⁴)`, with `Ng/L = g/λ`.

The state `φ` is given here: a positive solution of the stationary Gross-Pitaevskii equation for one atom, twice
continuously differentiable, normalised, of finite energy, and zero at infinity. `tendsto_trapGround_lowestGP` in
`GroundLimit` needs no such state.

```lean
theorem PhyslibColdAtoms.DiluteGas.tendsto_trapGround {S : PhyslibColdAtoms.Scattering.ShortRange} {m : ℝ}
  (hm : 0 < m) (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) {lam : ℝ} (hlam : 0 < lam) {μ : ℝ}
  {V φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} (hV : Continuous V) (hφ : ContDiff ℝ 2 φ)
  (hpos : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 < φ x)
  (heq :
    ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3),
      PhyslibColdAtoms.GrossPitaevskii.gpOperator m
          (PhyslibColdAtoms.DiluteGas.pairCoupling m S / lam) V (fun x => ↑(φ x)) x =
        μ • ↑(φ x))
  (hn : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x ^ 2 = 1)
  (hdecay : Filter.Tendsto φ (Filter.cocompact (PhyslibColdAtoms.ManyAtoms.Pos 3)) (nhds 0))
  (hf : PhyslibColdAtoms.GrossPitaevskii.FiniteEnergy V fun x => ↑(φ x)) :
  Filter.Tendsto
    (fun N =>
      (lam * ↑N) ^ 2 *
          PhyslibColdAtoms.DiluteGas.trapGround m S
            (PhyslibColdAtoms.DiluteGas.stretch V (lam * ↑N)) N /
        ↑N)
    Filter.atTop
    (nhds
      (PhyslibColdAtoms.ManyAtoms.gpEnergy m (PhyslibColdAtoms.DiluteGas.pairCoupling m S / lam) V
        fun x => ↑(φ x)))
```

Hypotheses:

- `hm : 0 < m`
- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hlam : 0 < lam`
- `hV : Continuous V`
- `hφ : ContDiff ℝ 2 φ`
- `hpos : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 < φ x`
- `heq : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), PhyslibColdAtoms.GrossPitaevskii.gpOperator m (PhyslibColdAtoms.DiluteGas.pairCoupling m S / lam) V (fun x => ↑(φ x)) x = μ • ↑(φ x)`
- `hn : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x ^ 2 = 1`
- `hdecay : Filter.Tendsto φ (Filter.cocompact (PhyslibColdAtoms.ManyAtoms.Pos 3)) (nhds 0)`
- `hf : PhyslibColdAtoms.GrossPitaevskii.FiniteEnergy V fun x => ↑(φ x)`

### `PhyslibColdAtoms.DiluteGas.tendsto_trapGround_of_minimiser`

The same for a state of lowest Gross-Pitaevskii energy, which solves the equation.

```lean
theorem PhyslibColdAtoms.DiluteGas.tendsto_trapGround_of_minimiser
  {S : PhyslibColdAtoms.Scattering.ShortRange} {m : ℝ} (hm : 0 < m)
  (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) {lam : ℝ} (hlam : 0 < lam)
  {V φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} (hV : Continuous V) (hφ : ContDiff ℝ 2 φ)
  (hpos : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 < φ x)
  (hmin :
    PhyslibColdAtoms.GrossPitaevskii.IsMinimiser m
      (PhyslibColdAtoms.DiluteGas.pairCoupling m S / lam) V fun x => ↑(φ x))
  (hn : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x ^ 2 = 1)
  (hdecay : Filter.Tendsto φ (Filter.cocompact (PhyslibColdAtoms.ManyAtoms.Pos 3)) (nhds 0))
  (hf : PhyslibColdAtoms.GrossPitaevskii.FiniteEnergy V fun x => ↑(φ x)) :
  Filter.Tendsto
    (fun N =>
      (lam * ↑N) ^ 2 *
          PhyslibColdAtoms.DiluteGas.trapGround m S
            (PhyslibColdAtoms.DiluteGas.stretch V (lam * ↑N)) N /
        ↑N)
    Filter.atTop
    (nhds
      (PhyslibColdAtoms.ManyAtoms.gpEnergy m (PhyslibColdAtoms.DiluteGas.pairCoupling m S / lam) V
        fun x => ↑(φ x)))
```

Hypotheses:

- `hm : 0 < m`
- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hlam : 0 < lam`
- `hV : Continuous V`
- `hφ : ContDiff ℝ 2 φ`
- `hpos : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 < φ x`
- `hmin : PhyslibColdAtoms.GrossPitaevskii.IsMinimiser m (PhyslibColdAtoms.DiluteGas.pairCoupling m S / lam) V fun x => ↑(φ x)`
- `hn : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x ^ 2 = 1`
- `hdecay : Filter.Tendsto φ (Filter.cocompact (PhyslibColdAtoms.ManyAtoms.Pos 3)) (nhds 0)`
- `hf : PhyslibColdAtoms.GrossPitaevskii.FiniteEnergy V fun x => ↑(φ x)`
