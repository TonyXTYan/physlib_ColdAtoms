# A trap for which the condensate is known

Module `PhyslibColdAtoms.DiluteGas.TrapExample`, source [`PhyslibColdAtoms/DiluteGas/TrapExample.lean`](../../../PhyslibColdAtoms/DiluteGas/TrapExample.lean).

## Overview

`TrapLimit` assumes a positive solution `φ` of the Gross-Pitaevskii equation. Here is a trap where `φ` can be
written down, with the interaction on: `φ` is a Gaussian, and the trap is

  `V(x) = (ħ²/2m)(|x|² - 3) - g φ(x)²`,

a harmonic trap with a dip in the middle that makes up for the repulsion. So the assumptions of
`tendsto_trapGround` can be met for every coupling `g`, and for this trap nothing is assumed.

## Key results

* `gauss_gp` : the Gaussian solves the stationary Gross-Pitaevskii equation in this trap.
* `tendsto_trapGround_gauss` : **the limit of the energy of the gas in this trap**, with no assumption about `φ`.

### `PhyslibColdAtoms.DiluteGas.sqDist`

`|x|²`.

```lean
def PhyslibColdAtoms.DiluteGas.sqDist (x : PhyslibColdAtoms.ManyAtoms.Pos 3) : ℝ
```

Definition:

```lean
noncomputable def sqDist (x : Pos 3) : ℝ := ∑ a, x a ^ 2
```

### `PhyslibColdAtoms.DiluteGas.gauss`

The normalised Gaussian `π^{-3/4} e^{-|x|²/2}`.

```lean
def PhyslibColdAtoms.DiluteGas.gauss (x : PhyslibColdAtoms.ManyAtoms.Pos 3) : ℝ
```

Definition:

```lean
noncomputable def gauss (x : Pos 3) : ℝ := √((√Real.pi ^ 3)⁻¹) * Real.exp (-(sqDist x / 2))
```

### `PhyslibColdAtoms.DiluteGas.sqDist_nonneg`

```lean
theorem PhyslibColdAtoms.DiluteGas.sqDist_nonneg (x : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  0 ≤ PhyslibColdAtoms.DiluteGas.sqDist x
```

### `PhyslibColdAtoms.DiluteGas.contDiff_sqDist`

```lean
theorem PhyslibColdAtoms.DiluteGas.contDiff_sqDist {n : WithTop ℕ∞} :
  ContDiff ℝ n PhyslibColdAtoms.DiluteGas.sqDist
```

### `PhyslibColdAtoms.DiluteGas.contDiff_gauss`

```lean
theorem PhyslibColdAtoms.DiluteGas.contDiff_gauss {n : WithTop ℕ∞} :
  ContDiff ℝ n PhyslibColdAtoms.DiluteGas.gauss
```

### `PhyslibColdAtoms.DiluteGas.gauss_pos`

```lean
theorem PhyslibColdAtoms.DiluteGas.gauss_pos (x : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  0 < PhyslibColdAtoms.DiluteGas.gauss x
```

### `PhyslibColdAtoms.DiluteGas.gauss_sq`

```lean
theorem PhyslibColdAtoms.DiluteGas.gauss_sq (x : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.DiluteGas.gauss x ^ 2 =
    (√Real.pi ^ 3)⁻¹ * Real.exp (-PhyslibColdAtoms.DiluteGas.sqDist x)
```

### `PhyslibColdAtoms.DiluteGas.exp_sqDist`

```lean
theorem PhyslibColdAtoms.DiluteGas.exp_sqDist (b : ℝ) (x : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  Real.exp (-(b * PhyslibColdAtoms.DiluteGas.sqDist x)) = ∏ a, Real.exp (-b * x a ^ 2)
```

### `PhyslibColdAtoms.DiluteGas.integrable_exp_sqDist`

```lean
theorem PhyslibColdAtoms.DiluteGas.integrable_exp_sqDist {b : ℝ} (hb : 0 < b) :
  MeasureTheory.Integrable (fun x => Real.exp (-(b * PhyslibColdAtoms.DiluteGas.sqDist x)))
    MeasureTheory.volume
```

Hypotheses:

- `hb : 0 < b`

### `PhyslibColdAtoms.DiluteGas.integral_gauss_sq`

```lean
theorem PhyslibColdAtoms.DiluteGas.integral_gauss_sq :
  ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), PhyslibColdAtoms.DiluteGas.gauss x ^ 2 = 1
```

### `PhyslibColdAtoms.DiluteGas.fderiv_sqDist`

```lean
theorem PhyslibColdAtoms.DiluteGas.fderiv_sqDist (x : PhyslibColdAtoms.ManyAtoms.Pos 3) (a : Fin 3) :
  (fderiv ℝ PhyslibColdAtoms.DiluteGas.sqDist x) (Pi.single a 1) = 2 * x a
```

### `PhyslibColdAtoms.DiluteGas.fderiv_gauss`

```lean
theorem PhyslibColdAtoms.DiluteGas.fderiv_gauss (x : PhyslibColdAtoms.ManyAtoms.Pos 3) (a : Fin 3) :
  (fderiv ℝ PhyslibColdAtoms.DiluteGas.gauss x) (Pi.single a 1) =
    -x a * PhyslibColdAtoms.DiluteGas.gauss x
```

### `PhyslibColdAtoms.DiluteGas.lapR_gauss`

```lean
theorem PhyslibColdAtoms.DiluteGas.lapR_gauss (x : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.DiluteGas.lapR PhyslibColdAtoms.DiluteGas.gauss x =
    (PhyslibColdAtoms.DiluteGas.sqDist x - 3) * PhyslibColdAtoms.DiluteGas.gauss x
```

### `PhyslibColdAtoms.DiluteGas.gradSq_gauss`

```lean
theorem PhyslibColdAtoms.DiluteGas.gradSq_gauss (x : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.ManyAtoms.gradSq (fun y => ↑(PhyslibColdAtoms.DiluteGas.gauss y)) x =
    PhyslibColdAtoms.DiluteGas.sqDist x * PhyslibColdAtoms.DiluteGas.gauss x ^ 2
```

### `PhyslibColdAtoms.DiluteGas.tendsto_gauss`

```lean
theorem PhyslibColdAtoms.DiluteGas.tendsto_gauss :
  Filter.Tendsto PhyslibColdAtoms.DiluteGas.gauss
    (Filter.cocompact (PhyslibColdAtoms.ManyAtoms.Pos 3)) (nhds 0)
```

### `PhyslibColdAtoms.DiluteGas.dipTrap`

A harmonic trap with a dip that makes up for the repulsion of the atoms.

```lean
def PhyslibColdAtoms.DiluteGas.dipTrap (m g : ℝ) (x : PhyslibColdAtoms.ManyAtoms.Pos 3) : ℝ
```

Definition:

```lean
noncomputable def dipTrap (m g : ℝ) (x : Pos 3) : ℝ := ℏ ^ 2 / (2 * m) * (sqDist x - 3) - g * gauss x ^ 2
```

### `PhyslibColdAtoms.DiluteGas.continuous_dipTrap`

```lean
theorem PhyslibColdAtoms.DiluteGas.continuous_dipTrap (m g : ℝ) :
  Continuous (PhyslibColdAtoms.DiluteGas.dipTrap m g)
```

### `PhyslibColdAtoms.DiluteGas.gauss_gp`

**The Gaussian solves the stationary Gross-Pitaevskii equation** in this trap.

```lean
theorem PhyslibColdAtoms.DiluteGas.gauss_gp (m g : ℝ) (x : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.GrossPitaevskii.gpOperator m g (PhyslibColdAtoms.DiluteGas.dipTrap m g)
      (fun x => ↑(PhyslibColdAtoms.DiluteGas.gauss x)) x =
    0 • ↑(PhyslibColdAtoms.DiluteGas.gauss x)
```

### `PhyslibColdAtoms.DiluteGas.finiteEnergy_gauss`

```lean
theorem PhyslibColdAtoms.DiluteGas.finiteEnergy_gauss (m g : ℝ) :
  PhyslibColdAtoms.GrossPitaevskii.FiniteEnergy (PhyslibColdAtoms.DiluteGas.dipTrap m g) fun x =>
    ↑(PhyslibColdAtoms.DiluteGas.gauss x)
```

### `PhyslibColdAtoms.DiluteGas.tendsto_trapGround_gauss`

**The energy of the gas in a trap for which nothing is assumed about the condensate.**

```lean
theorem PhyslibColdAtoms.DiluteGas.tendsto_trapGround_gauss {S : PhyslibColdAtoms.Scattering.ShortRange}
  {m : ℝ} (hm : 0 < m) (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) {lam : ℝ} (hlam : 0 < lam) :
  Filter.Tendsto
    (fun N =>
      (lam * ↑N) ^ 2 *
          PhyslibColdAtoms.DiluteGas.trapGround m S
            (PhyslibColdAtoms.DiluteGas.stretch
              (PhyslibColdAtoms.DiluteGas.dipTrap m
                (PhyslibColdAtoms.DiluteGas.pairCoupling m S / lam))
              (lam * ↑N))
            N /
        ↑N)
    Filter.atTop
    (nhds
      (PhyslibColdAtoms.ManyAtoms.gpEnergy m (PhyslibColdAtoms.DiluteGas.pairCoupling m S / lam)
        (PhyslibColdAtoms.DiluteGas.dipTrap m (PhyslibColdAtoms.DiluteGas.pairCoupling m S / lam))
        fun x => ↑(PhyslibColdAtoms.DiluteGas.gauss x)))
```

Hypotheses:

- `hm : 0 < m`
- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hlam : 0 < lam`
