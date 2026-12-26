# The grand canonical weights of an ideal Bose gas

Module `PhyslibColdAtoms.BoseGas.GrandCanonical`, source [`PhyslibColdAtoms/BoseGas/GrandCanonical.lean`](../../../PhyslibColdAtoms/BoseGas/GrandCanonical.lean).

## Overview

Independent identical bosons in levels `ε i`. A state is a set of occupation numbers `n`, with energy
`E = ∑ nᵢ εᵢ` and `N = ∑ nᵢ` atoms. Suppose only the mean energy and the mean number of atoms are
known. The distribution over states with the largest entropy, by the general result of
`PhyslibStatisticalMechanics.Ensembles.MaximumEntropy`, is `e^{-(βE - αN)}/Z`, and it is the only
one with that entropy. Here `β` and `α` are the numbers for which the two means come out right, with
`β = 1/k_BΘ` and `α = μ/k_BΘ`.

The Bose occupations of `PhyslibColdAtoms.BoseGas.Occupation` and the numbers of atoms used in
`PhyslibColdAtoms.BoseGas.TrapCondensation` are means over these weights.

What remains a principle, and is not derived, is that the gas is described by the distribution of
largest entropy.

## Key results

* `entropy_le_idealGas`, `eq_of_entropy_ge_idealGas` : the maximum, and that it is reached once.
* `HarmonicTrap.summable_bose`, `HarmonicTrap.summable_mul_bose` : in a trap of any dimension, with
  `μ` below the lowest level, the number of atoms and the energy are finite.
* `HarmonicTrap.entropy_le` : the maximum entropy statement in a trap.
* `HarmonicTrap.hasSum_mean_number` : the mean number of atoms is `total`, the number that fixes the
  fugacity in `TrapCondensation`.
* `grandCanonicalEnsemble`, `probability_eq_gibbs` : these are the probabilities of Physlib's
  canonical ensemble for the energy `E - μN`.

### `PhyslibColdAtoms.exponent`

The exponent `(ε - μ)/k_BΘ`, written `βε - α`.

```lean
def PhyslibColdAtoms.exponent.{u_1} {ι : Type u_1} (ε : ι → ℝ) (β α : ℝ) (i : ι) : ℝ
```

Definition:

```lean
noncomputable def exponent (ε : ι → ℝ) (β α : ℝ) (i : ι) : ℝ := β * ε i - α
```

### `PhyslibColdAtoms.cost_exponent`

```lean
theorem PhyslibColdAtoms.cost_exponent.{u_1} {ι : Type u_1} (ε : ι → ℝ) (β α : ℝ) (n : ι →₀ ℕ) :
  PhyslibColdAtoms.cost (PhyslibColdAtoms.exponent ε β α) n =
    β * PhyslibColdAtoms.cost ε n - α * ↑(PhyslibColdAtoms.totalNumber n)
```

### `PhyslibColdAtoms.hasSum_mean_totalNumber`

The mean number of atoms is the sum of the Bose occupations.

```lean
theorem PhyslibColdAtoms.hasSum_mean_totalNumber.{u_1} {ι : Type u_1} {x : ι → ℝ} (hx : ∀ (i : ι), 0 < x i)
  (hb : Summable fun i => PhyslibColdAtoms.bose (x i)) :
  HasSum
    (fun n =>
      PhyslibStatisticalMechanics.gibbs (PhyslibColdAtoms.cost x) n *
        ↑(PhyslibColdAtoms.totalNumber n))
    (∑' (i : ι), PhyslibColdAtoms.bose (x i))
```

Hypotheses:

- `hx : ∀ (i : ι), 0 < x i`
- `hb : Summable fun i => PhyslibColdAtoms.bose (x i)`

### `PhyslibColdAtoms.summable_energy`

With `β ≠ 0` the energy of the gas has a finite mean.

```lean
theorem PhyslibColdAtoms.summable_energy.{u_1} {ι : Type u_1} {ε : ι → ℝ} {β α : ℝ} (hβ : β ≠ 0)
  (hx : ∀ (i : ι), 0 < PhyslibColdAtoms.exponent ε β α i)
  (hb : Summable fun i => PhyslibColdAtoms.bose (PhyslibColdAtoms.exponent ε β α i))
  (hxb :
    Summable fun i =>
      PhyslibColdAtoms.exponent ε β α i *
        PhyslibColdAtoms.bose (PhyslibColdAtoms.exponent ε β α i)) :
  Summable fun n =>
    PhyslibStatisticalMechanics.gibbs (PhyslibColdAtoms.cost (PhyslibColdAtoms.exponent ε β α)) n *
      PhyslibColdAtoms.cost ε n
```

Hypotheses:

- `hβ : β ≠ 0`
- `hx : ∀ (i : ι), 0 < PhyslibColdAtoms.exponent ε β α i`
- `hb : Summable fun i => PhyslibColdAtoms.bose (PhyslibColdAtoms.exponent ε β α i)`
- `hxb : Summable fun i => PhyslibColdAtoms.exponent ε β α i * PhyslibColdAtoms.bose (PhyslibColdAtoms.exponent ε β α i)`

### `PhyslibColdAtoms.entropy_le_idealGas`

**The grand canonical weights have the largest entropy** among all distributions over the states
of the gas with the same mean energy and the same mean number of atoms.

```lean
theorem PhyslibColdAtoms.entropy_le_idealGas.{u_1} {ι : Type u_1} {ε : ι → ℝ} {β α : ℝ} (hβ : β ≠ 0)
  (hx : ∀ (i : ι), 0 < PhyslibColdAtoms.exponent ε β α i)
  (hb : Summable fun i => PhyslibColdAtoms.bose (PhyslibColdAtoms.exponent ε β α i))
  (hxb :
    Summable fun i =>
      PhyslibColdAtoms.exponent ε β α i * PhyslibColdAtoms.bose (PhyslibColdAtoms.exponent ε β α i))
  {q : (ι →₀ ℕ) → ℝ} (hq : PhyslibStatisticalMechanics.IsProb q)
  (sE : Summable fun n => q n * PhyslibColdAtoms.cost ε n)
  (sN : Summable fun n => q n * ↑(PhyslibColdAtoms.totalNumber n))
  (hE :
    ∑' (n : ι →₀ ℕ), q n * PhyslibColdAtoms.cost ε n =
      ∑' (n : ι →₀ ℕ),
        PhyslibStatisticalMechanics.gibbs (PhyslibColdAtoms.cost (PhyslibColdAtoms.exponent ε β α))
            n *
          PhyslibColdAtoms.cost ε n)
  (hN :
    ∑' (n : ι →₀ ℕ), q n * ↑(PhyslibColdAtoms.totalNumber n) =
      ∑' (n : ι →₀ ℕ),
        PhyslibStatisticalMechanics.gibbs (PhyslibColdAtoms.cost (PhyslibColdAtoms.exponent ε β α))
            n *
          ↑(PhyslibColdAtoms.totalNumber n)) :
  PhyslibStatisticalMechanics.entropy q ≤
    PhyslibStatisticalMechanics.entropy
      (PhyslibStatisticalMechanics.gibbs (PhyslibColdAtoms.cost (PhyslibColdAtoms.exponent ε β α)))
```

Hypotheses:

- `hβ : β ≠ 0`
- `hx : ∀ (i : ι), 0 < PhyslibColdAtoms.exponent ε β α i`
- `hb : Summable fun i => PhyslibColdAtoms.bose (PhyslibColdAtoms.exponent ε β α i)`
- `hxb : Summable fun i => PhyslibColdAtoms.exponent ε β α i * PhyslibColdAtoms.bose (PhyslibColdAtoms.exponent ε β α i)`
- `hq : PhyslibStatisticalMechanics.IsProb q`
- `sE : Summable fun n => q n * PhyslibColdAtoms.cost ε n`
- `sN : Summable fun n => q n * ↑(PhyslibColdAtoms.totalNumber n)`
- `hE : ∑' (n : ι →₀ ℕ), q n * PhyslibColdAtoms.cost ε n = ∑' (n : ι →₀ ℕ), PhyslibStatisticalMechanics.gibbs (PhyslibColdAtoms.cost (PhyslibColdAtoms.exponent ε β α)) n * PhyslibColdAtoms.cost ε n`
- `hN : ∑' (n : ι →₀ ℕ), q n * ↑(PhyslibColdAtoms.totalNumber n) = ∑' (n : ι →₀ ℕ), PhyslibStatisticalMechanics.gibbs (PhyslibColdAtoms.cost (PhyslibColdAtoms.exponent ε β α)) n * ↑(PhyslibColdAtoms.totalNumber n)`

### `PhyslibColdAtoms.eq_of_entropy_ge_idealGas`

**No other distribution** with these means has as much entropy.

```lean
theorem PhyslibColdAtoms.eq_of_entropy_ge_idealGas.{u_1} {ι : Type u_1} {ε : ι → ℝ} {β α : ℝ} (hβ : β ≠ 0)
  (hx : ∀ (i : ι), 0 < PhyslibColdAtoms.exponent ε β α i)
  (hb : Summable fun i => PhyslibColdAtoms.bose (PhyslibColdAtoms.exponent ε β α i))
  (hxb :
    Summable fun i =>
      PhyslibColdAtoms.exponent ε β α i * PhyslibColdAtoms.bose (PhyslibColdAtoms.exponent ε β α i))
  {q : (ι →₀ ℕ) → ℝ} (hq : PhyslibStatisticalMechanics.IsProb q)
  (sE : Summable fun n => q n * PhyslibColdAtoms.cost ε n)
  (sN : Summable fun n => q n * ↑(PhyslibColdAtoms.totalNumber n))
  (hE :
    ∑' (n : ι →₀ ℕ), q n * PhyslibColdAtoms.cost ε n =
      ∑' (n : ι →₀ ℕ),
        PhyslibStatisticalMechanics.gibbs (PhyslibColdAtoms.cost (PhyslibColdAtoms.exponent ε β α))
            n *
          PhyslibColdAtoms.cost ε n)
  (hN :
    ∑' (n : ι →₀ ℕ), q n * ↑(PhyslibColdAtoms.totalNumber n) =
      ∑' (n : ι →₀ ℕ),
        PhyslibStatisticalMechanics.gibbs (PhyslibColdAtoms.cost (PhyslibColdAtoms.exponent ε β α))
            n *
          ↑(PhyslibColdAtoms.totalNumber n))
  (hS :
    PhyslibStatisticalMechanics.entropy
        (PhyslibStatisticalMechanics.gibbs
          (PhyslibColdAtoms.cost (PhyslibColdAtoms.exponent ε β α))) ≤
      PhyslibStatisticalMechanics.entropy q) :
  q = PhyslibStatisticalMechanics.gibbs (PhyslibColdAtoms.cost (PhyslibColdAtoms.exponent ε β α))
```

Hypotheses:

- `hβ : β ≠ 0`
- `hx : ∀ (i : ι), 0 < PhyslibColdAtoms.exponent ε β α i`
- `hb : Summable fun i => PhyslibColdAtoms.bose (PhyslibColdAtoms.exponent ε β α i)`
- `hxb : Summable fun i => PhyslibColdAtoms.exponent ε β α i * PhyslibColdAtoms.bose (PhyslibColdAtoms.exponent ε β α i)`
- `hq : PhyslibStatisticalMechanics.IsProb q`
- `sE : Summable fun n => q n * PhyslibColdAtoms.cost ε n`
- `sN : Summable fun n => q n * ↑(PhyslibColdAtoms.totalNumber n)`
- `hE : ∑' (n : ι →₀ ℕ), q n * PhyslibColdAtoms.cost ε n = ∑' (n : ι →₀ ℕ), PhyslibStatisticalMechanics.gibbs (PhyslibColdAtoms.cost (PhyslibColdAtoms.exponent ε β α)) n * PhyslibColdAtoms.cost ε n`
- `hN : ∑' (n : ι →₀ ℕ), q n * ↑(PhyslibColdAtoms.totalNumber n) = ∑' (n : ι →₀ ℕ), PhyslibStatisticalMechanics.gibbs (PhyslibColdAtoms.cost (PhyslibColdAtoms.exponent ε β α)) n * ↑(PhyslibColdAtoms.totalNumber n)`
- `hS : PhyslibStatisticalMechanics.entropy (PhyslibStatisticalMechanics.gibbs (PhyslibColdAtoms.cost (PhyslibColdAtoms.exponent ε β α))) ≤ PhyslibStatisticalMechanics.entropy q`

## B. In a trap

### `PhyslibColdAtoms.mul_bose_le`

`x/(eˣ - 1) ≤ e^{-x/2}`.

```lean
theorem PhyslibColdAtoms.mul_bose_le {x : ℝ} (hx : 0 < x) :
  x * PhyslibColdAtoms.bose x ≤ Real.exp (-(x / 2))
```

Hypotheses:

- `hx : 0 < x`

### `PhyslibColdAtoms.HarmonicTrap.levelExponent`

`(Eₙ - μ)/k_BΘ` for the level `n` of the trap.

```lean
def PhyslibColdAtoms.HarmonicTrap.levelExponent {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (kB : BoltzmannConstant) (Θ μ : ℝ) : (Fin d → ℕ) → ℝ
```

Definition:

```lean
noncomputable def levelExponent (Θ μ : ℝ) : (Fin d → ℕ) → ℝ :=
  exponent T.energy (1 / (kB.val * Θ)) (μ / (kB.val * Θ))
```

### `PhyslibColdAtoms.HarmonicTrap.levelExponent_eq`

```lean
theorem PhyslibColdAtoms.HarmonicTrap.levelExponent_eq {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (kB : BoltzmannConstant) (Θ μ : ℝ) (n : Fin d → ℕ) :
  T.levelExponent kB Θ μ n = (T.energy n - μ) / (kB.val * Θ)
```

### `PhyslibColdAtoms.HarmonicTrap.levelExponent_eq_add`

```lean
theorem PhyslibColdAtoms.HarmonicTrap.levelExponent_eq_add {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (kB : BoltzmannConstant) (Θ μ : ℝ) (n : Fin d → ℕ) :
  T.levelExponent kB Θ μ n =
    PhyslibColdAtoms.excitation (T.spacing kB Θ) n + (T.groundEnergy - μ) / (kB.val * Θ)
```

### `PhyslibColdAtoms.HarmonicTrap.levelExponent_pos`

```lean
theorem PhyslibColdAtoms.HarmonicTrap.levelExponent_pos {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (kB : BoltzmannConstant) {Θ μ : ℝ} (hΘ : 0 < Θ) (hμ : μ < T.groundEnergy) (n : Fin d → ℕ) :
  0 < T.levelExponent kB Θ μ n
```

Hypotheses:

- `hΘ : 0 < Θ`
- `hμ : μ < T.groundEnergy`

### `PhyslibColdAtoms.HarmonicTrap.summable_bose`

The Bose occupations of a trap have a finite sum in any dimension.

```lean
theorem PhyslibColdAtoms.HarmonicTrap.summable_bose {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (kB : BoltzmannConstant) {Θ μ : ℝ} (hΘ : 0 < Θ) (hμ : μ < T.groundEnergy) :
  Summable fun n => PhyslibColdAtoms.bose (T.levelExponent kB Θ μ n)
```

Hypotheses:

- `hΘ : 0 < Θ`
- `hμ : μ < T.groundEnergy`

### `PhyslibColdAtoms.HarmonicTrap.summable_mul_bose`

The energy of a trapped Bose gas has a finite mean in any dimension.

```lean
theorem PhyslibColdAtoms.HarmonicTrap.summable_mul_bose {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (kB : BoltzmannConstant) {Θ μ : ℝ} (hΘ : 0 < Θ) (hμ : μ < T.groundEnergy) :
  Summable fun n => T.levelExponent kB Θ μ n * PhyslibColdAtoms.bose (T.levelExponent kB Θ μ n)
```

Hypotheses:

- `hΘ : 0 < Θ`
- `hμ : μ < T.groundEnergy`

### `PhyslibColdAtoms.HarmonicTrap.entropy_le`

**Maximum entropy in a trap.** Among all distributions over the states of the gas with the same
mean energy and mean number of atoms, the weights `e^{-(E - μN)/k_BΘ}/Z` have the largest entropy, and
only they do.

```lean
theorem PhyslibColdAtoms.HarmonicTrap.entropy_le {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (kB : BoltzmannConstant) {Θ μ : ℝ} (hΘ : 0 < Θ) (hμ : μ < T.groundEnergy)
  {q : ((Fin d → ℕ) →₀ ℕ) → ℝ} (hq : PhyslibStatisticalMechanics.IsProb q)
  (sE : Summable fun n => q n * PhyslibColdAtoms.cost T.energy n)
  (sN : Summable fun n => q n * ↑(PhyslibColdAtoms.totalNumber n))
  (hE :
    ∑' (n : (Fin d → ℕ) →₀ ℕ), q n * PhyslibColdAtoms.cost T.energy n =
      ∑' (n : (Fin d → ℕ) →₀ ℕ),
        PhyslibStatisticalMechanics.gibbs (PhyslibColdAtoms.cost (T.levelExponent kB Θ μ)) n *
          PhyslibColdAtoms.cost T.energy n)
  (hN :
    ∑' (n : (Fin d → ℕ) →₀ ℕ), q n * ↑(PhyslibColdAtoms.totalNumber n) =
      ∑' (n : (Fin d → ℕ) →₀ ℕ),
        PhyslibStatisticalMechanics.gibbs (PhyslibColdAtoms.cost (T.levelExponent kB Θ μ)) n *
          ↑(PhyslibColdAtoms.totalNumber n)) :
  PhyslibStatisticalMechanics.entropy q ≤
      PhyslibStatisticalMechanics.entropy
        (PhyslibStatisticalMechanics.gibbs (PhyslibColdAtoms.cost (T.levelExponent kB Θ μ))) ∧
    (PhyslibStatisticalMechanics.entropy
          (PhyslibStatisticalMechanics.gibbs (PhyslibColdAtoms.cost (T.levelExponent kB Θ μ))) ≤
        PhyslibStatisticalMechanics.entropy q →
      q = PhyslibStatisticalMechanics.gibbs (PhyslibColdAtoms.cost (T.levelExponent kB Θ μ)))
```

Hypotheses:

- `hΘ : 0 < Θ`
- `hμ : μ < T.groundEnergy`
- `hq : PhyslibStatisticalMechanics.IsProb q`
- `sE : Summable fun n => q n * PhyslibColdAtoms.cost T.energy n`
- `sN : Summable fun n => q n * ↑(PhyslibColdAtoms.totalNumber n)`
- `hE : ∑' (n : (Fin d → ℕ) →₀ ℕ), q n * PhyslibColdAtoms.cost T.energy n = ∑' (n : (Fin d → ℕ) →₀ ℕ), PhyslibStatisticalMechanics.gibbs (PhyslibColdAtoms.cost (T.levelExponent kB Θ μ)) n * PhyslibColdAtoms.cost T.energy n`
- `hN : ∑' (n : (Fin d → ℕ) →₀ ℕ), q n * ↑(PhyslibColdAtoms.totalNumber n) = ∑' (n : (Fin d → ℕ) →₀ ℕ), PhyslibStatisticalMechanics.gibbs (PhyslibColdAtoms.cost (T.levelExponent kB Θ μ)) n * ↑(PhyslibColdAtoms.totalNumber n)`

### `PhyslibColdAtoms.HarmonicTrap.hasSum_mean_number`

**The mean number of atoms** over these weights is the number `total` used for condensation in a
trap, at the fugacity `z = e^{(μ - E₀)/k_BΘ}`.

```lean
theorem PhyslibColdAtoms.HarmonicTrap.hasSum_mean_number {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (kB : BoltzmannConstant) {Θ μ : ℝ} (hd : 2 ≤ d) (hΘ : 0 < Θ) (hμ : μ < T.groundEnergy) :
  HasSum
    (fun n =>
      PhyslibStatisticalMechanics.gibbs (PhyslibColdAtoms.cost (T.levelExponent kB Θ μ)) n *
        ↑(PhyslibColdAtoms.totalNumber n))
    (PhyslibColdAtoms.total (T.spacing kB Θ) (Real.exp ((μ - T.groundEnergy) / (kB.val * Θ))))
```

Hypotheses:

- `hd : 2 ≤ d`
- `hΘ : 0 < Θ`
- `hμ : μ < T.groundEnergy`

## C. Physlib's canonical ensemble

### `PhyslibColdAtoms.occupationMeasurableSpace`

Every set of states counts as measurable.

```lean
def PhyslibColdAtoms.occupationMeasurableSpace {κ : Type} : MeasurableSpace (κ →₀ ℕ)
```

Definition:

```lean
local instance occupationMeasurableSpace {κ : Type} : MeasurableSpace (κ →₀ ℕ) := ⊤
```

### `PhyslibColdAtoms.instDiscreteMeasurableSpaceFinsuppNat_physlibColdAtoms`

```lean
theorem PhyslibColdAtoms.instDiscreteMeasurableSpaceFinsuppNat_physlibColdAtoms {κ : Type} :
  DiscreteMeasurableSpace (κ →₀ ℕ)
```

### `PhyslibColdAtoms.grandCanonicalEnsemble`

Physlib's canonical ensemble on the occupation numbers, for the energy `E - μN` and with every
state counted once.

```lean
def PhyslibColdAtoms.grandCanonicalEnsemble {κ : Type} [Countable κ] (ε : κ → ℝ) (μ : ℝ) :
  CanonicalEnsemble (κ →₀ ℕ)
```

Definition:

```lean
noncomputable def grandCanonicalEnsemble {κ : Type} [Countable κ] (ε : κ → ℝ) (μ : ℝ) :
    CanonicalEnsemble (κ →₀ ℕ) where
  energy n := cost ε n - μ * totalNumber n
  dof := 0
  phaseSpaceunit := 1
  hPos := one_pos
  energy_measurable := Measurable.of_discrete
  μ := Measure.count
```

### `PhyslibColdAtoms.probability_eq_gibbs`

**Its probabilities are the weights used here.**

```lean
theorem PhyslibColdAtoms.probability_eq_gibbs {κ : Type} [Countable κ] (kB : BoltzmannConstant)
  (Θ : Temperature) (ε : κ → ℝ) (μ : ℝ) (n : κ →₀ ℕ) :
  CanonicalEnsemble.probability kB (PhyslibColdAtoms.grandCanonicalEnsemble ε μ) Θ n =
    PhyslibStatisticalMechanics.gibbs
      (PhyslibColdAtoms.cost
        (PhyslibColdAtoms.exponent ε (↑(Temperature.β kB Θ)) (↑(Temperature.β kB Θ) * μ)))
      n
```

Hypotheses:

- `[Countable κ]`
