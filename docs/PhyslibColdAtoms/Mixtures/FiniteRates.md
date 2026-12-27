# The rate coefficient from finite contact Hamiltonians

Module `PhyslibColdAtoms.Mixtures.FiniteRates`, source [`PhyslibColdAtoms/Mixtures/FiniteRates.lean`](../../../PhyslibColdAtoms/Mixtures/FiniteRates.lean).

## Overview

Choose any finite set S of integer momentum transfers. Label the modes of the
first species by p + q and those of the second by i − q for q in S together
with zero. The initial pair has q = 0. Sum the squared first-order amplitudes
to the other pairs of the same total momentum and divide by the observation time.

## Key results

* `relative_shift` gives the same reciprocal spacing for any two masses.
* `finiteRate_eq` evaluates this sum for each finite Hamiltonian.
* `exchange_rate` checks the normalisation for a resonant exchange.
* `tendsto_finiteRate` removes the cut-off at fixed box size and time.
* `tendsto_cubic_rate` increases the volume at fixed time and incident velocities.
* `collision_coefficient` gives 4πa² times the relative speed by taking
  three limits in order.
* `reversal_le_boxRate` and `fixed_box_diverges` show why the volume limit
  matters. At fixed volume a single resonant reversal can make the leading
  rate grow without bound as the observation time increases.

## Hypotheses

There is one atom of each species, a diagonal free Hamiltonian and only the
contact interaction. The masses and the initial side length L are positive.
At fixed time first exhaust the transfers, then take cubes of side nL with
incident labels np and ni. Finally let the time tend to infinity. All rates
use the leading perturbative probability. No uniform control of higher orders
in the cut-off or the volume is assumed or concluded.

### `PhyslibColdAtoms.Mixtures.Contact.relativeVector`

The relative wave vector has the direction of the relative velocity.

```lean
def PhyslibColdAtoms.Mixtures.Contact.relativeVector (m₁ m₂ L : ℝ) (p i : Fin 3 → ℤ) :
  PhyslibColdAtoms.Scattering.Space3
```

Definition:

```lean
def relativeVector (m₁ m₂ L : ℝ) (p i : Fin 3 → ℤ) : Space3 :=
  (reducedMass m₁ m₂ / (ℏ : ℝ)) • (velocity m₁ L p - velocity m₂ L i)
```

### `PhyslibColdAtoms.Mixtures.Contact.norm_relativeVector`

The length is the wave number entering the free dispersion.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.norm_relativeVector {m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂)
  (L : ℝ) (p i : Fin 3 → ℤ) :
  ‖PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ L p i‖ =
    PhyslibColdAtoms.Mixtures.Contact.relative m₁ m₂ L p i
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`

### `PhyslibColdAtoms.Mixtures.Contact.relative_shift`

**The spacing is 2π/L even at unequal masses.** Momentum conservation
leaves the difference q − p as the only free transfer label.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.relative_shift {m₁ m₂ L : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂)
  (hL : 0 < L) {p q i j : Fin 3 → ℤ} (hm : q + j = p + i) :
  PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ L q j =
    PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ L p i +
      PhyslibColdAtoms.BoxSum.point (2 * Real.pi / L) (q - p)
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : 0 < L`
- `hm : q + j = p + i`

## A finite set of transfers

### `PhyslibColdAtoms.Mixtures.Contact.channel`

A transfer from the pair of modes (a,a) to (b,b) in a finite Hamiltonian.
Staying in the incident pair is excluded from the transition probability.

```lean
def PhyslibColdAtoms.Mixtures.Contact.channel {d : ℕ} (P K : Fin d → Fin 3 → ℤ) (m₁ m₂ L g t : ℝ)
  (a b : Fin d) : ℝ
```

Definition:

```lean
def channel {d : ℕ} (P K : Fin d → Fin 3 → ℤ) (m₁ m₂ L g t : ℝ) (a b : Fin d) : ℝ :=
  if h : a = b then 0 else
    let n : Label (Fin d) (Fin d) := ({a}, Finsupp.single a 1)
    let εB := fun j => boxEnergy m₁ L (P j)
    let εF := fun j => boxEnergy m₂ L (K j)
    let H₀ := (free εB εF).onSector (∑ j, n.2 j) n.1.card
    let V := (interaction P K g (L ^ 3)).onSector (∑ j, n.2 j) n.1.card
    let y := outgoing n h (by simp [n]) (k := a) (l := b) (by simp [n]) (by simp [n, Ne.symm h])
    ‖firstAmplitude ℏ H₀ V (incoming n) y t‖ ^ 2
```

### `PhyslibColdAtoms.Mixtures.Contact.labelAt`

Number the finitely many transfer labels so that the fermion operators
have a fixed order. The zero label is present even when S omits it.

```lean
def PhyslibColdAtoms.Mixtures.Contact.labelAt (S : Finset (Fin 3 → ℤ)) (j : Fin (insert 0 S).card) :
  Fin 3 → ℤ
```

Definition:

```lean
def labelAt (S : Finset (Fin 3 → ℤ)) (j : Fin (insert (0 : Fin 3 → ℤ) S).card) :
    Fin 3 → ℤ := ((insert (0 : Fin 3 → ℤ) S).equivFin.symm j).val
```

### `PhyslibColdAtoms.Mixtures.Contact.finiteRate`

The sum of the first-order probabilities divided by time in a finite box
with a finite set of available transfers.

```lean
def PhyslibColdAtoms.Mixtures.Contact.finiteRate (m₁ m₂ L g t : ℝ) (p i : Fin 3 → ℤ)
  (S : Finset (Fin 3 → ℤ)) : ℝ
```

Definition:

```lean
def finiteRate (m₁ m₂ L g t : ℝ) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) : ℝ :=
  let e := (insert (0 : Fin 3 → ℤ) S).equivFin
  (∑ q ∈ S.attach, channel (fun j => p + labelAt S j) (fun j => i - labelAt S j)
    m₁ m₂ L g t (e ⟨0, Finset.mem_insert_self ..⟩) (e ⟨q.val, Finset.mem_insert_of_mem q.property⟩)) / t
```

### `PhyslibColdAtoms.Mixtures.Contact.finiteRate_eq`

**Exact evaluation of the first-order sum** for any finite set of transfers.
The arbitrary enumeration of the fermion modes has disappeared.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.finiteRate_eq {m₁ m₂ L t : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂)
  (hL : 0 < L) (g : ℝ) (ht : 0 ≤ t) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) :
  PhyslibColdAtoms.Mixtures.Contact.finiteRate m₁ m₂ L g t p i S =
    (∑ q ∈ S,
        PhyslibColdAtoms.BoxSum.transfer
          (PhyslibColdAtoms.Scattering.RelativeStates.probability
            (PhyslibColdAtoms.Scattering.reducedMass m₁ m₂)
            (PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ L p i) (g / L ^ 3) t)
          (2 * Real.pi / L) q) /
      t
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : 0 < L`
- `ht : 0 ≤ t`

### `PhyslibColdAtoms.Mixtures.Contact.exchange_rate`

**One resonant transfer.** Distinguishable atoms of equal mass exchange
momenta p and zero. The squared sinc is one, so dividing the leading
probability by t gives (g/L³)² t/ħ².

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.exchange_rate {L t m : ℝ} (hm : 0 < m) (hL : 0 < L) (g : ℝ)
  (ht : 0 < t) {p : Fin 3 → ℤ} (hp : p ≠ 0) :
  PhyslibColdAtoms.Mixtures.Contact.finiteRate m m L g t p 0 {-p} =
    (g / L ^ 3) ^ 2 * t / ↑Constants.ℏ ^ 2
```

Hypotheses:

- `hm : 0 < m`
- `hL : 0 < L`
- `ht : 0 < t`
- `hp : p ≠ 0`

### `PhyslibColdAtoms.Mixtures.Contact.tendsto_finiteRate`

**Removing the cut-off.** For each fixed L and t, the sum over finite
sets converges independently of the order in which transfers are included.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.tendsto_finiteRate {m₁ m₂ L t : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂)
  (hL : 0 < L) (g : ℝ) (ht : 0 ≤ t) (p i : Fin 3 → ℤ) :
  Filter.Tendsto (PhyslibColdAtoms.Mixtures.Contact.finiteRate m₁ m₂ L g t p i) Filter.atTop
    (nhds
      (PhyslibColdAtoms.Scattering.RelativeStates.boxRate
        (PhyslibColdAtoms.Scattering.reducedMass m₁ m₂)
        (PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ L p i) g L t))
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : 0 < L`
- `ht : 0 ≤ t`

## A sequence of physical periodic boxes

### `PhyslibColdAtoms.Mixtures.Contact.velocity_scale`

Scaling the incident label and the box side by the same positive integer
leaves the free velocity unchanged.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.velocity_scale {n : ℕ} (hn : 0 < n) (m L : ℝ) (p : Fin 3 → ℤ) :
  PhyslibColdAtoms.Mixtures.Contact.velocity m (↑n * L) (n • p) =
    PhyslibColdAtoms.Mixtures.Contact.velocity m L p
```

Hypotheses:

- `hn : 0 < n`

### `PhyslibColdAtoms.Mixtures.Contact.tendsto_cubic_rate`

Scale both incoming labels and the side of the cube by the same positive
integer. The incident velocities then agree exactly across the sequence.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.tendsto_cubic_rate {m₁ m₂ L : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂)
  (hL : 0 < L) (p i : Fin 3 → ℤ) (g t : ℝ) :
  have μ := PhyslibColdAtoms.Scattering.reducedMass m₁ m₂;
  Filter.Tendsto
    (fun n =>
      (↑n * L) ^ 3 *
        PhyslibColdAtoms.Scattering.RelativeStates.boxRate μ
          (PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ (↑n * L) (n • p) (n • i)) g
          (↑n * L) t)
    Filter.atTop
    (nhds
      (PhyslibColdAtoms.Scattering.RelativeStates.rate μ 1
        (PhyslibColdAtoms.Bogoliubov.kinetic μ
          (PhyslibColdAtoms.Mixtures.Contact.relative m₁ m₂ L p i))
        (fun x => ↑g) t))
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : 0 < L`

### `PhyslibColdAtoms.Mixtures.Contact.tendsto_cubic_collision`

**A collision coefficient for two fixed incident plane waves.** Take the
volume limit of the leading sum of transitions before the long-time limit.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.tendsto_cubic_collision {m₁ m₂ L : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂)
  (hL : 0 < L) (p i : Fin 3 → ℤ) (a : ℝ) :
  have μ := PhyslibColdAtoms.Scattering.reducedMass m₁ m₂;
  Filter.Tendsto
    (fun t =>
      Filter.atTop.limUnder fun n =>
        (↑n * L) ^ 3 *
          PhyslibColdAtoms.Scattering.RelativeStates.boxRate μ
            (PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ (↑n * L) (n • p) (n • i))
            (PhyslibColdAtoms.Scattering.speciesCoupling m₁ m₂ a) (↑n * L) t)
    Filter.atTop
    (nhds
      (4 * Real.pi * a ^ 2 *
        ‖PhyslibColdAtoms.Mixtures.Contact.velocity m₁ L p -
            PhyslibColdAtoms.Mixtures.Contact.velocity m₂ L i‖))
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : 0 < L`

### `PhyslibColdAtoms.Mixtures.Contact.collision_coefficient`

**The rate coefficient from finite Hamiltonians.** First remove the transfer
cut-off, then increase the volume with incident velocities fixed. Finally take
the long-time limit. Each inner limit exists for positive time and box size.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.collision_coefficient {m₁ m₂ L : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂)
  (hL : 0 < L) (p i : Fin 3 → ℤ) (a : ℝ) :
  Filter.Tendsto
    (fun t =>
      Filter.atTop.limUnder fun n =>
        (↑n * L) ^ 3 *
          Filter.atTop.limUnder
            (PhyslibColdAtoms.Mixtures.Contact.finiteRate m₁ m₂ (↑n * L)
              (PhyslibColdAtoms.Scattering.speciesCoupling m₁ m₂ a) t (n • p) (n • i)))
    Filter.atTop
    (nhds
      (4 * Real.pi * a ^ 2 *
        ‖PhyslibColdAtoms.Mixtures.Contact.velocity m₁ L p -
            PhyslibColdAtoms.Mixtures.Contact.velocity m₂ L i‖))
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : 0 < L`

## The order of the limits

### `PhyslibColdAtoms.Mixtures.Contact.reversal_le_boxRate`

**A resonant lower bound at fixed volume.** With total momentum zero,
the two atoms can reverse their momenta without changing either kinetic
energy. This one transfer contributes a term linear in time to the leading
rate, whatever the two masses.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.reversal_le_boxRate {m₁ m₂ L t : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂)
  (hL : 0 < L) {p : Fin 3 → ℤ} (hp : p ≠ 0) (g : ℝ) (ht : 0 < t) :
  (g / L ^ 3) ^ 2 / ↑Constants.ℏ ^ 2 * t ≤
    PhyslibColdAtoms.Scattering.RelativeStates.boxRate
      (PhyslibColdAtoms.Scattering.reducedMass m₁ m₂)
      (PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ L p (-p)) g L t
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : 0 < L`
- `hp : p ≠ 0`
- `ht : 0 < t`

### `PhyslibColdAtoms.Mixtures.Contact.fixed_box_diverges`

**Taking time first fails.** At fixed side length and nonzero coupling
the leading rate itself diverges for an incident pair with opposite nonzero
momenta. This is a statement about the perturbative term alone.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.fixed_box_diverges {m₁ m₂ L : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂)
  (hL : 0 < L) {p : Fin 3 → ℤ} (hp : p ≠ 0) {g : ℝ} (hg : g ≠ 0) :
  Filter.Tendsto
    (PhyslibColdAtoms.Scattering.RelativeStates.boxRate
      (PhyslibColdAtoms.Scattering.reducedMass m₁ m₂)
      (PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ L p (-p)) g L)
    Filter.atTop Filter.atTop
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : 0 < L`
- `hp : p ≠ 0`
- `hg : g ≠ 0`
