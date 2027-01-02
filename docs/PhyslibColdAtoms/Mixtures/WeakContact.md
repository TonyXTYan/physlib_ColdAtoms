# The collision coefficient from exact finite evolutions

Module `PhyslibColdAtoms.Mixtures.WeakContact`, source [`PhyslibColdAtoms/Mixtures/WeakContact.lean`](../../../PhyslibColdAtoms/Mixtures/WeakContact.lean).

## Overview

Multiply the contact interaction by a real number ε. At fixed time and for
a finite set of modes, divide each exact transition probability by ε².
Its limit as ε tends to zero is the squared first-order amplitude. This
identifies the coefficient of the rate directly from the unitary evolution.

## Key results

* `tendsto_scaled_transition` obtains the leading coefficient for one occupation
  change in a finite mixture.
* `tendsto_exactRate` sums the result over the transfers available to a pair.
* `exactRate_mem` bounds the exact rate by 1/t for every finite set of transfers.
* `tendsto_exactRate_time` gives zero if time grows first, even for a growing cut-off.
* `exact_collision_coefficient` gives 4πa² times the relative speed from
  the exact probability divided by ε² and time, then multiplied by volume.

## Hypotheses

There is one atom of each species for the rate statements. The masses and
initial side length are positive. Take the weak-coupling limit first in each
finite system at fixed time. Next remove the transfer cut-off, take the
large-box limit at fixed incident velocities and finally let time grow.
The coefficient does not describe a long-time limit at fixed nonzero coupling.

### `PhyslibColdAtoms.Mixtures.Contact.interaction_scale`

Scaling the contact strength scales its restriction to every particle sector.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.interaction_scale.{u_1, u_2, u_3} {B : Type u_1} {F : Type u_2}
  {ι : Type u_3} [Fintype B] [DecidableEq B] [Fintype F] [LinearOrder F] [Fintype ι] (P : B → ι → ℤ)
  (K : F → ι → ℤ) (g Ω ε : ℝ) (n m : ℕ) :
  (PhyslibColdAtoms.Mixtures.Contact.interaction P K (ε * g) Ω).onSector n m =
    ↑ε • (PhyslibColdAtoms.Mixtures.Contact.interaction P K g Ω).onSector n m
```

### `PhyslibColdAtoms.Mixtures.Contact.tendsto_scaled_transition`

**Weak contact interaction at fixed time.** The coefficient of ε² in the
exact transition probability is the squared first-order amplitude for coupling g.
Both signs of ε and degenerate free energies are allowed.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.tendsto_scaled_transition.{u_1, u_2, u_3} {B : Type u_1}
  {F : Type u_2} {ι : Type u_3} [Fintype B] [DecidableEq B] [Fintype F] [LinearOrder F] [Fintype ι]
  (P : B → ι → ℤ) (K : F → ι → ℤ) (g : ℝ) {Ω ħ t : ℝ} [DecidableEq ι] (εB : B → ℝ) (εF : F → ℝ)
  {p q : B} {k l : F} (hΩ : 0 < Ω) (hħ : 0 < ħ) (ht : 0 ≤ t)
  (i : PhyslibQuantumMechanics.ManyParticles.Label B F) (hpq : p ≠ q) (hp : i.2 p ≠ 0)
  (hk : k ∈ i.1) (hl : l ∉ i.1) :
  have H₀ := (PhyslibColdAtoms.Mixtures.Contact.free εB εF).onSector (∑ b, i.2 b) i.1.card;
  have V := fun z =>
    (PhyslibColdAtoms.Mixtures.Contact.interaction P K z Ω).onSector (∑ b, i.2 b) i.1.card;
  have x := PhyslibColdAtoms.Mixtures.Contact.incoming i;
  have y := PhyslibColdAtoms.Mixtures.Contact.outgoing i hpq hp hk hl;
  Filter.Tendsto
    (fun ε =>
      ‖inner ℂ y ((PhyslibQuantumMechanics.Dynamics.evol ħ (H₀ + V (ε * g)) t) x)‖ ^ 2 / ε ^ 2)
    (nhdsWithin 0 {0}ᶜ)
    (nhds (‖PhyslibQuantumMechanics.Dynamics.Transitions.firstAmplitude ħ H₀ (V g) x y t‖ ^ 2))
```

Hypotheses:

- `hΩ : 0 < Ω`
- `hħ : 0 < ħ`
- `ht : 0 ≤ t`
- `hpq : p ≠ q`
- `hp : i.2 p ≠ 0`
- `hk : k ∈ i.1`
- `hl : l ∉ i.1`

## A finite box

### `PhyslibColdAtoms.Mixtures.Contact.exactChannel`

The exact probability for the transition between the pairs of modes (a,a)
and (b,b). Omit the initial channel as in the leading rate.

```lean
def PhyslibColdAtoms.Mixtures.Contact.exactChannel {d : ℕ} (P K : Fin d → Fin 3 → ℤ) (m₁ m₂ L g t : ℝ)
  (a b : Fin d) : ℝ
```

Definition:

```lean
def exactChannel {d : ℕ} (P K : Fin d → Fin 3 → ℤ) (m₁ m₂ L g t : ℝ) (a b : Fin d) : ℝ :=
  if h : a = b then 0 else
    let n : Label (Fin d) (Fin d) := ({a}, Finsupp.single a 1)
    let εB := fun j => boxEnergy m₁ L (P j)
    let εF := fun j => boxEnergy m₂ L (K j)
    let H₀ := (free εB εF).onSector (∑ j, n.2 j) n.1.card
    let V := (interaction P K g (L ^ 3)).onSector (∑ j, n.2 j) n.1.card
    let y := outgoing n h (by simp [n]) (k := a) (l := b) (by simp [n]) (by simp [n, Ne.symm h])
    ‖⟪y, evol ℏ (H₀ + V) t (incoming n)⟫_ℂ‖ ^ 2
```

### `PhyslibColdAtoms.Mixtures.Contact.exactRate`

Sum the exact transition probabilities for the available momentum transfers
in a finite Hamiltonian and divide by the observation time.

```lean
def PhyslibColdAtoms.Mixtures.Contact.exactRate (m₁ m₂ L g t : ℝ) (p i : Fin 3 → ℤ)
  (S : Finset (Fin 3 → ℤ)) : ℝ
```

Definition:

```lean
def exactRate (m₁ m₂ L g t : ℝ) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) : ℝ :=
  let e := (insert (0 : Fin 3 → ℤ) S).equivFin
  (∑ q ∈ S.attach, exactChannel (fun j => p + labelAt S j) (fun j => i - labelAt S j)
    m₁ m₂ L g t (e ⟨0, Finset.mem_insert_self ..⟩) (e ⟨q.val, Finset.mem_insert_of_mem q.property⟩)) / t
```

### `PhyslibColdAtoms.Mixtures.Contact.tendsto_exactRate`

**The leading rate is a weak-coupling coefficient of the exact rate.**
Hold the finite set of modes, the volume and the time fixed.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.tendsto_exactRate {L t : ℝ} (m₁ m₂ : ℝ) (hL : 0 < L) (g : ℝ)
  (ht : 0 < t) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) :
  Filter.Tendsto
    (fun ε => PhyslibColdAtoms.Mixtures.Contact.exactRate m₁ m₂ L (ε * g) t p i S / ε ^ 2)
    (nhdsWithin 0 {0}ᶜ) (nhds (PhyslibColdAtoms.Mixtures.Contact.finiteRate m₁ m₂ L g t p i S))
```

Hypotheses:

- `hL : 0 < L`
- `ht : 0 < t`

### `PhyslibColdAtoms.Mixtures.Contact.exactRate_mem`

**Uniform bound from unitarity.** Distinct transfers lead to orthogonal
kets. By Bessel's inequality their exact probabilities sum to at most one,
independently of the number of modes, the volume and the coupling.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.exactRate_mem {L t : ℝ} (m₁ m₂ : ℝ) (hL : 0 < L) (g : ℝ)
  (ht : 0 < t) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) :
  PhyslibColdAtoms.Mixtures.Contact.exactRate m₁ m₂ L g t p i S ∈ Set.Icc 0 (1 / t)
```

Hypotheses:

- `hL : 0 < L`
- `ht : 0 < t`

### `PhyslibColdAtoms.Mixtures.Contact.tendsto_exactRate_time`

**Time first in the exact system.** With no scaling of the probability,
the exact rate tends to zero, even if the finite transfer set grows with time.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.tendsto_exactRate_time {L : ℝ} (m₁ m₂ : ℝ) (hL : 0 < L) (g : ℝ)
  (p i : Fin 3 → ℤ) (S : ℝ → Finset (Fin 3 → ℤ)) :
  Filter.Tendsto (fun t => PhyslibColdAtoms.Mixtures.Contact.exactRate m₁ m₂ L g t p i (S t))
    Filter.atTop (nhds 0)
```

Hypotheses:

- `hL : 0 < L`

### `PhyslibColdAtoms.Mixtures.Contact.exact_collision_coefficient`

**Collision coefficient from exact finite systems.** Scale the contact
strength g by ε. Extract the coefficient of ε² at each finite cut-off and
time. Exhaust the transfers, increase the volume and finally take time to
infinity. The two incident velocities remain fixed as the box grows.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.exact_collision_coefficient {m₁ m₂ L : ℝ} (h₁ : 0 < m₁)
  (h₂ : 0 < m₂) (hL : 0 < L) (p i : Fin 3 → ℤ) (a : ℝ) :
  have g := PhyslibColdAtoms.Scattering.speciesCoupling m₁ m₂ a;
  Filter.Tendsto
    (fun t =>
      Filter.atTop.limUnder fun n =>
        (↑n * L) ^ 3 *
          Filter.atTop.limUnder fun S =>
            (nhdsWithin 0 {0}ᶜ).limUnder fun ε =>
              PhyslibColdAtoms.Mixtures.Contact.exactRate m₁ m₂ (↑n * L) (ε * g) t (n • p) (n • i)
                  S /
                ε ^ 2)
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
