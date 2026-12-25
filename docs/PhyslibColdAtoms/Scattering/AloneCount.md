# How often one atom alone has a selected momentum

Module `PhyslibColdAtoms.Scattering.AloneCount`, source [`PhyslibColdAtoms/Scattering/AloneCount.lean`](../../../PhyslibColdAtoms/Scattering/AloneCount.lean).

## Overview

An accidental coincidence joins two atoms of different pairs. These two know nothing of each other, so the chance of an accidental coincidence is at most the chance that the first atom alone has a momentum near the selected ones, times
the same chance for the second. Only a few atoms of a pair have such momenta, and this product is small.

The pulses move the atoms between the rungs of momentum but leave their offsets nearly alone. So both chances can be read off before the pulses.

## Key results

* `alone₁`, `alone₂` : the part of a pair whose first, or second, atom has its offset in a given set, on any rung.
* `eventually_alone₁_le`, `eventually_alone₂_le` : **the pulses don't make these parts larger**, up to as little as we like after long flights, for all wanders of the laser phases at once.
* `sum_accidental_le` : **the chance of an accidental coincidence is at most the product of the two chances.**
* `exists_whole_phases` : the whole pair settles to fixed momenta, up to phases, when its selected part and its rest do.

## A. One atom of the pair

### `PhyslibColdAtoms.Scattering.alone₁`

**The part of a pair whose first atom has its offset in `K`**, on any rung and wherever the second atom is. Over the size of the pair it is the chance to find the first atom there.

```lean
def PhyslibColdAtoms.Scattering.alone₁.{u_1} {ι : Type u_1} [Fintype ι]
  (K : Set PhyslibColdAtoms.Scattering.Space3)
  (b :
    ι →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))) :
  ℝ
```

Definition:

```lean
noncomputable def alone₁ {ι : Type*} [Fintype ι] (K : Set Space3) (b : ι → Packet (Both Space3 Space3)) : ℝ := ∑ j, countIn ((fun κ : Both Space3 Space3 => κ.fst) ⁻¹' K) (b j)
```

### `PhyslibColdAtoms.Scattering.alone₂`

The same for the second atom.

```lean
def PhyslibColdAtoms.Scattering.alone₂.{u_1} {ι : Type u_1} [Fintype ι]
  (K : Set PhyslibColdAtoms.Scattering.Space3)
  (b :
    ι →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))) :
  ℝ
```

Definition:

```lean
noncomputable def alone₂ {ι : Type*} [Fintype ι] (K : Set Space3) (b : ι → Packet (Both Space3 Space3)) : ℝ := ∑ j, countIn ((fun κ : Both Space3 Space3 => κ.snd) ⁻¹' K) (b j)
```

### `PhyslibColdAtoms.Scattering.alone₁_nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.alone₁_nonneg.{u_1} {ι : Type u_1} [Fintype ι]
  (K : Set PhyslibColdAtoms.Scattering.Space3)
  (b :
    ι →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))) :
  0 ≤ PhyslibColdAtoms.Scattering.alone₁ K b
```

### `PhyslibColdAtoms.Scattering.alone₂_nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.alone₂_nonneg.{u_1} {ι : Type u_1} [Fintype ι]
  (K : Set PhyslibColdAtoms.Scattering.Space3)
  (b :
    ι →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))) :
  0 ≤ PhyslibColdAtoms.Scattering.alone₂ K b
```

### `PhyslibColdAtoms.Scattering.sum_counts_le_alone`

The selected counts are part of both.

```lean
theorem PhyslibColdAtoms.Scattering.sum_counts_le_alone {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  {E : Set (PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3)}
  {K₁ K₂ : Set PhyslibColdAtoms.Scattering.Space3} (sub : E ⊆ K₁ ×ˢ K₂)
  (b :
    (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))) :
  ∑ i,
        PhyslibColdAtoms.Scattering.countIn (PhyslibColdAtoms.Scattering.bothIn E)
          (b (PhyslibColdAtoms.Scattering.rung₂ i)) ≤
      PhyslibColdAtoms.Scattering.alone₁ K₁ b ∧
    ∑ i,
        PhyslibColdAtoms.Scattering.countIn (PhyslibColdAtoms.Scattering.bothIn E)
          (b (PhyslibColdAtoms.Scattering.rung₂ i)) ≤
      PhyslibColdAtoms.Scattering.alone₂ K₂ b
```

Hypotheses:

- `sub : E ⊆ K₁ ×ˢ K₂`

## B. The pulses keep it

### `PhyslibColdAtoms.Scattering.abs_sizeOf₂_sq_sub_le`

What an error in the amplitudes changes in the size of a part of them.

```lean
theorem PhyslibColdAtoms.Scattering.abs_sizeOf₂_sq_sub_le.{u_1, u_2} {S : Type u_1} {ι : Type u_2}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S]
  [BorelSpace S] [Fintype ι]
  (P : ↥(PhyslibColdAtoms.Scattering.Packet S) →L[ℂ] ↥(PhyslibColdAtoms.Scattering.Packet S))
  (hP : ∀ (g : ↥(PhyslibColdAtoms.Scattering.Packet S)), ‖P g‖ ≤ ‖g‖)
  (x y : ι → ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  |(PhyslibColdAtoms.Scattering.sizeOf₂ fun j => P (x j)) ^ 2 -
        (PhyslibColdAtoms.Scattering.sizeOf₂ fun j => P (y j)) ^ 2| ≤
    PhyslibColdAtoms.Scattering.sizeOf₂ (x - y) *
      (2 * PhyslibColdAtoms.Scattering.sizeOf₂ y + PhyslibColdAtoms.Scattering.sizeOf₂ (x - y))
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hP : ∀ (g : ↥(PhyslibColdAtoms.Scattering.Packet S)), ‖P g‖ ≤ ‖g‖`

### `PhyslibColdAtoms.Scattering.abs_countIn_sum_sub_le`

The counts in a set, with an error in the amplitudes of the whole.

```lean
theorem PhyslibColdAtoms.Scattering.abs_countIn_sum_sub_le.{u_1} {ι : Type u_1} [Fintype ι]
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (mD : MeasurableSet D)
  (x y :
    ι →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))) :
  |∑ j, PhyslibColdAtoms.Scattering.countIn D (x j) -
        ∑ j, PhyslibColdAtoms.Scattering.countIn D (y j)| ≤
    PhyslibColdAtoms.Scattering.sizeOf₂ (x - y) *
      (2 * PhyslibColdAtoms.Scattering.sizeOf₂ y + PhyslibColdAtoms.Scattering.sizeOf₂ (x - y))
```

Hypotheses:

- `mD : MeasurableSet D`

### `PhyslibColdAtoms.Scattering.countIn_phase`

Phases don't change the counts.

```lean
theorem PhyslibColdAtoms.Scattering.countIn_phase
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  {θ :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3 →
      ℝ}
  (mθ : Measurable θ)
  (f :
    ↥(PhyslibColdAtoms.Scattering.Packet
        (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3))) :
  PhyslibColdAtoms.Scattering.countIn D
      ((PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (θ κ)) f) =
    PhyslibColdAtoms.Scattering.countIn D f
```

Hypotheses:

- `mθ : Measurable θ`

### `PhyslibColdAtoms.Scattering.eventually_part_le`

The counts in a compact set of a part of the momentum, on all rungs together.

```lean
theorem PhyslibColdAtoms.Scattering.eventually_part_le {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  [DecidableEq ρ₁] [DecidableEq ρ₂] {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {r₁ : ρ₁ → ℤ}
  {r₂ : ρ₂ → ℤ} {B X K σ ρ₀ ρ' : ℝ}
  {p :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3 →
      PhyslibColdAtoms.Scattering.Space3}
  {q :
    PhyslibColdAtoms.Scattering.Space3 →
      PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3}
  (c₁ : A₁.Careful r₁ B X K) (c₂ : A₂.Careful r₂ B X K)
  (u : PhyslibColdAtoms.Scattering.UniformBeams A₁ A₂) (T0 : 0 ≤ σ) (R0 : ρ₀ ≤ ρ')
  (cp : Continuous p) (cq : Continuous q)
  (hpq :
    ∀ (a : PhyslibColdAtoms.Scattering.Space3)
      (κ :
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3),
      inner ℝ (q a) κ = inner ℝ a (p κ))
  {k : Set PhyslibColdAtoms.Scattering.Space3} (ck : IsCompact k)
  {G :
    (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  {t : ℕ → ℝ} (ht : Filter.Tendsto t Filter.atTop Filter.atTop)
  {start :
    ℕ →
      (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  {θ :
    ℕ →
      (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3 →
          ℝ}
  (mθ : ∀ (n : ℕ) (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), Measurable (θ n j))
  (settles :
    Filter.Tendsto
      (fun n =>
        PhyslibColdAtoms.Scattering.sizeOf₂
          (start n - fun j =>
            (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (θ n j κ))
              (G j)))
      Filter.atTop (nhds 0))
  (φ₁ φ₂ : ℝ) {ε : ℝ} (hε : 0 < ε) :
  ∀ᶠ (n : ℕ) in Filter.atTop,
    ∀ {W : PhyslibColdAtoms.Scattering.Wander}
      {a b :
        ℝ →
          (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
            ↥(PhyslibColdAtoms.Scattering.Packet
                (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                  PhyslibColdAtoms.Scattering.Space3))},
      PhyslibColdAtoms.Scattering.SweptFlight A₁ A₂ r₁ r₂ W (t n) σ ρ₀ ρ' φ₁ φ₂ a b →
        a 0 = start n →
          ∑ j, PhyslibColdAtoms.Scattering.countIn (p ⁻¹' k) (b ρ' j) ≤
            ∑ j, PhyslibColdAtoms.Scattering.countIn (p ⁻¹' k) (start n j) + ε
```

Hypotheses:

- `c₁ : A₁.Careful r₁ B X K`
- `c₂ : A₂.Careful r₂ B X K`
- `u : PhyslibColdAtoms.Scattering.UniformBeams A₁ A₂`
- `T0 : 0 ≤ σ`
- `R0 : ρ₀ ≤ ρ'`
- `cp : Continuous p`
- `cq : Continuous q`
- `hpq : ∀ (a : PhyslibColdAtoms.Scattering.Space3) (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), inner ℝ (q a) κ = inner ℝ a (p κ)`
- `ck : IsCompact k`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `mθ : ∀ (n : ℕ) (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), Measurable (θ n j)`
- `settles : Filter.Tendsto (fun n => PhyslibColdAtoms.Scattering.sizeOf₂ (start n - fun j => (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (θ n j κ)) (G j))) Filter.atTop (nhds 0)`
- `hε : 0 < ε`

### `PhyslibColdAtoms.Scattering.eventually_alone₁_le`

**The pulses don't make the part larger whose first atom has a given offset**, up to as little as we like.

```lean
theorem PhyslibColdAtoms.Scattering.eventually_alone₁_le {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  [DecidableEq ρ₁] [DecidableEq ρ₂] {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {r₁ : ρ₁ → ℤ}
  {r₂ : ρ₂ → ℤ} {B X K σ ρ₀ ρ' : ℝ} (c₁ : A₁.Careful r₁ B X K) (c₂ : A₂.Careful r₂ B X K)
  (u : PhyslibColdAtoms.Scattering.UniformBeams A₁ A₂) (T0 : 0 ≤ σ) (R0 : ρ₀ ≤ ρ')
  {k : Set PhyslibColdAtoms.Scattering.Space3} (ck : IsCompact k)
  {G :
    (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  {t : ℕ → ℝ} (ht : Filter.Tendsto t Filter.atTop Filter.atTop)
  {start :
    ℕ →
      (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  {θ :
    ℕ →
      (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3 →
          ℝ}
  (mθ : ∀ (n : ℕ) (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), Measurable (θ n j))
  (settles :
    Filter.Tendsto
      (fun n =>
        PhyslibColdAtoms.Scattering.sizeOf₂
          (start n - fun j =>
            (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (θ n j κ))
              (G j)))
      Filter.atTop (nhds 0))
  (φ₁ φ₂ : ℝ) {ε : ℝ} (hε : 0 < ε) :
  ∀ᶠ (n : ℕ) in Filter.atTop,
    ∀ {W : PhyslibColdAtoms.Scattering.Wander}
      {a b :
        ℝ →
          (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
            ↥(PhyslibColdAtoms.Scattering.Packet
                (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                  PhyslibColdAtoms.Scattering.Space3))},
      PhyslibColdAtoms.Scattering.SweptFlight A₁ A₂ r₁ r₂ W (t n) σ ρ₀ ρ' φ₁ φ₂ a b →
        a 0 = start n →
          PhyslibColdAtoms.Scattering.alone₁ k (b ρ') ≤
            PhyslibColdAtoms.Scattering.alone₁ k (start n) + ε
```

Hypotheses:

- `c₁ : A₁.Careful r₁ B X K`
- `c₂ : A₂.Careful r₂ B X K`
- `u : PhyslibColdAtoms.Scattering.UniformBeams A₁ A₂`
- `T0 : 0 ≤ σ`
- `R0 : ρ₀ ≤ ρ'`
- `ck : IsCompact k`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `mθ : ∀ (n : ℕ) (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), Measurable (θ n j)`
- `settles : Filter.Tendsto (fun n => PhyslibColdAtoms.Scattering.sizeOf₂ (start n - fun j => (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (θ n j κ)) (G j))) Filter.atTop (nhds 0)`
- `hε : 0 < ε`

### `PhyslibColdAtoms.Scattering.eventually_alone₂_le`

The same for the second atom.

```lean
theorem PhyslibColdAtoms.Scattering.eventually_alone₂_le {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  [DecidableEq ρ₁] [DecidableEq ρ₂] {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {r₁ : ρ₁ → ℤ}
  {r₂ : ρ₂ → ℤ} {B X K σ ρ₀ ρ' : ℝ} (c₁ : A₁.Careful r₁ B X K) (c₂ : A₂.Careful r₂ B X K)
  (u : PhyslibColdAtoms.Scattering.UniformBeams A₁ A₂) (T0 : 0 ≤ σ) (R0 : ρ₀ ≤ ρ')
  {k : Set PhyslibColdAtoms.Scattering.Space3} (ck : IsCompact k)
  {G :
    (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  {t : ℕ → ℝ} (ht : Filter.Tendsto t Filter.atTop Filter.atTop)
  {start :
    ℕ →
      (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  {θ :
    ℕ →
      (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3 →
          ℝ}
  (mθ : ∀ (n : ℕ) (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), Measurable (θ n j))
  (settles :
    Filter.Tendsto
      (fun n =>
        PhyslibColdAtoms.Scattering.sizeOf₂
          (start n - fun j =>
            (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (θ n j κ))
              (G j)))
      Filter.atTop (nhds 0))
  (φ₁ φ₂ : ℝ) {ε : ℝ} (hε : 0 < ε) :
  ∀ᶠ (n : ℕ) in Filter.atTop,
    ∀ {W : PhyslibColdAtoms.Scattering.Wander}
      {a b :
        ℝ →
          (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
            ↥(PhyslibColdAtoms.Scattering.Packet
                (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                  PhyslibColdAtoms.Scattering.Space3))},
      PhyslibColdAtoms.Scattering.SweptFlight A₁ A₂ r₁ r₂ W (t n) σ ρ₀ ρ' φ₁ φ₂ a b →
        a 0 = start n →
          PhyslibColdAtoms.Scattering.alone₂ k (b ρ') ≤
            PhyslibColdAtoms.Scattering.alone₂ k (start n) + ε
```

Hypotheses:

- `c₁ : A₁.Careful r₁ B X K`
- `c₂ : A₂.Careful r₂ B X K`
- `u : PhyslibColdAtoms.Scattering.UniformBeams A₁ A₂`
- `T0 : 0 ≤ σ`
- `R0 : ρ₀ ≤ ρ'`
- `ck : IsCompact k`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `mθ : ∀ (n : ℕ) (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), Measurable (θ n j)`
- `settles : Filter.Tendsto (fun n => PhyslibColdAtoms.Scattering.sizeOf₂ (start n - fun j => (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (θ n j κ)) (G j))) Filter.atTop (nhds 0)`
- `hε : 0 < ε`

## C. Accidental coincidences

### `PhyslibColdAtoms.Scattering.pairLaw_preimage`

```lean
theorem PhyslibColdAtoms.Scattering.pairLaw_preimage {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] {r₁ : ρ₁ → ℤ}
  {r₂ : ρ₂ → ℤ}
  {b :
    (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (hb : 0 < PhyslibColdAtoms.Scattering.sizeOf₂ b)
  {A : Set ((ℤ × PhyslibColdAtoms.Scattering.Space3) × ℤ × PhyslibColdAtoms.Scattering.Space3)}
  (mA : MeasurableSet A)
  {C :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (mC : MeasurableSet C)
  (h : ∀ (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), PhyslibColdAtoms.Scattering.place₂ r₁ r₂ j ⁻¹' A = C) :
  (PhyslibColdAtoms.Scattering.pairLaw r₁ r₂ b) A =
    ENNReal.ofReal
      ((∑ j, PhyslibColdAtoms.Scattering.countIn C (b j)) /
        PhyslibColdAtoms.Scattering.sizeOf₂ b ^ 2)
```

Hypotheses:

- `hb : 0 < PhyslibColdAtoms.Scattering.sizeOf₂ b`
- `mA : MeasurableSet A`
- `mC : MeasurableSet C`
- `h : ∀ (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), PhyslibColdAtoms.Scattering.place₂ r₁ r₂ j ⁻¹' A = C`

### `PhyslibColdAtoms.Scattering.pairLaw_fst`

The chance to find the first atom with its offset in `K`.

```lean
theorem PhyslibColdAtoms.Scattering.pairLaw_fst {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] {r₁ : ρ₁ → ℤ}
  {r₂ : ρ₂ → ℤ}
  {b :
    (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (hb : 0 < PhyslibColdAtoms.Scattering.sizeOf₂ b) {K : Set PhyslibColdAtoms.Scattering.Space3}
  (mK : MeasurableSet K) :
  (PhyslibColdAtoms.Scattering.pairLaw r₁ r₂ b).fst {y | y.2 ∈ K} =
    ENNReal.ofReal
      (PhyslibColdAtoms.Scattering.alone₁ K b / PhyslibColdAtoms.Scattering.sizeOf₂ b ^ 2)
```

Hypotheses:

- `hb : 0 < PhyslibColdAtoms.Scattering.sizeOf₂ b`
- `mK : MeasurableSet K`

### `PhyslibColdAtoms.Scattering.pairLaw_snd`

The chance to find the second atom with its offset in `K`.

```lean
theorem PhyslibColdAtoms.Scattering.pairLaw_snd {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] {r₁ : ρ₁ → ℤ}
  {r₂ : ρ₂ → ℤ}
  {b :
    (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (hb : 0 < PhyslibColdAtoms.Scattering.sizeOf₂ b) {K : Set PhyslibColdAtoms.Scattering.Space3}
  (mK : MeasurableSet K) :
  (PhyslibColdAtoms.Scattering.pairLaw r₁ r₂ b).snd {y | y.2 ∈ K} =
    ENNReal.ofReal
      (PhyslibColdAtoms.Scattering.alone₂ K b / PhyslibColdAtoms.Scattering.sizeOf₂ b ^ 2)
```

Hypotheses:

- `hb : 0 < PhyslibColdAtoms.Scattering.sizeOf₂ b`
- `mK : MeasurableSet K`

### `PhyslibColdAtoms.Scattering.sum_accidental_le`

**An accidental coincidence needs two atoms that both have a selected offset by themselves**, and they are independent. The four outcomes together have at most the product of the two chances.

```lean
theorem PhyslibColdAtoms.Scattering.sum_accidental_le {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] {r₁ : ρ₁ → ℤ}
  {r₂ : ρ₂ → ℤ}
  {b :
    (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (hb : 0 < PhyslibColdAtoms.Scattering.sizeOf₂ b)
  {E : Set (PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3)}
  {K₁ K₂ : Set PhyslibColdAtoms.Scattering.Space3} (mK₁ : MeasurableSet K₁) (mK₂ : MeasurableSet K₂)
  (sub : E ⊆ K₁ ×ˢ K₂) :
  ∑ i,
      ∑ j,
        ((PhyslibColdAtoms.Scattering.pairLaw r₁ r₂ b).fst.prod
            (PhyslibColdAtoms.Scattering.pairLaw r₁ r₂ b).snd)
          (PhyslibColdAtoms.Scattering.rungSet E i j) ≤
    ENNReal.ofReal
      (PhyslibColdAtoms.Scattering.alone₁ K₁ b / PhyslibColdAtoms.Scattering.sizeOf₂ b ^ 2 *
        (PhyslibColdAtoms.Scattering.alone₂ K₂ b / PhyslibColdAtoms.Scattering.sizeOf₂ b ^ 2))
```

Hypotheses:

- `hb : 0 < PhyslibColdAtoms.Scattering.sizeOf₂ b`
- `mK₁ : MeasurableSet K₁`
- `mK₂ : MeasurableSet K₂`
- `sub : E ⊆ K₁ ×ˢ K₂`

## D. The start of the whole pair

### `PhyslibColdAtoms.Scattering.exists_whole_phases`

**The whole pair settles** to the selected part `f` and the rest `R`, up to phases. The selected part has its offsets in `D`, the rest outside.

```lean
theorem PhyslibColdAtoms.Scattering.exists_whole_phases {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom}
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (mD : MeasurableSet D)
  {f :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (hf :
    ∀ (i : Fin 2 × Fin 2),
      ∀ᵐ (κ :
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3),
        κ ∉ D → ↑↑(f i) κ = 0)
  {R :
    (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (hR :
    ∀ (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)),
      ∀ᵐ (κ :
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3),
        κ ∈ D → ↑↑(R j) κ = 0)
  {t : ℕ → ℝ}
  {ψ :
    ℕ →
      Fin 2 × Fin 2 →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (hψ :
    Filter.Tendsto (fun n => ‖ψ n - PhyslibColdAtoms.Scattering.freeStart A₁ A₂ (t n) f‖)
      Filter.atTop (nhds 0))
  {rest :
    ℕ →
      (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  {θ :
    ℕ →
      (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3 →
          ℝ}
  (mθ : ∀ (n : ℕ) (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), Measurable (θ n j))
  (hθ :
    Filter.Tendsto
      (fun n =>
        PhyslibColdAtoms.Scattering.sizeOf₂
          (rest n - fun j =>
            (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (θ n j κ))
              (R j)))
      Filter.atTop (nhds 0)) :
  ∃ θ',
    (∀ (n : ℕ) (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), Measurable (θ' n j)) ∧
      Filter.Tendsto
        (fun n =>
          PhyslibColdAtoms.Scattering.sizeOf₂
            (PhyslibColdAtoms.Scattering.extend (ψ n) + rest n - fun j =>
              (PhyslibColdAtoms.Scattering.mult fun κ =>
                  PhyslibQuantumMechanics.Bragg.ph (θ' n j κ))
                ((PhyslibColdAtoms.Scattering.extend f + R) j)))
        Filter.atTop (nhds 0)
```

Hypotheses:

- `mD : MeasurableSet D`
- `hf : ∀ (i : Fin 2 × Fin 2), ∀ᵐ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), κ ∉ D → ↑↑(f i) κ = 0`
- `hR : ∀ (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), ∀ᵐ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), κ ∈ D → ↑↑(R j) κ = 0`
- `hψ : Filter.Tendsto (fun n => ‖ψ n - PhyslibColdAtoms.Scattering.freeStart A₁ A₂ (t n) f‖) Filter.atTop (nhds 0)`
- `mθ : ∀ (n : ℕ) (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), Measurable (θ n j)`
- `hθ : Filter.Tendsto (fun n => PhyslibColdAtoms.Scattering.sizeOf₂ (rest n - fun j => (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (θ n j κ)) (R j))) Filter.atTop (nhds 0)`
