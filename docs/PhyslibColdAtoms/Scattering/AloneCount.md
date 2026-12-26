# How often one atom alone has a selected momentum

Module `PhyslibColdAtoms.Scattering.AloneCount`, source [`PhyslibColdAtoms/Scattering/AloneCount.lean`](../../../PhyslibColdAtoms/Scattering/AloneCount.lean).

## Overview

An accidental coincidence joins two atoms of different pairs. These two know nothing of each other, so its chance follows from how the momenta of each atom alone are distributed. Only a few atoms of a pair have momenta near the selected
ones, and two of them rarely fit together.

The pulses move the atoms between the rungs of momentum but leave their offsets nearly alone. So the chance of an accidental coincidence can be read off before the pulses.

## Key results

* `alone₁`, `alone₂` : the part of a pair whose first, or second, atom has its offset in a given set, on any rung.
* `KeepsWindows.alone₁_le`, `KeepsWindows.alone₂_le` : **the pulses don't make these parts larger**, up to as little as we like after long flights, for all flights that keep the windows.
* `accidental` : how often the offsets of two atoms from different pairs are in a given set.
* `sum_accidental_le` : it bounds the accidental coincidences on the selected rungs.
* `KeepsWindows.accidental_le`, `eventually_accidental_le` : **the pulses don't make the accidental coincidences more**, up to as little as we like.
* `accidental_le` : they are at most the product of the two parts of one atom alone.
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

## B. The pulses keep it

### `PhyslibColdAtoms.Scattering.KeepsWindows.part_le`

The counts in a compact set of a part of the momentum, in all states together.

```lean
theorem PhyslibColdAtoms.Scattering.KeepsWindows.part_le.{u_1} {ι : Type u_1} [Fintype ι]
  {start :
    ℕ →
      ι →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  {P :
    ℕ →
      (ι →
          ↥(PhyslibColdAtoms.Scattering.Packet
              (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                PhyslibColdAtoms.Scattering.Space3))) →
        Prop}
  (keep : PhyslibColdAtoms.Scattering.KeepsWindows start P)
  {p :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3 →
      PhyslibColdAtoms.Scattering.Space3}
  {q :
    PhyslibColdAtoms.Scattering.Space3 →
      PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3}
  (cp : Continuous p) (cq : Continuous q)
  (hpq :
    ∀ (a : PhyslibColdAtoms.Scattering.Space3)
      (κ :
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3),
      inner ℝ (q a) κ = inner ℝ a (p κ))
  {k : Set PhyslibColdAtoms.Scattering.Space3} (ck : IsCompact k)
  {G :
    ι →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  {θ :
    ℕ →
      ι →
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3 →
          ℝ}
  (mθ : ∀ (n : ℕ) (j : ι), Measurable (θ n j))
  (settles :
    Filter.Tendsto
      (fun n =>
        PhyslibColdAtoms.Scattering.sizeOf₂
          (start n - fun j =>
            (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (θ n j κ))
              (G j)))
      Filter.atTop (nhds 0))
  {ε : ℝ} (hε : 0 < ε) :
  ∀ᶠ (n : ℕ) in Filter.atTop,
    ∀
      (y :
        ι →
          ↥(PhyslibColdAtoms.Scattering.Packet
              (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                PhyslibColdAtoms.Scattering.Space3))),
      P n y →
        ∑ j, PhyslibColdAtoms.Scattering.countIn (p ⁻¹' k) (y j) ≤
          ∑ j, PhyslibColdAtoms.Scattering.countIn (p ⁻¹' k) (G j) + ε
```

Hypotheses:

- `keep : PhyslibColdAtoms.Scattering.KeepsWindows start P`
- `cp : Continuous p`
- `cq : Continuous q`
- `hpq : ∀ (a : PhyslibColdAtoms.Scattering.Space3) (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), inner ℝ (q a) κ = inner ℝ a (p κ)`
- `ck : IsCompact k`
- `mθ : ∀ (n : ℕ) (j : ι), Measurable (θ n j)`
- `settles : Filter.Tendsto (fun n => PhyslibColdAtoms.Scattering.sizeOf₂ (start n - fun j => (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (θ n j κ)) (G j))) Filter.atTop (nhds 0)`
- `hε : 0 < ε`

### `PhyslibColdAtoms.Scattering.KeepsWindows.alone₁_le`

**The pulses don't make the part larger whose first atom has a given offset**, up to as little as we like.

```lean
theorem PhyslibColdAtoms.Scattering.KeepsWindows.alone₁_le.{u_1} {ι : Type u_1} [Fintype ι]
  {start :
    ℕ →
      ι →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  {P :
    ℕ →
      (ι →
          ↥(PhyslibColdAtoms.Scattering.Packet
              (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                PhyslibColdAtoms.Scattering.Space3))) →
        Prop}
  (keep : PhyslibColdAtoms.Scattering.KeepsWindows start P)
  {k : Set PhyslibColdAtoms.Scattering.Space3} (ck : IsCompact k)
  {G :
    ι →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  {θ :
    ℕ →
      ι →
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3 →
          ℝ}
  (mθ : ∀ (n : ℕ) (j : ι), Measurable (θ n j))
  (settles :
    Filter.Tendsto
      (fun n =>
        PhyslibColdAtoms.Scattering.sizeOf₂
          (start n - fun j =>
            (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (θ n j κ))
              (G j)))
      Filter.atTop (nhds 0))
  {ε : ℝ} (hε : 0 < ε) :
  ∀ᶠ (n : ℕ) in Filter.atTop,
    ∀
      (y :
        ι →
          ↥(PhyslibColdAtoms.Scattering.Packet
              (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                PhyslibColdAtoms.Scattering.Space3))),
      P n y → PhyslibColdAtoms.Scattering.alone₁ k y ≤ PhyslibColdAtoms.Scattering.alone₁ k G + ε
```

Hypotheses:

- `keep : PhyslibColdAtoms.Scattering.KeepsWindows start P`
- `ck : IsCompact k`
- `mθ : ∀ (n : ℕ) (j : ι), Measurable (θ n j)`
- `settles : Filter.Tendsto (fun n => PhyslibColdAtoms.Scattering.sizeOf₂ (start n - fun j => (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (θ n j κ)) (G j))) Filter.atTop (nhds 0)`
- `hε : 0 < ε`

### `PhyslibColdAtoms.Scattering.KeepsWindows.alone₂_le`

The same for the second atom.

```lean
theorem PhyslibColdAtoms.Scattering.KeepsWindows.alone₂_le.{u_1} {ι : Type u_1} [Fintype ι]
  {start :
    ℕ →
      ι →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  {P :
    ℕ →
      (ι →
          ↥(PhyslibColdAtoms.Scattering.Packet
              (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                PhyslibColdAtoms.Scattering.Space3))) →
        Prop}
  (keep : PhyslibColdAtoms.Scattering.KeepsWindows start P)
  {k : Set PhyslibColdAtoms.Scattering.Space3} (ck : IsCompact k)
  {G :
    ι →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  {θ :
    ℕ →
      ι →
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3 →
          ℝ}
  (mθ : ∀ (n : ℕ) (j : ι), Measurable (θ n j))
  (settles :
    Filter.Tendsto
      (fun n =>
        PhyslibColdAtoms.Scattering.sizeOf₂
          (start n - fun j =>
            (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (θ n j κ))
              (G j)))
      Filter.atTop (nhds 0))
  {ε : ℝ} (hε : 0 < ε) :
  ∀ᶠ (n : ℕ) in Filter.atTop,
    ∀
      (y :
        ι →
          ↥(PhyslibColdAtoms.Scattering.Packet
              (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                PhyslibColdAtoms.Scattering.Space3))),
      P n y → PhyslibColdAtoms.Scattering.alone₂ k y ≤ PhyslibColdAtoms.Scattering.alone₂ k G + ε
```

Hypotheses:

- `keep : PhyslibColdAtoms.Scattering.KeepsWindows start P`
- `ck : IsCompact k`
- `mθ : ∀ (n : ℕ) (j : ι), Measurable (θ n j)`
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

### `PhyslibColdAtoms.Scattering.offsets₁`

**How the offsets of the first atom are distributed**, on all rungs together and for any place of the second atom.

```lean
def PhyslibColdAtoms.Scattering.offsets₁.{u_1} {ι : Type u_1} [Fintype ι]
  (b :
    ι →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))) :
  MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3
```

Definition:

```lean
noncomputable def offsets₁ {ι : Type*} [Fintype ι] (b : ι → Packet (Both Space3 Space3)) : Measure Space3 :=
  (∑ j, (volume : Measure (Both Space3 Space3)).withDensity fun κ => ENNReal.ofReal (‖b j κ‖ ^ 2)).map fun κ => κ.fst
```

### `PhyslibColdAtoms.Scattering.offsets₂`

The same for the second atom.

```lean
def PhyslibColdAtoms.Scattering.offsets₂.{u_1} {ι : Type u_1} [Fintype ι]
  (b :
    ι →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))) :
  MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3
```

Definition:

```lean
noncomputable def offsets₂ {ι : Type*} [Fintype ι] (b : ι → Packet (Both Space3 Space3)) : Measure Space3 :=
  (∑ j, (volume : Measure (Both Space3 Space3)).withDensity fun κ => ENNReal.ofReal (‖b j κ‖ ^ 2)).map fun κ => κ.snd
```

### `PhyslibColdAtoms.Scattering.offsets₁_apply`

```lean
theorem PhyslibColdAtoms.Scattering.offsets₁_apply.{u_1} {ι : Type u_1} [Fintype ι]
  (b :
    ι →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3)))
  {K : Set PhyslibColdAtoms.Scattering.Space3} (mK : MeasurableSet K) :
  (PhyslibColdAtoms.Scattering.offsets₁ b) K =
    ENNReal.ofReal (PhyslibColdAtoms.Scattering.alone₁ K b)
```

Hypotheses:

- `mK : MeasurableSet K`

### `PhyslibColdAtoms.Scattering.offsets₂_apply`

```lean
theorem PhyslibColdAtoms.Scattering.offsets₂_apply.{u_1} {ι : Type u_1} [Fintype ι]
  (b :
    ι →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3)))
  {K : Set PhyslibColdAtoms.Scattering.Space3} (mK : MeasurableSet K) :
  (PhyslibColdAtoms.Scattering.offsets₂ b) K =
    ENNReal.ofReal (PhyslibColdAtoms.Scattering.alone₂ K b)
```

Hypotheses:

- `mK : MeasurableSet K`

### `PhyslibColdAtoms.Scattering.instIsFiniteMeasureSpace3Offsets₁`

```lean
instance PhyslibColdAtoms.Scattering.instIsFiniteMeasureSpace3Offsets₁.{u_1} {ι : Type u_1} [Fintype ι]
  (b :
    ι →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))) :
  MeasureTheory.IsFiniteMeasure (PhyslibColdAtoms.Scattering.offsets₁ b)
```

### `PhyslibColdAtoms.Scattering.instIsFiniteMeasureSpace3Offsets₂`

```lean
instance PhyslibColdAtoms.Scattering.instIsFiniteMeasureSpace3Offsets₂.{u_1} {ι : Type u_1} [Fintype ι]
  (b :
    ι →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))) :
  MeasureTheory.IsFiniteMeasure (PhyslibColdAtoms.Scattering.offsets₂ b)
```

### `PhyslibColdAtoms.Scattering.accidental`

**How often the offsets of two atoms of different pairs are in `E`**, on all rungs together. The two pairs are independent. Over the square of the size of a pair it is a chance.

```lean
def PhyslibColdAtoms.Scattering.accidental.{u_1} {ι : Type u_1} [Fintype ι]
  (b :
    ι →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3)))
  (E : Set (PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3)) : ℝ
```

Definition:

```lean
noncomputable def accidental (E : Set (Space3 × Space3)) : ℝ := (((offsets₁ b).prod (offsets₂ b)) E).toReal
```

### `PhyslibColdAtoms.Scattering.ofReal_accidental`

```lean
theorem PhyslibColdAtoms.Scattering.ofReal_accidental.{u_1} {ι : Type u_1} [Fintype ι]
  (b :
    ι →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3)))
  (E : Set (PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3)) :
  ENNReal.ofReal (PhyslibColdAtoms.Scattering.accidental b E) =
    ((PhyslibColdAtoms.Scattering.offsets₁ b).prod (PhyslibColdAtoms.Scattering.offsets₂ b)) E
```

### `PhyslibColdAtoms.Scattering.accidental_nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.accidental_nonneg.{u_1} {ι : Type u_1} [Fintype ι]
  (b :
    ι →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3)))
  (E : Set (PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3)) :
  0 ≤ PhyslibColdAtoms.Scattering.accidental b E
```

### `PhyslibColdAtoms.Scattering.accidental_le`

At most the product of the parts of one atom alone.

```lean
theorem PhyslibColdAtoms.Scattering.accidental_le.{u_1} {ι : Type u_1} [Fintype ι]
  (b :
    ι →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3)))
  {E : Set (PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3)}
  {K₁ K₂ : Set PhyslibColdAtoms.Scattering.Space3} (mK₁ : MeasurableSet K₁) (mK₂ : MeasurableSet K₂)
  (sub : E ⊆ K₁ ×ˢ K₂) :
  PhyslibColdAtoms.Scattering.accidental b E ≤
    PhyslibColdAtoms.Scattering.alone₁ K₁ b * PhyslibColdAtoms.Scattering.alone₂ K₂ b
```

Hypotheses:

- `mK₁ : MeasurableSet K₁`
- `mK₂ : MeasurableSet K₂`
- `sub : E ⊆ K₁ ×ˢ K₂`

### `PhyslibColdAtoms.Scattering.pairLaw_offsets`

The law of one atom of a pair is that of its offsets, over the size of the pair.

```lean
theorem PhyslibColdAtoms.Scattering.pairLaw_offsets {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] {r₁ : ρ₁ → ℤ}
  {r₂ : ρ₂ → ℤ}
  {b :
    (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (hb : 0 < PhyslibColdAtoms.Scattering.sizeOf₂ b) :
  MeasureTheory.Measure.map Prod.snd (PhyslibColdAtoms.Scattering.pairLaw r₁ r₂ b).fst =
      (ENNReal.ofReal (PhyslibColdAtoms.Scattering.sizeOf₂ b ^ 2))⁻¹ •
        PhyslibColdAtoms.Scattering.offsets₁ b ∧
    MeasureTheory.Measure.map Prod.snd (PhyslibColdAtoms.Scattering.pairLaw r₁ r₂ b).snd =
      (ENNReal.ofReal (PhyslibColdAtoms.Scattering.sizeOf₂ b ^ 2))⁻¹ •
        PhyslibColdAtoms.Scattering.offsets₂ b
```

Hypotheses:

- `hb : 0 < PhyslibColdAtoms.Scattering.sizeOf₂ b`

### `PhyslibColdAtoms.Scattering.sum_accidental_le`

**An accidental coincidence needs two offsets that fit together.** The four outcomes together have at most the chance for this.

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
  (mE : MeasurableSet E) :
  ∑ i,
      ∑ j,
        ((PhyslibColdAtoms.Scattering.pairLaw r₁ r₂ b).fst.prod
            (PhyslibColdAtoms.Scattering.pairLaw r₁ r₂ b).snd)
          (PhyslibColdAtoms.Scattering.rungSet E i j) ≤
    ENNReal.ofReal
      (PhyslibColdAtoms.Scattering.accidental b E / (PhyslibColdAtoms.Scattering.sizeOf₂ b ^ 2) ^ 2)
```

Hypotheses:

- `hb : 0 < PhyslibColdAtoms.Scattering.sizeOf₂ b`
- `mE : MeasurableSet E`

## D. The pulses don't make them more

### `PhyslibColdAtoms.Scattering.exists_compact_boxes`

**A compact set under finitely many compact boxes** that hold only a little more, for two independent measures.

```lean
theorem PhyslibColdAtoms.Scattering.exists_compact_boxes {S₁ S₂ : Type} [MetricSpace S₁] [ProperSpace S₁]
  [SecondCountableTopology S₁] [MeasurableSpace S₁] [BorelSpace S₁] [MetricSpace S₂]
  [ProperSpace S₂] [SecondCountableTopology S₂] [MeasurableSpace S₂] [BorelSpace S₂]
  (m₁ : MeasureTheory.Measure S₁) (m₂ : MeasureTheory.Measure S₂) [MeasureTheory.IsFiniteMeasure m₁]
  [MeasureTheory.IsFiniteMeasure m₂] {k : Set (S₁ × S₂)} (ck : IsCompact k) {ε : ENNReal}
  (hε : ε ≠ 0) :
  ∃ ι x K₁ K₂,
    (∀ (c : ι), IsCompact (K₁ c) ∧ IsCompact (K₂ c)) ∧
      k ⊆ ⋃ c, K₁ c ×ˢ K₂ c ∧ ∑ c, m₁ (K₁ c) * m₂ (K₂ c) ≤ (m₁.prod m₂) k + ε
```

Hypotheses:

- `[ProperSpace S₁]`
- `[SecondCountableTopology S₁]`
- `[BorelSpace S₁]`
- `[ProperSpace S₂]`
- `[SecondCountableTopology S₂]`
- `[BorelSpace S₂]`
- `[MeasureTheory.IsFiniteMeasure m₁]`
- `[MeasureTheory.IsFiniteMeasure m₂]`
- `ck : IsCompact k`
- `hε : ε ≠ 0`

### `PhyslibColdAtoms.Scattering.KeepsWindows.accidental_le`

**The pulses don't make the accidental coincidences more**, up to as little as we like after long flights.

```lean
theorem PhyslibColdAtoms.Scattering.KeepsWindows.accidental_le.{u_1} {ι : Type u_1} [Fintype ι]
  {start :
    ℕ →
      ι →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  {P :
    ℕ →
      (ι →
          ↥(PhyslibColdAtoms.Scattering.Packet
              (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                PhyslibColdAtoms.Scattering.Space3))) →
        Prop}
  (keep : PhyslibColdAtoms.Scattering.KeepsWindows start P)
  {k : Set (PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3)}
  (ck : IsCompact k)
  {G :
    ι →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  {θ :
    ℕ →
      ι →
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3 →
          ℝ}
  (mθ : ∀ (n : ℕ) (j : ι), Measurable (θ n j))
  (settles :
    Filter.Tendsto
      (fun n =>
        PhyslibColdAtoms.Scattering.sizeOf₂
          (start n - fun j =>
            (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (θ n j κ))
              (G j)))
      Filter.atTop (nhds 0))
  {ε : ℝ} (hε : 0 < ε) :
  ∀ᶠ (n : ℕ) in Filter.atTop,
    ∀
      (y :
        ι →
          ↥(PhyslibColdAtoms.Scattering.Packet
              (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                PhyslibColdAtoms.Scattering.Space3))),
      P n y →
        PhyslibColdAtoms.Scattering.accidental y k ≤ PhyslibColdAtoms.Scattering.accidental G k + ε
```

Hypotheses:

- `keep : PhyslibColdAtoms.Scattering.KeepsWindows start P`
- `ck : IsCompact k`
- `mθ : ∀ (n : ℕ) (j : ι), Measurable (θ n j)`
- `settles : Filter.Tendsto (fun n => PhyslibColdAtoms.Scattering.sizeOf₂ (start n - fun j => (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (θ n j κ)) (G j))) Filter.atTop (nhds 0)`
- `hε : 0 < ε`

### `PhyslibColdAtoms.Scattering.eventually_accidental_le`

The same for all wanders of the laser phases at once.

```lean
theorem PhyslibColdAtoms.Scattering.eventually_accidental_le {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  [DecidableEq ρ₁] [DecidableEq ρ₂] {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {r₁ : ρ₁ → ℤ}
  {r₂ : ρ₂ → ℤ} {B X K σ ρ₀ ρ' : ℝ} (c₁ : A₁.Careful r₁ B X K) (c₂ : A₂.Careful r₂ B X K)
  (u : PhyslibColdAtoms.Scattering.UniformBeams A₁ A₂) (T0 : 0 ≤ σ) (R0 : ρ₀ ≤ ρ')
  {k : Set (PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3)}
  (ck : IsCompact k)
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
          PhyslibColdAtoms.Scattering.accidental (b ρ') k ≤
            PhyslibColdAtoms.Scattering.accidental G k + ε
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

### `PhyslibColdAtoms.Scattering.isCompact_bothIn`

```lean
theorem PhyslibColdAtoms.Scattering.isCompact_bothIn
  {k : Set (PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3)}
  (ck : IsCompact k) : IsCompact (PhyslibColdAtoms.Scattering.bothIn k)
```

Hypotheses:

- `ck : IsCompact k`

## E. The start of the whole pair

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
