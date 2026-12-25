# What the other rungs cost a pair after both pulses

Module `PhyslibColdAtoms.Scattering.LadderCounts`, source [`PhyslibColdAtoms/Scattering/LadderCounts.lean`](../../../PhyslibColdAtoms/Scattering/LadderCounts.lean).

## Overview

The mirror pulse sends some atoms astray, and the splitting pulse, a long flight later, sends some more astray and acts on the first ones. This file compares the pair on its ladders with the pair in `AtomPlaces`,
whose pulses reach only two states. The quiet lasers of `LadderBeam` are the step between them: their two states are exactly those of `AtomPlaces`.

## Key results

* `FlyingAtom.Careful` : pulses that are gentle against the recoil frequency. `X` bounds the amplitude that one pulse sends astray, and `K` the largest strength times the duration.
* `eventually_quiet_le` : how many atoms quiet lasers send to each pair of rungs, at all times of both pulses.
* `eventually_ladder_close` : **the amplitudes in the two states change by at most `544 K X` times their size**, long after the collision and for any number of rungs.
* `exists_ladderFlight`, `LadderFlight.unique` : every start has exactly one flight.

## Hypotheses

Atoms with a Doppler shift of at most the recoil frequency, and pairs that start in the two states of each atom. The number `544` is far from the best.

### `PhyslibColdAtoms.Scattering.FlyingAtom.Careful`

**Pulses that are gentle against the recoil frequency.** `B` is the largest strength of the beams, `X` bounds the amplitude that goes astray in one pulse, and `K` the
largest strength of a pulse times its duration.

```lean
structure PhyslibColdAtoms.Scattering.FlyingAtom.Careful.{u_1} {ρ₁ : Type u_1}
  (A : PhyslibColdAtoms.Scattering.FlyingAtom) (rung : ρ₁ → ℤ) (B X K : ℝ) : Prop
```

Definition:

```lean
structure FlyingAtom.Careful (A : FlyingAtom) (rung : ρ₁ → ℤ) (B X K : ℝ) : Prop where
  inj : Function.Injective rung
  ne : ∀ q, rung q ≠ 0 ∧ rung q ≠ 1
  mirror_le : ∀ κ, A.mirrorBeam.strength κ ≤ B
  split_le : ∀ κ, A.splitBeam.strength κ ≤ B
  mirror : ∃ m m', Gentle A.mirror m m' ∧ spill A.mirror B A.recoil m m' ≤ X ∧ B * (m * A.mirror.duration) ≤ K
  split : ∃ m m', Gentle A.split m m' ∧ spill A.split B A.recoil m m' ≤ X ∧ B * (m * A.split.duration) ≤ K
```

### `PhyslibColdAtoms.Scattering.Gentle.nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.Gentle.nonneg {P : PhyslibQuantumMechanics.Bragg.PulseShape} {m m' : ℝ}
  (h : PhyslibColdAtoms.Scattering.Gentle P m m') : 0 ≤ m
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Gentle P m m'`

### `PhyslibColdAtoms.Scattering.switched_quiet`

```lean
theorem PhyslibColdAtoms.Scattering.switched_quiet.{u_1, u_3} {ρ₁ : Type u_1} {S : Type u_3}
  {L : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ₁) S}
  (h : PhyslibColdAtoms.Scattering.Lasers.Switched fun s i j => L.strength i j s) :
  PhyslibColdAtoms.Scattering.Lasers.Switched fun s i j => L.quiet.strength i j s
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Lasers.Switched fun s i j => L.strength i j s`

### `PhyslibColdAtoms.Scattering.quiet_diagonal`

```lean
theorem PhyslibColdAtoms.Scattering.quiet_diagonal.{u_1, u_3} {ρ₁ : Type u_1} {S : Type u_3}
  (energy : Fin 2 ⊕ ρ₁ → S → ℝ) (rung : ρ₁ → ℤ) (P : PhyslibQuantumMechanics.Bragg.PulseShape)
  (s₀ : ℝ) (g : S → ℝ) (φ : ℝ) (i : Fin 2 ⊕ ρ₁) (s : ℝ) :
  (PhyslibColdAtoms.Scattering.ladder energy rung P s₀ g φ).quiet.strength i i s = 0
```

### `PhyslibColdAtoms.Scattering.one_mul_one`

```lean
theorem PhyslibColdAtoms.Scattering.one_mul_one.{u_3, u_4} {α : Type u_3} {β : Type u_4} [DecidableEq α]
  [DecidableEq β] (x y : α × β) : 1 x.1 y.1 * 1 x.2 y.2 = 1 x y
```

### `PhyslibColdAtoms.Scattering.extend_off`

```lean
theorem PhyslibColdAtoms.Scattering.extend_off.{u_1, u_2} {ρ₁ : Type u_1} {ρ₂ : Type u_2}
  {f :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (hf :
    ∀ (i : Fin 2 × Fin 2),
      ∀ᵐ (κ :
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3),
        κ ∉ D → ↑↑(f i) κ = 0)
  (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) :
  ∀ᵐ (κ :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
      PhyslibColdAtoms.Scattering.Space3),
    κ ∉ D → ↑↑(PhyslibColdAtoms.Scattering.extend f j) κ = 0
```

Hypotheses:

- `hf : ∀ (i : Fin 2 × Fin 2), ∀ᵐ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), κ ∉ D → ↑↑(f i) κ = 0`

### `PhyslibColdAtoms.Scattering.entry₂`

The bounds for the entries of the matrix of a pair.

```lean
def PhyslibColdAtoms.Scattering.entry₂.{u_1, u_2} {ρ₁ : Type u_1} {ρ₂ : Type u_2} [DecidableEq ρ₁]
  [DecidableEq ρ₂] (r₁ : ρ₁ → ℤ) (r₂ : ρ₂ → ℤ) (X : ℝ) (i j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) : ℝ
```

Definition:

```lean
def entry₂ (r₁ : ρ₁ → ℤ) (r₂ : ρ₂ → ℤ) (X : ℝ) (i j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) : ℝ := entry r₁ X i.1 j.1 * entry r₂ X i.2 j.2
```

### `PhyslibColdAtoms.Scattering.sum_entry₂`

```lean
theorem PhyslibColdAtoms.Scattering.sum_entry₂.{u_1, u_2} {ρ₁ : Type u_1} {ρ₂ : Type u_2} [Fintype ρ₁]
  [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂] {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {X : ℝ}
  (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) (i : Fin 2 × Fin 2) :
  ∑ k,
      PhyslibColdAtoms.Scattering.entry₂ r₁ r₂ X j k *
        PhyslibColdAtoms.Scattering.entry₂ r₁ r₂ X k (PhyslibColdAtoms.Scattering.rung₂ i) =
    PhyslibColdAtoms.Scattering.secondWeight r₁ X j.1 *
      PhyslibColdAtoms.Scattering.secondWeight r₂ X j.2
```

### `PhyslibColdAtoms.Scattering.norm_first_le`

The size of the parts of a pair after one pulse.

```lean
theorem PhyslibColdAtoms.Scattering.norm_first_le.{u_1, u_2, u_3} {ρ₁ : Type u_1} {ρ₂ : Type u_2}
  [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂] {S : Type u_3} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {r₁ : ρ₁ → ℤ}
  {r₂ : ρ₂ → ℤ} {X : ℝ} {D : Set S} {f : Fin 2 × Fin 2 → ↥(PhyslibColdAtoms.Scattering.Packet S)}
  (X0 : 0 ≤ X)
  {W :
    (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
      S → Matrix ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ℂ}
  (tW :
    ∀ (c i j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), PhyslibColdAtoms.Scattering.Tame fun κ => W c κ i j)
  (hW :
    ∀ (c : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)),
      ∀ κ ∈ D,
        ∀ (i j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)),
          ‖W c κ i j‖ ≤ PhyslibColdAtoms.Scattering.entry₂ r₁ r₂ X i j)
  (hf :
    ∀ (i : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)),
      ∀ᵐ (κ : S), κ ∉ D → ↑↑(PhyslibColdAtoms.Scattering.extend f i) κ = 0)
  {θ : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → S → ℝ}
  (mθ : ∀ (b : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), Measurable (θ b)) (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) :
  ‖PhyslibColdAtoms.Scattering.branchSum θ
        (fun c =>
          PhyslibColdAtoms.Scattering.turned (W c)
            (Pi.single c (PhyslibColdAtoms.Scattering.extend f c)))
        j‖ ≤
    4 * ‖f‖ *
      (PhyslibColdAtoms.Scattering.firstWeight r₁ X j.1 *
        PhyslibColdAtoms.Scattering.firstWeight r₂ X j.2)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `X0 : 0 ≤ X`
- `tW : ∀ (c i j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), PhyslibColdAtoms.Scattering.Tame fun κ => W c κ i j`
- `hW : ∀ (c : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), ∀ κ ∈ D, ∀ (i j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), ‖W c κ i j‖ ≤ PhyslibColdAtoms.Scattering.entry₂ r₁ r₂ X i j`
- `hf : ∀ (i : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), ∀ᵐ (κ : S), κ ∉ D → ↑↑(PhyslibColdAtoms.Scattering.extend f i) κ = 0`
- `mθ : ∀ (b : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), Measurable (θ b)`

### `PhyslibColdAtoms.Scattering.norm_second_le`

The size of the parts of a pair after two pulses.

```lean
theorem PhyslibColdAtoms.Scattering.norm_second_le.{u_1, u_2, u_3} {ρ₁ : Type u_1} {ρ₂ : Type u_2}
  [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂] {S : Type u_3} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {r₁ : ρ₁ → ℤ}
  {r₂ : ρ₂ → ℤ} {X : ℝ} {D : Set S} {f : Fin 2 × Fin 2 → ↥(PhyslibColdAtoms.Scattering.Packet S)}
  (X0 : 0 ≤ X)
  {W :
    (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
      S → Matrix ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ℂ}
  (tW :
    ∀ (c i j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), PhyslibColdAtoms.Scattering.Tame fun κ => W c κ i j)
  (hW :
    ∀ (c : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)),
      ∀ κ ∈ D,
        ∀ (i j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)),
          ‖W c κ i j‖ ≤ PhyslibColdAtoms.Scattering.entry₂ r₁ r₂ X i j)
  {W' :
    ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) × (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
      S → Matrix ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ℂ}
  (tW' :
    ∀ (c : ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) × (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂))
      (i j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), PhyslibColdAtoms.Scattering.Tame fun κ => W' c κ i j)
  (hW' :
    ∀ (c : ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) × (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)),
      ∀ κ ∈ D,
        ∀ (i j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)),
          ‖W' c κ i j‖ ≤ PhyslibColdAtoms.Scattering.entry₂ r₁ r₂ X i j)
  (hf :
    ∀ (i : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)),
      ∀ᵐ (κ : S), κ ∉ D → ↑↑(PhyslibColdAtoms.Scattering.extend f i) κ = 0)
  {θ : ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) × (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → S → ℝ}
  (mθ : ∀ (b : ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) × (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), Measurable (θ b))
  (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) :
  ‖∑ c,
        (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-θ c κ))
          (PhyslibColdAtoms.Scattering.pathPart W W' (PhyslibColdAtoms.Scattering.extend f) j c)‖ ≤
    4 * ‖f‖ *
      (PhyslibColdAtoms.Scattering.secondWeight r₁ X j.1 *
        PhyslibColdAtoms.Scattering.secondWeight r₂ X j.2)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `X0 : 0 ≤ X`
- `tW : ∀ (c i j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), PhyslibColdAtoms.Scattering.Tame fun κ => W c κ i j`
- `hW : ∀ (c : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), ∀ κ ∈ D, ∀ (i j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), ‖W c κ i j‖ ≤ PhyslibColdAtoms.Scattering.entry₂ r₁ r₂ X i j`
- `tW' : ∀ (c : ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) × (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) (i j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), PhyslibColdAtoms.Scattering.Tame fun κ => W' c κ i j`
- `hW' : ∀ (c : ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) × (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), ∀ κ ∈ D, ∀ (i j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), ‖W' c κ i j‖ ≤ PhyslibColdAtoms.Scattering.entry₂ r₁ r₂ X i j`
- `hf : ∀ (i : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), ∀ᵐ (κ : S), κ ∉ D → ↑↑(PhyslibColdAtoms.Scattering.extend f i) κ = 0`
- `mθ : ∀ (b : ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) × (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), Measurable (θ b)`

### `PhyslibColdAtoms.Scattering.norm_extend_sub_le`

```lean
theorem PhyslibColdAtoms.Scattering.norm_extend_sub_le.{u_1, u_2, u_3} {ρ₁ : Type u_1} {ρ₂ : Type u_2}
  [Fintype ρ₁] [Fintype ρ₂] {S : Type u_3} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S]
  (x f : Fin 2 × Fin 2 → ↥(PhyslibColdAtoms.Scattering.Packet S))
  {θ' : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → S → ℂ} {θ : Fin 2 × Fin 2 → S → ℂ}
  (e : ∀ (i : Fin 2 × Fin 2), θ' (PhyslibColdAtoms.Scattering.rung₂ i) = θ i) :
  ‖PhyslibColdAtoms.Scattering.extend x - fun j =>
        (PhyslibColdAtoms.Scattering.mult (θ' j)) (PhyslibColdAtoms.Scattering.extend f j)‖ ≤
    ‖x - fun i => (PhyslibColdAtoms.Scattering.mult (θ i)) (f i)‖
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `e : ∀ (i : Fin 2 × Fin 2), θ' (PhyslibColdAtoms.Scattering.rung₂ i) = θ i`

### `PhyslibColdAtoms.Scattering.ladders_regular`

All four pairs of lasers are regular, with the same bounds.

```lean
theorem PhyslibColdAtoms.Scattering.ladders_regular.{u_1, u_2} {ρ₁ : Type u_1} {ρ₂ : Type u_2}
  [DecidableEq ρ₁] [DecidableEq ρ₂] {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {r₁ : ρ₁ → ℤ}
  {r₂ : ρ₂ → ℤ} {B X K : ℝ} (c₁ : A₁.Careful r₁ B X K) (c₂ : A₂.Careful r₂ B X K) (φ₁ φ₂ : ℝ) :
  ∃ M,
    0 ≤ M ∧
      ((PhyslibColdAtoms.Scattering.pairLasers (A₁.mirrorLadder r₁) (A₂.mirrorLadder r₂)).Regular M
            B ∧
          (PhyslibColdAtoms.Scattering.pairLasers (A₁.splitLadder r₁ φ₁)
                (A₂.splitLadder r₂ φ₂)).Regular
            M B) ∧
        (PhyslibColdAtoms.Scattering.pairLasers (A₁.mirrorLadder r₁).quiet
                (A₂.mirrorLadder r₂).quiet).Regular
            M B ∧
          (PhyslibColdAtoms.Scattering.pairLasers (A₁.splitLadder r₁ φ₁).quiet
                (A₂.splitLadder r₂ φ₂).quiet).Regular
            M B
```

Hypotheses:

- `c₁ : A₁.Careful r₁ B X K`
- `c₂ : A₂.Careful r₂ B X K`

### `PhyslibColdAtoms.Scattering.eventually_quiet_le`

**How many atoms quiet lasers send to each pair of rungs**, at all times of both pulses, long after the collision.

```lean
theorem PhyslibColdAtoms.Scattering.eventually_quiet_le.{u_1, u_2} {ρ₁ : Type u_1} {ρ₂ : Type u_2}
  [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂]
  {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {B X K : ℝ}
  (c₁ : A₁.Careful r₁ B X K) (c₂ : A₂.Careful r₂ B X K) (R₁ : 0 < A₁.recoil) (R₂ : 0 < A₂.recoil)
  (X0 : 0 ≤ X)
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (hD :
    ∀ κ ∈ D, |A₁.detuning (WithLp.fst κ)| ≤ A₁.recoil ∧ |A₂.detuning (WithLp.snd κ)| ≤ A₂.recoil)
  {φ₁ φ₂ σ ρ₀ ρ' : ℝ} (h₁ : A₁.mirror.duration ≤ σ) (h₂ : A₂.mirror.duration ≤ σ)
  (j₁ : ρ₀ ≤ A₁.mirror.duration + A₁.delay) (j₂ : ρ₀ ≤ A₂.mirror.duration + A₂.delay)
  (k₁ : A₁.mirror.duration + A₁.delay + A₁.split.duration ≤ ρ')
  (k₂ : A₂.mirror.duration + A₂.delay + A₂.split.duration ≤ ρ')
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
  {t : ℕ → ℝ} (ht : Filter.Tendsto t Filter.atTop Filter.atTop)
  {a b :
    ℕ →
      ℝ →
        (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
          ↥(PhyslibColdAtoms.Scattering.Packet
              (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                PhyslibColdAtoms.Scattering.Space3))}
  (ha :
    ∀ (n : ℕ),
      (PhyslibColdAtoms.Scattering.pairLasers (A₁.mirrorLadder r₁).quiet
            (A₂.mirrorLadder r₂).quiet).Moves
        (t n) 0 σ (a n))
  (hb :
    ∀ (n : ℕ),
      (PhyslibColdAtoms.Scattering.pairLasers (A₁.splitLadder r₁ φ₁).quiet
            (A₂.splitLadder r₂ φ₂).quiet).Moves
        (2 * t n) ρ₀ ρ' (b n))
  (flight :
    ∀ (n : ℕ) (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)),
      b n ρ₀ j =
        (PhyslibColdAtoms.Scattering.mult fun κ =>
            PhyslibQuantumMechanics.Bragg.ph
              (-(t n *
                  (PhyslibColdAtoms.Scattering.pairLasers (A₁.mirrorLadder r₁).quiet
                        (A₂.mirrorLadder r₂).quiet).energy
                    j κ)))
          (a n σ j))
  (start :
    Filter.Tendsto
      (fun n =>
        ‖a n 0 - fun j =>
            (PhyslibColdAtoms.Scattering.mult fun κ =>
                PhyslibQuantumMechanics.Bragg.ph
                  (-(t n *
                      (PhyslibColdAtoms.Scattering.pairLasers (A₁.mirrorLadder r₁).quiet
                            (A₂.mirrorLadder r₂).quiet).energy
                        j κ)))
              (PhyslibColdAtoms.Scattering.extend f j)‖)
      Filter.atTop (nhds 0))
  {θ : ℝ} (hθ : 0 < θ) :
  ∀ᶠ (n : ℕ) in Filter.atTop,
    (∀ s ∈ Set.Icc 0 σ,
        ∀ (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)),
          ‖a n s j‖ ≤
            4 * ‖f‖ *
                (PhyslibColdAtoms.Scattering.firstWeight r₁ X j.1 *
                  PhyslibColdAtoms.Scattering.firstWeight r₂ X j.2) +
              θ) ∧
      ∀ s ∈ Set.Icc ρ₀ ρ',
        ∀ (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)),
          ‖b n s j‖ ≤
            4 * ‖f‖ *
                (PhyslibColdAtoms.Scattering.secondWeight r₁ X j.1 *
                  PhyslibColdAtoms.Scattering.secondWeight r₂ X j.2) +
              θ
```

Hypotheses:

- `c₁ : A₁.Careful r₁ B X K`
- `c₂ : A₂.Careful r₂ B X K`
- `R₁ : 0 < A₁.recoil`
- `R₂ : 0 < A₂.recoil`
- `X0 : 0 ≤ X`
- `hD : ∀ κ ∈ D, |A₁.detuning (WithLp.fst κ)| ≤ A₁.recoil ∧ |A₂.detuning (WithLp.snd κ)| ≤ A₂.recoil`
- `h₁ : A₁.mirror.duration ≤ σ`
- `h₂ : A₂.mirror.duration ≤ σ`
- `j₁ : ρ₀ ≤ A₁.mirror.duration + A₁.delay`
- `j₂ : ρ₀ ≤ A₂.mirror.duration + A₂.delay`
- `k₁ : A₁.mirror.duration + A₁.delay + A₁.split.duration ≤ ρ'`
- `k₂ : A₂.mirror.duration + A₂.delay + A₂.split.duration ≤ ρ'`
- `hf : ∀ (i : Fin 2 × Fin 2), ∀ᵐ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), κ ∉ D → ↑↑(f i) κ = 0`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `ha : ∀ (n : ℕ), (PhyslibColdAtoms.Scattering.pairLasers (A₁.mirrorLadder r₁).quiet (A₂.mirrorLadder r₂).quiet).Moves (t n) 0 σ (a n)`
- `hb : ∀ (n : ℕ), (PhyslibColdAtoms.Scattering.pairLasers (A₁.splitLadder r₁ φ₁).quiet (A₂.splitLadder r₂ φ₂).quiet).Moves (2 * t n) ρ₀ ρ' (b n)`
- `flight : ∀ (n : ℕ) (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), b n ρ₀ j = (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-(t n * (PhyslibColdAtoms.Scattering.pairLasers (A₁.mirrorLadder r₁).quiet (A₂.mirrorLadder r₂).quiet).energy j κ))) (a n σ j)`
- `start : Filter.Tendsto (fun n => ‖a n 0 - fun j => (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-(t n * (PhyslibColdAtoms.Scattering.pairLasers (A₁.mirrorLadder r₁).quiet (A₂.mirrorLadder r₂).quiet).energy j κ))) (PhyslibColdAtoms.Scattering.extend f j)‖) Filter.atTop (nhds 0)`
- `hθ : 0 < θ`

### `PhyslibColdAtoms.Scattering.quiet_energy`

```lean
theorem PhyslibColdAtoms.Scattering.quiet_energy.{u_1, u_2} {ρ₁ : Type u_1} {ρ₂ : Type u_2} [DecidableEq ρ₁]
  [DecidableEq ρ₂] {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ}
  (i : Fin 2 × Fin 2) :
  (PhyslibColdAtoms.Scattering.pairLasers (A₁.mirrorLadder r₁).quiet
          (A₂.mirrorLadder r₂).quiet).energy
      (PhyslibColdAtoms.Scattering.rung₂ i) =
    (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy i
```

### `PhyslibColdAtoms.Scattering.exists_quiet_flight`

**Every flight of the two states is part of a flight with quiet lasers.**

```lean
theorem PhyslibColdAtoms.Scattering.exists_quiet_flight.{u_1, u_2} {ρ₁ : Type u_1} {ρ₂ : Type u_2}
  [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂]
  {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {B X K : ℝ}
  (c₁ : A₁.Careful r₁ B X K) (c₂ : A₂.Careful r₂ B X K) {t σ ρ₀ ρ' φ₁ φ₂ : ℝ} (T0 : 0 ≤ σ)
  (R0 : ρ₀ ≤ ρ')
  {a₂ b₂ :
    ℝ →
      Fin 2 × Fin 2 →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (h' : PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ t σ ρ₀ ρ' φ₁ φ₂ a₂ b₂) :
  ∃ a' b',
    (PhyslibColdAtoms.Scattering.pairLasers (A₁.mirrorLadder r₁).quiet
            (A₂.mirrorLadder r₂).quiet).Moves
        t 0 σ a' ∧
      (PhyslibColdAtoms.Scattering.pairLasers (A₁.splitLadder r₁ φ₁).quiet
              (A₂.splitLadder r₂ φ₂).quiet).Moves
          (2 * t) ρ₀ ρ' b' ∧
        a' 0 = PhyslibColdAtoms.Scattering.extend (a₂ 0) ∧
          (∀ (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)),
              b' ρ₀ j =
                (PhyslibColdAtoms.Scattering.mult fun κ =>
                    PhyslibQuantumMechanics.Bragg.ph
                      (-(t *
                          (PhyslibColdAtoms.Scattering.pairLasers (A₁.mirrorLadder r₁).quiet
                                (A₂.mirrorLadder r₂).quiet).energy
                            j κ)))
                  (a' σ j)) ∧
            ∀ (i : Fin 2 × Fin 2), b' ρ' (PhyslibColdAtoms.Scattering.rung₂ i) = b₂ ρ' i
```

Hypotheses:

- `c₁ : A₁.Careful r₁ B X K`
- `c₂ : A₂.Careful r₂ B X K`
- `T0 : 0 ≤ σ`
- `R0 : ρ₀ ≤ ρ'`
- `h' : PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ t σ ρ₀ ρ' φ₁ φ₂ a₂ b₂`

### `PhyslibColdAtoms.Scattering.eventually_ladder_close`

**What the other rungs cost a pair.** `b` are the amplitudes on the whole ladders after both pulses, and `b₂` those of an atom with only the two states. In the two states of each atom they differ by
at most `544 K X` times the size of the amplitudes, long after the collision and for any number of rungs.

```lean
theorem PhyslibColdAtoms.Scattering.eventually_ladder_close.{u_1, u_2} {ρ₁ : Type u_1} {ρ₂ : Type u_2}
  [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂]
  {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {B X K : ℝ}
  (c₁ : A₁.Careful r₁ B X K) (c₂ : A₂.Careful r₂ B X K) (R₁ : 0 < A₁.recoil) (R₂ : 0 < A₂.recoil)
  (X0 : 0 ≤ X) (X1 : X ≤ 1)
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (hD :
    ∀ κ ∈ D, |A₁.detuning (WithLp.fst κ)| ≤ A₁.recoil ∧ |A₂.detuning (WithLp.snd κ)| ≤ A₂.recoil)
  {φ₁ φ₂ σ ρ₀ ρ' : ℝ} (h₁ : A₁.mirror.duration ≤ σ) (h₂ : A₂.mirror.duration ≤ σ)
  (j₁ : ρ₀ ≤ A₁.mirror.duration + A₁.delay) (j₂ : ρ₀ ≤ A₂.mirror.duration + A₂.delay)
  (k₁ : A₁.mirror.duration + A₁.delay + A₁.split.duration ≤ ρ')
  (k₂ : A₂.mirror.duration + A₂.delay + A₂.split.duration ≤ ρ')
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
  {t : ℕ → ℝ} (ht : Filter.Tendsto t Filter.atTop Filter.atTop)
  {a b :
    ℕ →
      ℝ →
        (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
          ↥(PhyslibColdAtoms.Scattering.Packet
              (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                PhyslibColdAtoms.Scattering.Space3))}
  (h :
    ∀ (n : ℕ), PhyslibColdAtoms.Scattering.LadderFlight A₁ A₂ r₁ r₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a n) (b n))
  {a₂ b₂ :
    ℕ →
      ℝ →
        Fin 2 × Fin 2 →
          ↥(PhyslibColdAtoms.Scattering.Packet
              (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                PhyslibColdAtoms.Scattering.Space3))}
  (h' : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a₂ n) (b₂ n))
  (same : ∀ (n : ℕ), a n 0 = PhyslibColdAtoms.Scattering.extend (a₂ n 0))
  (start :
    Filter.Tendsto
      (fun n =>
        ‖a₂ n 0 - fun i =>
            (PhyslibColdAtoms.Scattering.mult fun κ =>
                PhyslibQuantumMechanics.Bragg.ph
                  (-(t n * (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy i κ)))
              (f i)‖)
      Filter.atTop (nhds 0))
  {ε : ℝ} (hε : 0 < ε) :
  ∀ᶠ (n : ℕ) in Filter.atTop,
    ∀ (i : Fin 2 × Fin 2),
      ‖b n ρ' (PhyslibColdAtoms.Scattering.rung₂ i) - b₂ n ρ' i‖ ≤ 544 * (K * X) * ‖f‖ + ε
```

Hypotheses:

- `c₁ : A₁.Careful r₁ B X K`
- `c₂ : A₂.Careful r₂ B X K`
- `R₁ : 0 < A₁.recoil`
- `R₂ : 0 < A₂.recoil`
- `X0 : 0 ≤ X`
- `X1 : X ≤ 1`
- `hD : ∀ κ ∈ D, |A₁.detuning (WithLp.fst κ)| ≤ A₁.recoil ∧ |A₂.detuning (WithLp.snd κ)| ≤ A₂.recoil`
- `h₁ : A₁.mirror.duration ≤ σ`
- `h₂ : A₂.mirror.duration ≤ σ`
- `j₁ : ρ₀ ≤ A₁.mirror.duration + A₁.delay`
- `j₂ : ρ₀ ≤ A₂.mirror.duration + A₂.delay`
- `k₁ : A₁.mirror.duration + A₁.delay + A₁.split.duration ≤ ρ'`
- `k₂ : A₂.mirror.duration + A₂.delay + A₂.split.duration ≤ ρ'`
- `hf : ∀ (i : Fin 2 × Fin 2), ∀ᵐ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), κ ∉ D → ↑↑(f i) κ = 0`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `h : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.LadderFlight A₁ A₂ r₁ r₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a n) (b n)`
- `h' : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a₂ n) (b₂ n)`
- `same : ∀ (n : ℕ), a n 0 = PhyslibColdAtoms.Scattering.extend (a₂ n 0)`
- `start : Filter.Tendsto (fun n => ‖a₂ n 0 - fun i => (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-(t n * (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy i κ))) (f i)‖) Filter.atTop (nhds 0)`
- `hε : 0 < ε`

### `PhyslibColdAtoms.Scattering.exists_ladderFlight`

**Every start has a flight through the pulses on the whole ladders.**

```lean
theorem PhyslibColdAtoms.Scattering.exists_ladderFlight.{u_1, u_2} {ρ₁ : Type u_1} {ρ₂ : Type u_2}
  [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂]
  {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {B X K : ℝ}
  (c₁ : A₁.Careful r₁ B X K) (c₂ : A₂.Careful r₂ B X K) (t : ℝ) {σ ρ₀ ρ' : ℝ} (hσ : 0 ≤ σ)
  (hρ : ρ₀ ≤ ρ') (φ₁ φ₂ : ℝ)
  (x :
    (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))) :
  ∃ a b, PhyslibColdAtoms.Scattering.LadderFlight A₁ A₂ r₁ r₂ t σ ρ₀ ρ' φ₁ φ₂ a b ∧ a 0 = x
```

Hypotheses:

- `c₁ : A₁.Careful r₁ B X K`
- `c₂ : A₂.Careful r₂ B X K`
- `hσ : 0 ≤ σ`
- `hρ : ρ₀ ≤ ρ'`

### `PhyslibColdAtoms.Scattering.LadderFlight.unique`

**It has only one.**

```lean
theorem PhyslibColdAtoms.Scattering.LadderFlight.unique.{u_1, u_2} {ρ₁ : Type u_1} {ρ₂ : Type u_2}
  [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂]
  {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {B X K : ℝ}
  (c₁ : A₁.Careful r₁ B X K) (c₂ : A₂.Careful r₂ B X K) {t σ ρ₀ ρ' φ₁ φ₂ : ℝ} (hσ : 0 ≤ σ)
  {a b a' b' :
    ℝ →
      (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (h : PhyslibColdAtoms.Scattering.LadderFlight A₁ A₂ r₁ r₂ t σ ρ₀ ρ' φ₁ φ₂ a b)
  (h' : PhyslibColdAtoms.Scattering.LadderFlight A₁ A₂ r₁ r₂ t σ ρ₀ ρ' φ₁ φ₂ a' b')
  (h0 : a 0 = a' 0) : (∀ s ∈ Set.Icc 0 σ, a s = a' s) ∧ ∀ s ∈ Set.Icc ρ₀ ρ', b s = b' s
```

Hypotheses:

- `c₁ : A₁.Careful r₁ B X K`
- `c₂ : A₂.Careful r₂ B X K`
- `hσ : 0 ≤ σ`
- `h : PhyslibColdAtoms.Scattering.LadderFlight A₁ A₂ r₁ r₂ t σ ρ₀ ρ' φ₁ φ₂ a b`
- `h' : PhyslibColdAtoms.Scattering.LadderFlight A₁ A₂ r₁ r₂ t σ ρ₀ ρ' φ₁ φ₂ a' b'`
- `h0 : a 0 = a' 0`
