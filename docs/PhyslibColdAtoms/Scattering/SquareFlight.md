# Pulse errors cost `S` only their square

Module `PhyslibColdAtoms.Scattering.SquareFlight`, source [`PhyslibColdAtoms/Scattering/SquareFlight.lean`](../../../PhyslibColdAtoms/Scattering/SquareFlight.lean).

## Overview

Real pulses also reach other rungs of the momentum ladder, and their laser phases may wander. After both pulses the amplitudes of a pair then differ from the ideal ones by a part of at most `Z`. This alone could cost `S` a
part of the order `Z`. But the lasers of one atom never change what the outcome of the other atom says about the pair at the start. So `S` is that of four vectors at the start, two for each atom, which are off by
at most the order `Z`. Near `2√2` such vectors lose only the order `Z²`.

## Key results

* `eventually_swept_close` : how far the amplitudes on all rungs are off.
* `AtomLasers` : the lasers of one atom with any number of states. `AtomLasers.Near` says that they are near ideal.
* `AtomLasers.eventually_few_lost`, `AtomLasers.eventually_start_close` : what near ideal lasers do to a pair.
* `Sequence.near` : lasers whose phase wanders are near ideal.

## Hypotheses

Those of `LadderCounts` and `SweptFlight`. The wander of the lasers of one atom doesn't depend on the laser phase that is chosen for the other atom.

## A. The lasers of one atom

### `PhyslibColdAtoms.Scattering.Drift`

The wander of the lasers of one atom.

```lean
structure PhyslibColdAtoms.Scattering.Drift : Type
```

Definition:

```lean
structure Drift where
  mirror : ℝ → ℝ
  split : ℝ → ℝ
```

### `PhyslibColdAtoms.Scattering.Drift.both`

The wander of both atoms.

```lean
def PhyslibColdAtoms.Scattering.Drift.both (d₁ d₂ : PhyslibColdAtoms.Scattering.Drift) :
  PhyslibColdAtoms.Scattering.Wander
```

Definition:

```lean
def Drift.both (d₁ d₂ : Drift) : Wander := ⟨d₁.mirror, d₂.mirror, d₁.split, d₂.split⟩
```

### `PhyslibColdAtoms.Scattering.swept_oneAtom`

```lean
theorem PhyslibColdAtoms.Scattering.swept_oneAtom {ρ₁ : Type} [Fintype ρ₁]
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} {r : ρ₁ → ℤ} {B X K : ℝ} (c : A.Careful r B X K)
  (φ : ℝ) {ϑ ϑ' : ℝ → ℝ} (h : Continuous ϑ) (h' : Continuous ϑ') :
  ∃ M, (A.mirrorSwept r ϑ).OneAtom M B ∧ (A.splitSwept r φ ϑ').OneAtom M B
```

Hypotheses:

- `c : A.Careful r B X K`
- `h : Continuous ϑ`
- `h' : Continuous ϑ'`

### `PhyslibColdAtoms.Scattering.AtomLasers`

**The lasers of one atom**, with all its states: the two of an ideal pulse, and others. There may be a choice `c` of the lasers, such as a wander of their phase, and the splitting pulse has the laser phase `φ`.
`turn` is a phase that the pulses give to all states together.

```lean
structure PhyslibColdAtoms.Scattering.AtomLasers (A : PhyslibColdAtoms.Scattering.FlyingAtom) (ρ : Type)
  [Fintype ρ] (C : Type) (B : ℝ) : Type
```

Definition:

```lean
structure AtomLasers (A : FlyingAtom) (ρ : Type) [Fintype ρ] (C : Type) (B : ℝ) where
  energy : Fin 2 ⊕ ρ → Space3 → ℝ
  continuous_energy : ∀ i, Continuous (energy i)
  energy_two : ∀ i, energy (.inl i) = A.energy i
  mirror : C → Lasers (Fin 2 ⊕ ρ) Space3
  split : C → ℝ → Lasers (Fin 2 ⊕ ρ) Space3
  mirror_energy : ∀ c, (mirror c).energy = energy
  split_energy : ∀ c φ, (split c φ).energy = energy
  one : ∀ c φ, ∃ M, (mirror c).OneAtom M B ∧ (split c φ).OneAtom M B
  turn : C → ℝ → ℂ
  norm_turn : ∀ c φ, ‖turn c φ‖ = 1
```

### `PhyslibColdAtoms.Scattering.AtomLasers.Flight`

The flight of a pair through the lasers of its two atoms.

```lean
abbrev PhyslibColdAtoms.Scattering.AtomLasers.Flight {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  [DecidableEq ρ₁] [DecidableEq ρ₂] {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {C₁ C₂ : Type}
  {B₁ B₂ : ℝ} (k₁ : PhyslibColdAtoms.Scattering.AtomLasers A₁ ρ₁ C₁ B₁)
  (k₂ : PhyslibColdAtoms.Scattering.AtomLasers A₂ ρ₂ C₂ B₂) (c₁ : C₁) (c₂ : C₂)
  (t σ ρ₀ ρ' φ₁ φ₂ : ℝ)
  (a b :
    ℝ →
      (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))) :
  Prop
```

Definition:

```lean
abbrev AtomLasers.Flight (c₁ : C₁) (c₂ : C₂) (t σ ρ₀ ρ' φ₁ φ₂ : ℝ) (a b : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)) : Prop :=
  PairPulses (k₁.mirror c₁) (k₁.split c₁ φ₁) (k₂.mirror c₂) (k₂.split c₂ φ₂) t (2 * t) σ ρ₀ ρ' a b
```

### `PhyslibColdAtoms.Scattering.AtomLasers.exists_flight`

Every start has a flight.

```lean
theorem PhyslibColdAtoms.Scattering.AtomLasers.exists_flight {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  [DecidableEq ρ₁] [DecidableEq ρ₂] {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {C₁ C₂ : Type}
  {B₁ B₂ : ℝ} (k₁ : PhyslibColdAtoms.Scattering.AtomLasers A₁ ρ₁ C₁ B₁)
  (k₂ : PhyslibColdAtoms.Scattering.AtomLasers A₂ ρ₂ C₂ B₂) (c₁ : C₁) (c₂ : C₂) (t : ℝ)
  {σ ρ₀ ρ' : ℝ} (hσ : 0 ≤ σ) (hρ : ρ₀ ≤ ρ') (φ₁ φ₂ : ℝ)
  (x :
    (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))) :
  ∃ a b, k₁.Flight k₂ c₁ c₂ t σ ρ₀ ρ' φ₁ φ₂ a b ∧ a 0 = x
```

Hypotheses:

- `hσ : 0 ≤ σ`
- `hρ : ρ₀ ≤ ρ'`

### `PhyslibColdAtoms.Scattering.AtomLasers.Near`

**The lasers are near ideal**: long after the collision, a pair with momenta in `D` has almost the amplitudes of an ideal flight after both pulses, up to the part `z` of the whole and a phase that all share.

```lean
def PhyslibColdAtoms.Scattering.AtomLasers.Near {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  [DecidableEq ρ₁] [DecidableEq ρ₂] {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {C₁ C₂ : Type}
  {B₁ B₂ : ℝ} (k₁ : PhyslibColdAtoms.Scattering.AtomLasers A₁ ρ₁ C₁ B₁)
  (k₂ : PhyslibColdAtoms.Scattering.AtomLasers A₂ ρ₂ C₂ B₂)
  (D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3))
  (σ ρ₀ ρ' z : ℝ) : Prop
```

Definition:

```lean
def AtomLasers.Near (D : Set (Both Space3 Space3)) (σ ρ₀ ρ' z : ℝ) : Prop :=
  ∀ {t : ℕ → ℝ}, Tendsto t atTop atTop → ∀ {φ₁ φ₂ : ℝ} {x : Fin 2 × Fin 2 → Packet (Both Space3 Space3)}, (∀ i, ∀ᵐ κ, κ ∉ D → x i κ = 0) →
    ∀ {a₂ b₂ : ℕ → ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)}, (∀ n, PairFlight A₁ A₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a₂ n) (b₂ n)) →
      Tendsto (fun n => ‖a₂ n 0 - freeStart A₁ A₂ (t n) x‖) atTop (𝓝 0) → ∀ {ε : ℝ}, 0 < ε → ∀ᶠ n in atTop, ∀ {c₁ : C₁} {c₂ : C₂} {a b : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)},
        k₁.Flight k₂ c₁ c₂ (t n) σ ρ₀ ρ' φ₁ φ₂ a b → a 0 = extend (a₂ n 0) → sizeOf₂ (b ρ' - (k₁.turn c₁ φ₁ * k₂.turn c₂ φ₂) • extend (b₂ n ρ')) ≤ z * sizeOf₂ x + ε
```

### `PhyslibColdAtoms.Scattering.SweptFlight.pulses`

```lean
theorem PhyslibColdAtoms.Scattering.SweptFlight.pulses {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  [DecidableEq ρ₁] [DecidableEq ρ₂] {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {r₁ : ρ₁ → ℤ}
  {r₂ : ρ₂ → ℤ} {d₁ d₂ : PhyslibColdAtoms.Scattering.Drift} {t σ ρ₀ ρ' φ₁ φ₂ : ℝ}
  {a b :
    ℝ →
      (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (h : PhyslibColdAtoms.Scattering.SweptFlight A₁ A₂ r₁ r₂ (d₁.both d₂) t σ ρ₀ ρ' φ₁ φ₂ a b) :
  PhyslibColdAtoms.Scattering.PairPulses (A₁.mirrorSwept r₁ d₁.mirror)
    (A₁.splitSwept r₁ φ₁ d₁.split) (A₂.mirrorSwept r₂ d₂.mirror) (A₂.splitSwept r₂ φ₂ d₂.split) t
    (2 * t) σ ρ₀ ρ' a b
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.SweptFlight A₁ A₂ r₁ r₂ (d₁.both d₂) t σ ρ₀ ρ' φ₁ φ₂ a b`

## B. The amplitudes on all rungs

### `PhyslibColdAtoms.Scattering.sizeOf₂_smul_le`

```lean
theorem PhyslibColdAtoms.Scattering.sizeOf₂_smul_le.{u_1, u_2} {S : Type u_1} {ι : Type u_2}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S]
  [BorelSpace S] [Fintype ι] {c : ι → ℂ} (hc : ∀ (i : ι), ‖c i‖ ≤ 1)
  (x : ι → ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  (PhyslibColdAtoms.Scattering.sizeOf₂ fun i => c i • x i) ≤ PhyslibColdAtoms.Scattering.sizeOf₂ x
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hc : ∀ (i : ι), ‖c i‖ ≤ 1`

### `PhyslibColdAtoms.Scattering.sizeOf₂_sub_comm`

```lean
theorem PhyslibColdAtoms.Scattering.sizeOf₂_sub_comm.{u_1, u_2} {S : Type u_1} {ι : Type u_2}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S]
  [BorelSpace S] [Fintype ι] (x y : ι → ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  PhyslibColdAtoms.Scattering.sizeOf₂ (x - y) = PhyslibColdAtoms.Scattering.sizeOf₂ (y - x)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`

### `PhyslibColdAtoms.Scattering.tendsto_sizeOf₂`

The size settles with the amplitudes.

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_sizeOf₂.{u_1, u_2} {S : Type u_1} {ι : Type u_2}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S]
  [BorelSpace S] [Fintype ι] {x y : ℕ → ι → ↥(PhyslibColdAtoms.Scattering.Packet S)} {s : ℝ}
  (h : Filter.Tendsto (fun n => ‖x n - y n‖) Filter.atTop (nhds 0))
  (hy : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.sizeOf₂ (y n) = s) :
  Filter.Tendsto (fun n => PhyslibColdAtoms.Scattering.sizeOf₂ (x n)) Filter.atTop (nhds s)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `h : Filter.Tendsto (fun n => ‖x n - y n‖) Filter.atTop (nhds 0)`
- `hy : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.sizeOf₂ (y n) = s`

### `PhyslibColdAtoms.Scattering.sizeOf₂_freeStart`

```lean
theorem PhyslibColdAtoms.Scattering.sizeOf₂_freeStart {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom}
  (t : ℝ)
  (x :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))) :
  PhyslibColdAtoms.Scattering.sizeOf₂ (PhyslibColdAtoms.Scattering.freeStart A₁ A₂ t x) =
    PhyslibColdAtoms.Scattering.sizeOf₂ x
```

### `PhyslibColdAtoms.Scattering.startVector`

The start on the ladders, as a vector: it keeps the scalar product.

```lean
def PhyslibColdAtoms.Scattering.startVector (A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom)
  (ρ₁ ρ₂ : Type) [Fintype ρ₁] [Fintype ρ₂] (t : ℝ)
  (x :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))) :
  PiLp 2 fun x =>
    ↥(PhyslibColdAtoms.Scattering.Packet
        (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3))
```

Definition:

```lean
noncomputable def startVector (A₁ A₂ : FlyingAtom) (ρ₁ ρ₂ : Type) [Fintype ρ₁] [Fintype ρ₂] (t : ℝ) (x : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) :
    PiLp 2 fun _ : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) => Packet (Both Space3 Space3) := asVector (extend (freeStart A₁ A₂ t x))
```

### `PhyslibColdAtoms.Scattering.extend_add`

```lean
theorem PhyslibColdAtoms.Scattering.extend_add {ρ₁ ρ₂ : Type}
  (x y :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))) :
  PhyslibColdAtoms.Scattering.extend (x + y) =
    PhyslibColdAtoms.Scattering.extend x + PhyslibColdAtoms.Scattering.extend y
```

### `PhyslibColdAtoms.Scattering.extend_sub`

```lean
theorem PhyslibColdAtoms.Scattering.extend_sub {ρ₁ ρ₂ : Type}
  (x y :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))) :
  PhyslibColdAtoms.Scattering.extend (x - y) =
    PhyslibColdAtoms.Scattering.extend x - PhyslibColdAtoms.Scattering.extend y
```

### `PhyslibColdAtoms.Scattering.norm_startVector`

```lean
theorem PhyslibColdAtoms.Scattering.norm_startVector {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} (t : ℝ)
  (x :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))) :
  ‖PhyslibColdAtoms.Scattering.startVector A₁ A₂ ρ₁ ρ₂ t x‖ = PhyslibColdAtoms.Scattering.sizeOf₂ x
```

### `PhyslibColdAtoms.Scattering.inner_startVector`

```lean
theorem PhyslibColdAtoms.Scattering.inner_startVector {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} (t : ℝ)
  (x y :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))) :
  inner ℝ (PhyslibColdAtoms.Scattering.startVector A₁ A₂ ρ₁ ρ₂ t x)
      (PhyslibColdAtoms.Scattering.startVector A₁ A₂ ρ₁ ρ₂ t y) =
    inner ℝ (PhyslibColdAtoms.Scattering.asVector x) (PhyslibColdAtoms.Scattering.asVector y)
```

### `PhyslibColdAtoms.Scattering.sum_two_ge`

The atoms on other rungs, from how far all amplitudes are off.

```lean
theorem PhyslibColdAtoms.Scattering.sum_two_ge {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  (y :
    (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3)))
  (x :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))) :
  PhyslibColdAtoms.Scattering.sizeOf₂ y ^ 2 ≤
    ∑ i, ‖y (PhyslibColdAtoms.Scattering.rung₂ i)‖ ^ 2 +
      PhyslibColdAtoms.Scattering.sizeOf₂ (y - PhyslibColdAtoms.Scattering.extend x) ^ 2
```

### `PhyslibColdAtoms.Scattering.size_part_le`

What a map `P` that adds no atoms leaves of the two states.

```lean
theorem PhyslibColdAtoms.Scattering.size_part_le {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  {P :
    ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3)) →L[ℂ]
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (nP :
    ∀
      (g :
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))),
      ‖P g‖ ≤ ‖g‖)
  (y :
    (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3)))
  (x :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))) :
  (PhyslibColdAtoms.Scattering.sizeOf₂ fun i => P (y (PhyslibColdAtoms.Scattering.rung₂ i))) ≤
    PhyslibColdAtoms.Scattering.sizeOf₂ (y - PhyslibColdAtoms.Scattering.extend x) +
      PhyslibColdAtoms.Scattering.sizeOf₂ fun i => P (x i)
```

Hypotheses:

- `nP : ∀ (g : ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3))), ‖P g‖ ≤ ‖g‖`

### `PhyslibColdAtoms.Scattering.size_ends_le`

Two ends, compared by way of the two states `x` and `y`.

```lean
theorem PhyslibColdAtoms.Scattering.size_ends_le {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  {c : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → ℂ} (hc : ∀ (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), ‖c j‖ ≤ 1)
  {s : Fin 2 × Fin 2 → ℂ}
  (cs : ∀ (i : Fin 2 × Fin 2), c (PhyslibColdAtoms.Scattering.rung₂ i) = s i)
  {b b' e :
    (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (ends : ∀ (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), b' j = c j • b j)
  (x y :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))) :
  PhyslibColdAtoms.Scattering.sizeOf₂ (b' - e) ≤
    PhyslibColdAtoms.Scattering.sizeOf₂ (b - PhyslibColdAtoms.Scattering.extend x) +
        PhyslibColdAtoms.Scattering.sizeOf₂ ((fun i => s i • x i) - y) +
      PhyslibColdAtoms.Scattering.sizeOf₂ (e - PhyslibColdAtoms.Scattering.extend y)
```

Hypotheses:

- `hc : ∀ (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), ‖c j‖ ≤ 1`
- `cs : ∀ (i : Fin 2 × Fin 2), c (PhyslibColdAtoms.Scattering.rung₂ i) = s i`
- `ends : ∀ (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), b' j = c j • b j`

### `PhyslibColdAtoms.Scattering.extend_smul_packet`

```lean
theorem PhyslibColdAtoms.Scattering.extend_smul_packet {ρ₁ ρ₂ : Type} (c : ℂ)
  (x :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))) :
  PhyslibColdAtoms.Scattering.extend (c • x) = c • PhyslibColdAtoms.Scattering.extend x
```

### `PhyslibColdAtoms.Scattering.sizeOf₂_smul`

```lean
theorem PhyslibColdAtoms.Scattering.sizeOf₂_smul.{u_1, u_2} {S : Type u_1} {ι : Type u_2}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S]
  [BorelSpace S] [Fintype ι] (c : ℂ) (x : ι → ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  PhyslibColdAtoms.Scattering.sizeOf₂ (c • x) = ‖c‖ * PhyslibColdAtoms.Scattering.sizeOf₂ x
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`

## C. Lasers that are near ideal

### `PhyslibColdAtoms.Scattering.AtomLasers.eventually_few_lost`

**Most pairs stay in the two states and keep the selected momenta.** The others are a part of the order `Z²`.

```lean
theorem PhyslibColdAtoms.Scattering.AtomLasers.eventually_few_lost {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  [DecidableEq ρ₁] [DecidableEq ρ₂] {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {C₁ C₂ : Type}
  {B B₁ B₂ : ℝ} {k₁ : PhyslibColdAtoms.Scattering.AtomLasers A₁ ρ₁ C₁ B₁}
  {k₂ : PhyslibColdAtoms.Scattering.AtomLasers A₂ ρ₂ C₂ B₂}
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  {σ ρ₀ ρ' z : ℝ} (N : k₁.Near k₂ D σ ρ₀ ρ' z) (z0 : 0 ≤ z)
  (I : PhyslibColdAtoms.Scattering.InTime A₁ A₂ B σ ρ₀ ρ') {t : ℕ → ℝ}
  (ht : Filter.Tendsto t Filter.atTop Filter.atTop) {φ₁ φ₂ : ℝ} (mD : MeasurableSet D)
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
  (f0 : 0 < PhyslibColdAtoms.Scattering.sizeOf₂ f) {Z : ℝ} (hZ : z < Z)
  {a₂ b₂ :
    ℕ →
      ℝ →
        Fin 2 × Fin 2 →
          ↥(PhyslibColdAtoms.Scattering.Packet
              (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                PhyslibColdAtoms.Scattering.Space3))}
  (h : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a₂ n) (b₂ n))
  (start :
    Filter.Tendsto (fun n => ‖a₂ n 0 - PhyslibColdAtoms.Scattering.freeStart A₁ A₂ (t n) f‖)
      Filter.atTop (nhds 0)) :
  ∀ᶠ (n : ℕ) in Filter.atTop,
    ∀ {c₁ : C₁} {c₂ : C₂}
      {a b :
        ℝ →
          (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
            ↥(PhyslibColdAtoms.Scattering.Packet
                (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                  PhyslibColdAtoms.Scattering.Space3))},
      k₁.Flight k₂ c₁ c₂ (t n) σ ρ₀ ρ' φ₁ φ₂ a b →
        a 0 = PhyslibColdAtoms.Scattering.extend (a₂ n 0) →
          PhyslibColdAtoms.Scattering.sizeOf₂ f ^ 2 -
                ∑ i, ‖b ρ' (PhyslibColdAtoms.Scattering.rung₂ i)‖ ^ 2 ≤
              Z ^ 2 * PhyslibColdAtoms.Scattering.sizeOf₂ f ^ 2 ∧
            ∑ i,
                PhyslibColdAtoms.Scattering.countIn Dᶜ
                  (b ρ' (PhyslibColdAtoms.Scattering.rung₂ i)) ≤
              Z ^ 2 * PhyslibColdAtoms.Scattering.sizeOf₂ f ^ 2
```

Hypotheses:

- `N : k₁.Near k₂ D σ ρ₀ ρ' z`
- `z0 : 0 ≤ z`
- `I : PhyslibColdAtoms.Scattering.InTime A₁ A₂ B σ ρ₀ ρ'`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `mD : MeasurableSet D`
- `hf : ∀ (i : Fin 2 × Fin 2), ∀ᵐ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), κ ∉ D → ↑↑(f i) κ = 0`
- `f0 : 0 < PhyslibColdAtoms.Scattering.sizeOf₂ f`
- `hZ : z < Z`
- `h : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a₂ n) (b₂ n)`
- `start : Filter.Tendsto (fun n => ‖a₂ n 0 - PhyslibColdAtoms.Scattering.freeStart A₁ A₂ (t n) f‖) Filter.atTop (nhds 0)`

### `PhyslibColdAtoms.Scattering.AtomLasers.eventually_start_close`

A start `u` that ends as the pair with the numbers `c` for its outcomes is near the start `q` that does so for ideal pulses.

```lean
theorem PhyslibColdAtoms.Scattering.AtomLasers.eventually_start_close {ρ₁ ρ₂ : Type} [Fintype ρ₁]
  [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂] {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom}
  {C₁ C₂ : Type} {B B₁ B₂ : ℝ} {k₁ : PhyslibColdAtoms.Scattering.AtomLasers A₁ ρ₁ C₁ B₁}
  {k₂ : PhyslibColdAtoms.Scattering.AtomLasers A₂ ρ₂ C₂ B₂}
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  {σ ρ₀ ρ' z : ℝ} (N : k₁.Near k₂ D σ ρ₀ ρ' z) (z0 : 0 ≤ z)
  (I : PhyslibColdAtoms.Scattering.InTime A₁ A₂ B σ ρ₀ ρ') {t : ℕ → ℝ}
  (ht : Filter.Tendsto t Filter.atTop Filter.atTop) {φ₁ φ₂ : ℝ}
  {f q :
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
  (hq :
    ∀ (i : Fin 2 × Fin 2),
      ∀ᵐ (κ :
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3),
        κ ∉ D → ↑↑(q i) κ = 0)
  (f0 : 0 < PhyslibColdAtoms.Scattering.sizeOf₂ f) {Z : ℝ} (hZ : z < Z)
  {a₂ b₂ a₃ b₃ :
    ℕ →
      ℝ →
        Fin 2 × Fin 2 →
          ↥(PhyslibColdAtoms.Scattering.Packet
              (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                PhyslibColdAtoms.Scattering.Space3))}
  (h : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a₂ n) (b₂ n))
  (start :
    Filter.Tendsto (fun n => ‖a₂ n 0 - PhyslibColdAtoms.Scattering.freeStart A₁ A₂ (t n) f‖)
      Filter.atTop (nhds 0))
  (h' : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a₃ n) (b₃ n))
  (start' : ∀ (n : ℕ), a₃ n 0 = PhyslibColdAtoms.Scattering.freeStart A₁ A₂ (t n) q)
  {c : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → ℂ} (hc : ∀ (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), ‖c j‖ ≤ 1)
  {s : Fin 2 × Fin 2 → ℂ}
  (cs : ∀ (i : Fin 2 × Fin 2), c (PhyslibColdAtoms.Scattering.rung₂ i) = s i)
  (lim :
    Filter.Tendsto
      (fun n => PhyslibColdAtoms.Scattering.sizeOf₂ ((fun i => s i • b₂ n ρ' i) - b₃ n ρ') ^ 2)
      Filter.atTop
      (nhds
        (PhyslibColdAtoms.Scattering.sizeOf₂ f ^ 2 - PhyslibColdAtoms.Scattering.sizeOf₂ q ^ 2))) :
  PhyslibColdAtoms.Scattering.sizeOf₂ q ^ 2 ≤ PhyslibColdAtoms.Scattering.sizeOf₂ f ^ 2 ∧
    ∀ᶠ (n : ℕ) in Filter.atTop,
      ∀ {c₁ : C₁} {c₂ : C₂}
        {a b a' b' :
          ℝ →
            (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
              ↥(PhyslibColdAtoms.Scattering.Packet
                  (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                    PhyslibColdAtoms.Scattering.Space3))},
        k₁.Flight k₂ c₁ c₂ (t n) σ ρ₀ ρ' φ₁ φ₂ a b →
          k₁.Flight k₂ c₁ c₂ (t n) σ ρ₀ ρ' φ₁ φ₂ a' b' →
            a 0 = PhyslibColdAtoms.Scattering.extend (a₂ n 0) →
              (∀ (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), b' ρ' j = c j • b ρ' j) →
                ‖PhyslibColdAtoms.Scattering.asVector (a' 0) -
                      PhyslibColdAtoms.Scattering.startVector A₁ A₂ ρ₁ ρ₂ (t n) q‖ ≤
                  √(PhyslibColdAtoms.Scattering.sizeOf₂ f ^ 2 -
                        PhyslibColdAtoms.Scattering.sizeOf₂ q ^ 2) +
                    2 * Z * PhyslibColdAtoms.Scattering.sizeOf₂ f
```

Hypotheses:

- `N : k₁.Near k₂ D σ ρ₀ ρ' z`
- `z0 : 0 ≤ z`
- `I : PhyslibColdAtoms.Scattering.InTime A₁ A₂ B σ ρ₀ ρ'`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `hf : ∀ (i : Fin 2 × Fin 2), ∀ᵐ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), κ ∉ D → ↑↑(f i) κ = 0`
- `hq : ∀ (i : Fin 2 × Fin 2), ∀ᵐ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), κ ∉ D → ↑↑(q i) κ = 0`
- `f0 : 0 < PhyslibColdAtoms.Scattering.sizeOf₂ f`
- `hZ : z < Z`
- `h : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a₂ n) (b₂ n)`
- `start : Filter.Tendsto (fun n => ‖a₂ n 0 - PhyslibColdAtoms.Scattering.freeStart A₁ A₂ (t n) f‖) Filter.atTop (nhds 0)`
- `h' : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a₃ n) (b₃ n)`
- `start' : ∀ (n : ℕ), a₃ n 0 = PhyslibColdAtoms.Scattering.freeStart A₁ A₂ (t n) q`
- `hc : ∀ (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), ‖c j‖ ≤ 1`
- `cs : ∀ (i : Fin 2 × Fin 2), c (PhyslibColdAtoms.Scattering.rung₂ i) = s i`
- `lim : Filter.Tendsto (fun n => PhyslibColdAtoms.Scattering.sizeOf₂ ((fun i => s i • b₂ n ρ' i) - b₃ n ρ') ^ 2) Filter.atTop (nhds (PhyslibColdAtoms.Scattering.sizeOf₂ f ^ 2 - PhyslibColdAtoms.Scattering.sizeOf₂ q ^ 2))`

## D. Lasers whose phase wanders

### `PhyslibColdAtoms.Scattering.Drift.Within`

The laser phases of one atom change continuously, and the area `∫ Ω|ϑ|` of each pulse with its wander is at most `Y`.

```lean
structure PhyslibColdAtoms.Scattering.Drift.Within (d : PhyslibColdAtoms.Scattering.Drift)
  (A : PhyslibColdAtoms.Scattering.FlyingAtom) (Y : ℝ) : Prop
```

Definition:

```lean
structure Drift.Within (d : Drift) (A : FlyingAtom) (Y : ℝ) : Prop where
  mirror : Continuous d.mirror
  split : Continuous d.split
  mirror_le : wanderArea A.mirror 0 d.mirror ≤ Y
  split_le : wanderArea A.split (A.mirror.duration + A.delay) d.split ≤ Y
```

### `PhyslibColdAtoms.Scattering.Drift.within_both`

```lean
theorem PhyslibColdAtoms.Scattering.Drift.within_both {d₁ d₂ : PhyslibColdAtoms.Scattering.Drift}
  {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {Y : ℝ} (h₁ : d₁.Within A₁ Y)
  (h₂ : d₂.Within A₂ Y) : (d₁.both d₂).Within A₁ A₂ Y
```

Hypotheses:

- `h₁ : d₁.Within A₁ Y`
- `h₂ : d₂.Within A₂ Y`

### `PhyslibColdAtoms.Scattering.Wander.Within.first`

```lean
theorem PhyslibColdAtoms.Scattering.Wander.Within.first {d₁ d₂ : PhyslibColdAtoms.Scattering.Drift}
  {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {Y : ℝ} (h : (d₁.both d₂).Within A₁ A₂ Y) :
  d₁.Within A₁ Y
```

Hypotheses:

- `h : (d₁.both d₂).Within A₁ A₂ Y`

### `PhyslibColdAtoms.Scattering.Wander.Within.second`

```lean
theorem PhyslibColdAtoms.Scattering.Wander.Within.second {d₁ d₂ : PhyslibColdAtoms.Scattering.Drift}
  {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {Y : ℝ} (h : (d₁.both d₂).Within A₁ A₂ Y) :
  d₂.Within A₂ Y
```

Hypotheses:

- `h : (d₁.both d₂).Within A₁ A₂ Y`

### `PhyslibColdAtoms.Scattering.FlyingAtom.Careful.sweptLasers`

The lasers of an atom on its ladder, for each wander of their phase.

```lean
def PhyslibColdAtoms.Scattering.FlyingAtom.Careful.sweptLasers {ρ₁ : Type} [Fintype ρ₁]
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} {r : ρ₁ → ℤ} {B X K : ℝ} (c : A.Careful r B X K)
  (Y : ℝ) : PhyslibColdAtoms.Scattering.AtomLasers A ρ₁ { d // d.Within A Y } B
```

Definition:

```lean
noncomputable def FlyingAtom.Careful.sweptLasers {A : FlyingAtom} {r : ρ₁ → ℤ} {B X K : ℝ} (c : A.Careful r B X K) (Y : ℝ) : AtomLasers A ρ₁ {d : Drift // d.Within A Y} B where
  energy := A.rungEnergy r
  continuous_energy := A.continuous_rungEnergy r
  energy_two := A.rungEnergy_inl r
  mirror d := A.mirrorSwept r d.1.mirror
  split d φ := A.splitSwept r φ d.1.split
  mirror_energy _ := rfl
  split_energy _ _ := rfl
  one d φ := swept_oneAtom c φ d.2.mirror d.2.split
  turn _ _ := 1
  norm_turn _ _ := norm_one
```

### `PhyslibColdAtoms.Scattering.Sequence`

What the theorems below ask of the pulses.

```lean
structure PhyslibColdAtoms.Scattering.Sequence {ρ₁ ρ₂ : Type} (A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom)
  (r₁ : ρ₁ → ℤ) (r₂ : ρ₂ → ℤ) (B X K Y σ ρ₀ ρ' : ℝ)
  (D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)) :
  Prop
```

Definition:

```lean
structure Sequence (A₁ A₂ : FlyingAtom) (r₁ : ρ₁ → ℤ) (r₂ : ρ₂ → ℤ) (B X K Y σ ρ₀ ρ' : ℝ) (D : Set (Both Space3 Space3)) : Prop where
  time : InTime A₁ A₂ B σ ρ₀ ρ'
  first : A₁.Careful r₁ B X K
  second : A₂.Careful r₂ B X K
  recoil₁ : 0 < A₁.recoil
  recoil₂ : 0 < A₂.recoil
  spill_nonneg : 0 ≤ X
  spill_le : X ≤ 1
  area_nonneg : 0 ≤ Y
  window : ∀ κ ∈ D, |A₁.detuning κ.fst| ≤ A₁.recoil ∧ |A₂.detuning κ.snd| ≤ A₂.recoil
```

### `PhyslibColdAtoms.Scattering.offBy`

**How far the amplitudes are off**, as a part of the whole: for other rungs and for a wander of the laser phases.

```lean
def PhyslibColdAtoms.Scattering.offBy (B X K Y : ℝ) : ℝ
```

Definition:

```lean
noncomputable def offBy (B X K Y : ℝ) : ℝ := (30 * K + 20) * X * (1 + 2 * X) + 4 * (B * Y)
```

### `PhyslibColdAtoms.Scattering.eventually_swept_close`

**The amplitudes on all rungs**, for any wander of the laser phases: they differ from those of the ideal pulses by at most the part `offBy`.

```lean
theorem PhyslibColdAtoms.Scattering.eventually_swept_close {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  [DecidableEq ρ₁] [DecidableEq ρ₂] {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {r₁ : ρ₁ → ℤ}
  {r₂ : ρ₂ → ℤ} {B X K Y σ ρ₀ ρ' : ℝ}
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (Q : PhyslibColdAtoms.Scattering.Sequence A₁ A₂ r₁ r₂ B X K Y σ ρ₀ ρ' D) {t : ℕ → ℝ}
  (ht : Filter.Tendsto t Filter.atTop Filter.atTop) {φ₁ φ₂ : ℝ}
  {x :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (hx :
    ∀ (i : Fin 2 × Fin 2),
      ∀ᵐ (κ :
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3),
        κ ∉ D → ↑↑(x i) κ = 0)
  {a₂ b₂ :
    ℕ →
      ℝ →
        Fin 2 × Fin 2 →
          ↥(PhyslibColdAtoms.Scattering.Packet
              (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                PhyslibColdAtoms.Scattering.Space3))}
  (h : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a₂ n) (b₂ n))
  (start :
    Filter.Tendsto (fun n => ‖a₂ n 0 - PhyslibColdAtoms.Scattering.freeStart A₁ A₂ (t n) x‖)
      Filter.atTop (nhds 0))
  {ε : ℝ} (hε : 0 < ε) :
  ∀ᶠ (n : ℕ) in Filter.atTop,
    ∀ {W : PhyslibColdAtoms.Scattering.Wander}
      {a b :
        ℝ →
          (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
            ↥(PhyslibColdAtoms.Scattering.Packet
                (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                  PhyslibColdAtoms.Scattering.Space3))},
      W.Within A₁ A₂ Y →
        PhyslibColdAtoms.Scattering.SweptFlight A₁ A₂ r₁ r₂ W (t n) σ ρ₀ ρ' φ₁ φ₂ a b →
          a 0 = PhyslibColdAtoms.Scattering.extend (a₂ n 0) →
            PhyslibColdAtoms.Scattering.sizeOf₂
                (b ρ' - PhyslibColdAtoms.Scattering.extend (b₂ n ρ')) ≤
              PhyslibColdAtoms.Scattering.offBy B X K Y * PhyslibColdAtoms.Scattering.sizeOf₂ x + ε
```

Hypotheses:

- `Q : PhyslibColdAtoms.Scattering.Sequence A₁ A₂ r₁ r₂ B X K Y σ ρ₀ ρ' D`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `hx : ∀ (i : Fin 2 × Fin 2), ∀ᵐ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), κ ∉ D → ↑↑(x i) κ = 0`
- `h : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a₂ n) (b₂ n)`
- `start : Filter.Tendsto (fun n => ‖a₂ n 0 - PhyslibColdAtoms.Scattering.freeStart A₁ A₂ (t n) x‖) Filter.atTop (nhds 0)`
- `hε : 0 < ε`

### `PhyslibColdAtoms.Scattering.Sequence.offBy_nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.Sequence.offBy_nonneg {ρ₁ ρ₂ : Type}
  {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {B X K Y σ ρ₀ ρ' : ℝ}
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (Q : PhyslibColdAtoms.Scattering.Sequence A₁ A₂ r₁ r₂ B X K Y σ ρ₀ ρ' D) :
  0 ≤ PhyslibColdAtoms.Scattering.offBy B X K Y
```

Hypotheses:

- `Q : PhyslibColdAtoms.Scattering.Sequence A₁ A₂ r₁ r₂ B X K Y σ ρ₀ ρ' D`

### `PhyslibColdAtoms.Scattering.Sequence.near`

The lasers whose phase wanders are near ideal.

```lean
theorem PhyslibColdAtoms.Scattering.Sequence.near {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁]
  [DecidableEq ρ₂] {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ}
  {B X K Y σ ρ₀ ρ' : ℝ}
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (Q : PhyslibColdAtoms.Scattering.Sequence A₁ A₂ r₁ r₂ B X K Y σ ρ₀ ρ' D) :
  (⋯.sweptLasers Y).Near (⋯.sweptLasers Y) D σ ρ₀ ρ' (PhyslibColdAtoms.Scattering.offBy B X K Y)
```

Hypotheses:

- `Q : PhyslibColdAtoms.Scattering.Sequence A₁ A₂ r₁ r₂ B X K Y σ ρ₀ ρ' D`

### `PhyslibColdAtoms.Scattering.eventually_few_lost`

**Most pairs stay in the two states and keep the selected momenta.** The others are a part of the order `Z²`.

```lean
theorem PhyslibColdAtoms.Scattering.eventually_few_lost {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  [DecidableEq ρ₁] [DecidableEq ρ₂] {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {r₁ : ρ₁ → ℤ}
  {r₂ : ρ₂ → ℤ} {B X K Y σ ρ₀ ρ' : ℝ}
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (Q : PhyslibColdAtoms.Scattering.Sequence A₁ A₂ r₁ r₂ B X K Y σ ρ₀ ρ' D) {t : ℕ → ℝ}
  (ht : Filter.Tendsto t Filter.atTop Filter.atTop) {φ₁ φ₂ : ℝ} (mD : MeasurableSet D)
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
  (f0 : 0 < PhyslibColdAtoms.Scattering.sizeOf₂ f) {Z : ℝ}
  (hZ : PhyslibColdAtoms.Scattering.offBy B X K Y < Z)
  {a₂ b₂ :
    ℕ →
      ℝ →
        Fin 2 × Fin 2 →
          ↥(PhyslibColdAtoms.Scattering.Packet
              (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                PhyslibColdAtoms.Scattering.Space3))}
  (h : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a₂ n) (b₂ n))
  (start :
    Filter.Tendsto (fun n => ‖a₂ n 0 - PhyslibColdAtoms.Scattering.freeStart A₁ A₂ (t n) f‖)
      Filter.atTop (nhds 0)) :
  ∀ᶠ (n : ℕ) in Filter.atTop,
    ∀ {d₁ d₂ : PhyslibColdAtoms.Scattering.Drift}
      {a b :
        ℝ →
          (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
            ↥(PhyslibColdAtoms.Scattering.Packet
                (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                  PhyslibColdAtoms.Scattering.Space3))},
      (d₁.both d₂).Within A₁ A₂ Y →
        PhyslibColdAtoms.Scattering.SweptFlight A₁ A₂ r₁ r₂ (d₁.both d₂) (t n) σ ρ₀ ρ' φ₁ φ₂ a b →
          a 0 = PhyslibColdAtoms.Scattering.extend (a₂ n 0) →
            PhyslibColdAtoms.Scattering.sizeOf₂ f ^ 2 -
                  ∑ i, ‖b ρ' (PhyslibColdAtoms.Scattering.rung₂ i)‖ ^ 2 ≤
                Z ^ 2 * PhyslibColdAtoms.Scattering.sizeOf₂ f ^ 2 ∧
              ∑ i,
                  PhyslibColdAtoms.Scattering.countIn Dᶜ
                    (b ρ' (PhyslibColdAtoms.Scattering.rung₂ i)) ≤
                Z ^ 2 * PhyslibColdAtoms.Scattering.sizeOf₂ f ^ 2
```

Hypotheses:

- `Q : PhyslibColdAtoms.Scattering.Sequence A₁ A₂ r₁ r₂ B X K Y σ ρ₀ ρ' D`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `mD : MeasurableSet D`
- `hf : ∀ (i : Fin 2 × Fin 2), ∀ᵐ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), κ ∉ D → ↑↑(f i) κ = 0`
- `f0 : 0 < PhyslibColdAtoms.Scattering.sizeOf₂ f`
- `hZ : PhyslibColdAtoms.Scattering.offBy B X K Y < Z`
- `h : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a₂ n) (b₂ n)`
- `start : Filter.Tendsto (fun n => ‖a₂ n 0 - PhyslibColdAtoms.Scattering.freeStart A₁ A₂ (t n) f‖) Filter.atTop (nhds 0)`
