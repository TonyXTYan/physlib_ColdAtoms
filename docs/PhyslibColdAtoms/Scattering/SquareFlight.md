# Pulse errors cost `S` only their square

Module `PhyslibColdAtoms.Scattering.SquareFlight`, source [`PhyslibColdAtoms/Scattering/SquareFlight.lean`](../../../PhyslibColdAtoms/Scattering/SquareFlight.lean).

## Overview

Real pulses also reach other rungs of the momentum ladder, and their laser phases may wander. After both pulses the amplitudes of a pair then differ from the ideal ones by a part of at most `Z`. This alone could cost `S` a
part of the order `Z`. But the lasers of one atom never change what the outcome of the other atom says about the pair at the start. So `S` is that of four vectors at the start, two for each atom, which are off by
at most the order `Z`. Near `2√2` such vectors lose only the order `Z²`.

## Key results

* `eventually_swept_close` : how far the amplitudes on all rungs are off.
* `eventually_square` : **`S > 2√2 - δ` for `Z² ≤ δ/50`**, for `S` from the mean counts over all trials.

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

### `PhyslibColdAtoms.Scattering.eventually_start_close`

A start `u` that ends as the pair with the numbers `c` for its outcomes is near the start `q` that does so for ideal pulses.

```lean
theorem PhyslibColdAtoms.Scattering.eventually_start_close {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  [DecidableEq ρ₁] [DecidableEq ρ₂] {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {r₁ : ρ₁ → ℤ}
  {r₂ : ρ₂ → ℤ} {B X K Y σ ρ₀ ρ' : ℝ}
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (Q : PhyslibColdAtoms.Scattering.Sequence A₁ A₂ r₁ r₂ B X K Y σ ρ₀ ρ' D) {t : ℕ → ℝ}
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
  (f0 : 0 < PhyslibColdAtoms.Scattering.sizeOf₂ f) {Z : ℝ}
  (hZ : PhyslibColdAtoms.Scattering.offBy B X K Y < Z)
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
      ∀ {d₁ d₂ : PhyslibColdAtoms.Scattering.Drift}
        {a b a' b' :
          ℝ →
            (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
              ↥(PhyslibColdAtoms.Scattering.Packet
                  (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                    PhyslibColdAtoms.Scattering.Space3))},
        (d₁.both d₂).Within A₁ A₂ Y →
          PhyslibColdAtoms.Scattering.SweptFlight A₁ A₂ r₁ r₂ (d₁.both d₂) (t n) σ ρ₀ ρ' φ₁ φ₂ a b →
            PhyslibColdAtoms.Scattering.SweptFlight A₁ A₂ r₁ r₂ (d₁.both d₂) (t n) σ ρ₀ ρ' φ₁ φ₂ a'
                b' →
              a 0 = PhyslibColdAtoms.Scattering.extend (a₂ n 0) →
                (∀ (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), b' ρ' j = c j • b ρ' j) →
                  ‖PhyslibColdAtoms.Scattering.asVector (a' 0) -
                        PhyslibColdAtoms.Scattering.startVector A₁ A₂ ρ₁ ρ₂ (t n) q‖ ≤
                    √(PhyslibColdAtoms.Scattering.sizeOf₂ f ^ 2 -
                          PhyslibColdAtoms.Scattering.sizeOf₂ q ^ 2) +
                      2 * Z * PhyslibColdAtoms.Scattering.sizeOf₂ f
```

Hypotheses:

- `Q : PhyslibColdAtoms.Scattering.Sequence A₁ A₂ r₁ r₂ B X K Y σ ρ₀ ρ' D`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `hf : ∀ (i : Fin 2 × Fin 2), ∀ᵐ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), κ ∉ D → ↑↑(f i) κ = 0`
- `hq : ∀ (i : Fin 2 × Fin 2), ∀ᵐ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), κ ∉ D → ↑↑(q i) κ = 0`
- `f0 : 0 < PhyslibColdAtoms.Scattering.sizeOf₂ f`
- `hZ : PhyslibColdAtoms.Scattering.offBy B X K Y < Z`
- `h : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a₂ n) (b₂ n)`
- `start : Filter.Tendsto (fun n => ‖a₂ n 0 - PhyslibColdAtoms.Scattering.freeStart A₁ A₂ (t n) f‖) Filter.atTop (nhds 0)`
- `h' : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a₃ n) (b₃ n)`
- `start' : ∀ (n : ℕ), a₃ n 0 = PhyslibColdAtoms.Scattering.freeStart A₁ A₂ (t n) q`
- `hc : ∀ (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), ‖c j‖ ≤ 1`
- `cs : ∀ (i : Fin 2 × Fin 2), c (PhyslibColdAtoms.Scattering.rung₂ i) = s i`
- `lim : Filter.Tendsto (fun n => PhyslibColdAtoms.Scattering.sizeOf₂ ((fun i => s i • b₂ n ρ' i) - b₃ n ρ') ^ 2) Filter.atTop (nhds (PhyslibColdAtoms.Scattering.sizeOf₂ f ^ 2 - PhyslibColdAtoms.Scattering.sizeOf₂ q ^ 2))`
