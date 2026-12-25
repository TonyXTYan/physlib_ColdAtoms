# A pair in lasers whose phase wanders

Module `PhyslibColdAtoms.Scattering.SweptFlight`, source [`PhyslibColdAtoms/Scattering/SweptFlight.lean`](../../../PhyslibColdAtoms/Scattering/SweptFlight.lean).

## Overview

The two atoms of a pair fly through their mirror and splitting pulses as in `LadderFlight`, but the phase of each of the four pulses wanders. This file compares them with the pair that has the same start and
lasers without a wander.

## Key results

* `Wander` : how far the laser phases of the four pulses are off, as functions of time.
* `SweptFlight` : the flight of the pair. `exists_sweptFlight` and `SweptFlight.unique` : every start has exactly one.
* `SweptFlight.sizeOf₂_sub_le` : **a wander of at most `θ` moves at most the part `4 K θ` of the amplitude**, with the largest strength times the duration `K` of a pulse.
* `SweptFlight.abs_count_sub_le` : **each count changes by at most the part `8 K θ` of the pairs.**

## Hypotheses

Those of `LadderFlight`, without the constant laser phase. The bounds hold at every flight time and for any number of further rungs. They are of first order in `θ`.

## A. The four pulses

### `PhyslibColdAtoms.Scattering.FlyingAtom.mirrorSwept`

The mirror pulse with the wander `ϑ` of the laser phase.

```lean
def PhyslibColdAtoms.Scattering.FlyingAtom.mirrorSwept.{u_1} {ρ : Type u_1}
  (A : PhyslibColdAtoms.Scattering.FlyingAtom) (rung : ρ → ℤ) (ϑ : ℝ → ℝ) :
  PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ) PhyslibColdAtoms.Scattering.Space3
```

Definition:

```lean
noncomputable def FlyingAtom.mirrorSwept {ρ : Type*} (A : FlyingAtom) (rung : ρ → ℤ) (ϑ : ℝ → ℝ) : Lasers (Fin 2 ⊕ ρ) Space3 :=
  swept (A.rungEnergy rung) rung A.mirror 0 A.mirrorProfile A.χ ϑ
```

### `PhyslibColdAtoms.Scattering.FlyingAtom.splitSwept`

The splitting pulse with the laser phase `φ` and the wander `ϑ`.

```lean
def PhyslibColdAtoms.Scattering.FlyingAtom.splitSwept.{u_1} {ρ : Type u_1}
  (A : PhyslibColdAtoms.Scattering.FlyingAtom) (rung : ρ → ℤ) (φ : ℝ) (ϑ : ℝ → ℝ) :
  PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ) PhyslibColdAtoms.Scattering.Space3
```

Definition:

```lean
noncomputable def FlyingAtom.splitSwept {ρ : Type*} (A : FlyingAtom) (rung : ρ → ℤ) (φ : ℝ) (ϑ : ℝ → ℝ) : Lasers (Fin 2 ⊕ ρ) Space3 :=
  swept (A.rungEnergy rung) rung A.split (A.mirror.duration + A.delay) A.splitProfile (φ + A.freq * A.delay) ϑ
```

### `PhyslibColdAtoms.Scattering.Wander`

**How far the laser phases of the four pulses are off**, as functions of time.

```lean
structure PhyslibColdAtoms.Scattering.Wander : Type
```

Definition:

```lean
structure Wander where
  mirror₁ : ℝ → ℝ
  mirror₂ : ℝ → ℝ
  split₁ : ℝ → ℝ
  split₂ : ℝ → ℝ
```

### `PhyslibColdAtoms.Scattering.Wander.Within`

The phases change continuously, and are off by at most `θ` during the pulses.

```lean
structure PhyslibColdAtoms.Scattering.Wander.Within (W : PhyslibColdAtoms.Scattering.Wander)
  (A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom) (θ : ℝ) : Prop
```

Definition:

```lean
structure Wander.Within (W : Wander) (A₁ A₂ : FlyingAtom) (θ : ℝ) : Prop where
  cont : Continuous W.mirror₁ ∧ Continuous W.mirror₂ ∧ Continuous W.split₁ ∧ Continuous W.split₂
  mirror₁_le : ∀ s ∈ Ico (0 : ℝ) (0 + A₁.mirror.duration), |W.mirror₁ s| ≤ θ
  mirror₂_le : ∀ s ∈ Ico (0 : ℝ) (0 + A₂.mirror.duration), |W.mirror₂ s| ≤ θ
  split₁_le : ∀ s ∈ Ico (A₁.mirror.duration + A₁.delay) (A₁.mirror.duration + A₁.delay + A₁.split.duration), |W.split₁ s| ≤ θ
  split₂_le : ∀ s ∈ Ico (A₂.mirror.duration + A₂.delay) (A₂.mirror.duration + A₂.delay + A₂.split.duration), |W.split₂ s| ≤ θ
```

### `PhyslibColdAtoms.Scattering.Wander.ofFrequency`

**Laser frequencies that are off** by the functions `ν` of time, one for each pulse. Each laser has its right phase in the middle of its pulse.

```lean
def PhyslibColdAtoms.Scattering.Wander.ofFrequency (A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom)
  (ν : Fin 4 → ℝ → ℝ) : PhyslibColdAtoms.Scattering.Wander
```

Definition:

```lean
noncomputable def Wander.ofFrequency (A₁ A₂ : FlyingAtom) (ν : Fin 4 → ℝ → ℝ) : Wander where
  mirror₁ := driftPhase (ν 0) (0 + A₁.mirror.duration / 2)
  mirror₂ := driftPhase (ν 1) (0 + A₂.mirror.duration / 2)
  split₁ := driftPhase (ν 2) (A₁.mirror.duration + A₁.delay + A₁.split.duration / 2)
  split₂ := driftPhase (ν 3) (A₂.mirror.duration + A₂.delay + A₂.split.duration / 2)
```

### `PhyslibColdAtoms.Scattering.Wander.ofFrequency_within`

**Frequencies that are off by at most `N`** in pulses that last at most `d` keep the phases within `N d/2`.

```lean
theorem PhyslibColdAtoms.Scattering.Wander.ofFrequency_within
  {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {ν : Fin 4 → ℝ → ℝ}
  (cν : ∀ (i : Fin 4), Continuous (ν i)) {N d : ℝ} (N0 : 0 ≤ N)
  (hν : ∀ (i : Fin 4) (s : ℝ), |ν i s| ≤ N) (d₁ : A₁.mirror.duration ≤ d)
  (d₂ : A₂.mirror.duration ≤ d) (d₃ : A₁.split.duration ≤ d) (d₄ : A₂.split.duration ≤ d) :
  (PhyslibColdAtoms.Scattering.Wander.ofFrequency A₁ A₂ ν).Within A₁ A₂ (N * (d / 2))
```

Hypotheses:

- `cν : ∀ (i : Fin 4), Continuous (ν i)`
- `N0 : 0 ≤ N`
- `hν : ∀ (i : Fin 4) (s : ℝ), |ν i s| ≤ N`
- `d₁ : A₁.mirror.duration ≤ d`
- `d₂ : A₂.mirror.duration ≤ d`
- `d₃ : A₁.split.duration ≤ d`
- `d₄ : A₂.split.duration ≤ d`

## B. The flight

### `PhyslibColdAtoms.Scattering.SweptFlight`

**The two atoms of a pair fly through pulses whose laser phases wander.**

```lean
structure PhyslibColdAtoms.Scattering.SweptFlight.{u_1, u_2} {ρ₁ : Type u_1} {ρ₂ : Type u_2} [Fintype ρ₁]
  [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂] (A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom)
  (r₁ : ρ₁ → ℤ) (r₂ : ρ₂ → ℤ) (W : PhyslibColdAtoms.Scattering.Wander) (t σ ρ₀ ρ₁' φ₁ φ₂ : ℝ)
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
structure SweptFlight (A₁ A₂ : FlyingAtom) (r₁ : ρ₁ → ℤ) (r₂ : ρ₂ → ℤ) (W : Wander) (t σ ρ₀ ρ₁' φ₁ φ₂ : ℝ) (a b : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)) : Prop where
  mirror : (pairLasers (A₁.mirrorSwept r₁ W.mirror₁) (A₂.mirrorSwept r₂ W.mirror₂)).Moves t 0 σ a
  split : (pairLasers (A₁.splitSwept r₁ φ₁ W.split₁) (A₂.splitSwept r₂ φ₂ W.split₂)).Moves (2 * t) ρ₀ ρ₁' b
  flight : ∀ n, b ρ₀ n = mult (fun κ => ph (-(t * (pairLasers (A₁.mirrorLadder r₁) (A₂.mirrorLadder r₂)).energy n κ))) (a σ n)
```

### `PhyslibColdAtoms.Scattering.pair_symm`

The strengths of a pair change alike for a step and for the step back.

```lean
theorem PhyslibColdAtoms.Scattering.pair_symm.{u_1, u_2, u_3, u_4} {ρ₁ : Type u_1} {ρ₂ : Type u_2}
  [DecidableEq ρ₁] [DecidableEq ρ₂] {S₁ : Type u_3} {S₂ : Type u_4}
  {L₁ L₁' : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ₁) S₁}
  {L₂ L₂' : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ₂) S₂} {s : ℝ}
  (h₁ :
    ∀ (i j : Fin 2 ⊕ ρ₁),
      ‖L₁.strength i j s - L₁'.strength i j s‖ = ‖L₁.strength j i s - L₁'.strength j i s‖)
  (h₂ :
    ∀ (i j : Fin 2 ⊕ ρ₂),
      ‖L₂.strength i j s - L₂'.strength i j s‖ = ‖L₂.strength j i s - L₂'.strength j i s‖)
  (i j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) :
  ‖(PhyslibColdAtoms.Scattering.pairLasers L₁ L₂).strength i j s -
        (PhyslibColdAtoms.Scattering.pairLasers L₁' L₂').strength i j s‖ =
    ‖(PhyslibColdAtoms.Scattering.pairLasers L₁ L₂).strength j i s -
        (PhyslibColdAtoms.Scattering.pairLasers L₁' L₂').strength j i s‖
```

Hypotheses:

- `h₁ : ∀ (i j : Fin 2 ⊕ ρ₁), ‖L₁.strength i j s - L₁'.strength i j s‖ = ‖L₁.strength j i s - L₁'.strength j i s‖`
- `h₂ : ∀ (i j : Fin 2 ⊕ ρ₂), ‖L₂.strength i j s - L₂'.strength i j s‖ = ‖L₂.strength j i s - L₂'.strength j i s‖`

### `PhyslibColdAtoms.Scattering.Lasers.Near`

**Two lasers that are nearly alike in a pulse** from the time `s₀` on: at each rung their strengths differ by at most `θ m`.

```lean
structure PhyslibColdAtoms.Scattering.Lasers.Near.{u_3, u_4} {S : Type u_3} {ι : Type u_4} [Fintype ι]
  (L L' : PhyslibColdAtoms.Scattering.Lasers ι S) (P : PhyslibQuantumMechanics.Bragg.PulseShape)
  (s₀ θ m : ℝ) : Prop
```

Definition:

```lean
structure Lasers.Near {S ι : Type*} [Fintype ι] (L L' : Lasers ι S) (P : PulseShape) (s₀ θ m : ℝ) : Prop where
  energy : L'.energy = L.energy
  profile : L'.profile = L.profile
  hermitian : L.Hermitian
  hermitian' : L'.Hermitian
  nonneg : 0 ≤ m
  col : ∀ j s, ∑ i, ‖L.strength i j s - L'.strength i j s‖ ≤ θ * (m * if s ∈ Ico s₀ (s₀ + P.duration) then 1 else 0)
  symm : ∀ i j s, ‖L.strength i j s - L'.strength i j s‖ = ‖L.strength j i s - L'.strength j i s‖
```

### `PhyslibColdAtoms.Scattering.swept_near`

```lean
theorem PhyslibColdAtoms.Scattering.swept_near.{u_1, u_3} {ρ₁ : Type u_1} [Fintype ρ₁] {r₁ : ρ₁ → ℤ}
  {S : Type u_3} (energy : Fin 2 ⊕ ρ₁ → S → ℝ)
  (hr : Function.Injective (PhyslibColdAtoms.Scattering.rungs r₁))
  {P : PhyslibQuantumMechanics.Bragg.PulseShape} {m m' θ s₀ : ℝ}
  (G : PhyslibColdAtoms.Scattering.Gentle P m m') (g : S → ℝ) (φ : ℝ) {ϑ : ℝ → ℝ}
  (hϑ : ∀ s ∈ Set.Ico s₀ (s₀ + P.duration), |ϑ s| ≤ θ) :
  (PhyslibColdAtoms.Scattering.swept energy r₁ P s₀ g φ ϑ).Near
    (PhyslibColdAtoms.Scattering.ladder energy r₁ P s₀ g φ) P s₀ θ m
```

Hypotheses:

- `hr : Function.Injective (PhyslibColdAtoms.Scattering.rungs r₁)`
- `G : PhyslibColdAtoms.Scattering.Gentle P m m'`
- `hϑ : ∀ s ∈ Set.Ico s₀ (s₀ + P.duration), |ϑ s| ≤ θ`

### `PhyslibColdAtoms.Scattering.pair_pulse_sub_le`

One pulse on each atom of a pair, for two choices of the lasers that are nearly alike.

```lean
theorem PhyslibColdAtoms.Scattering.pair_pulse_sub_le.{u_1, u_2, u_3, u_4} {ρ₁ : Type u_1} {ρ₂ : Type u_2}
  [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂] {B K : ℝ} {S₁ : Type u_3}
  {S₂ : Type u_4} [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁]
  [MeasurableSpace S₁] [BorelSpace S₁] [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂]
  [FiniteDimensional ℝ S₂] [MeasurableSpace S₂] [BorelSpace S₂]
  {L₁ L₁' : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ₁) S₁}
  {L₂ L₂' : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ₂) S₂}
  {P₁ P₂ : PhyslibQuantumMechanics.Bragg.PulseShape} {m₁ m₂ s₁ s₂ θ : ℝ}
  (n₁ : L₁.Near L₁' P₁ s₁ θ m₁) (n₂ : L₂.Near L₂' P₂ s₂ θ m₂) (θ0 : 0 ≤ θ) {A : ℝ} (B0 : 0 ≤ B)
  (hR : (PhyslibColdAtoms.Scattering.pairLasers L₁ L₂).Regular A B)
  (hR' : (PhyslibColdAtoms.Scattering.pairLasers L₁' L₂').Regular A B) {T u₀ u₁ : ℝ} (hu : u₀ ≤ u₁)
  {a a' :
    ℝ →
      (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
        ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both S₁ S₂))}
  (ha : (PhyslibColdAtoms.Scattering.pairLasers L₁ L₂).Moves T u₀ u₁ a)
  (ha' : (PhyslibColdAtoms.Scattering.pairLasers L₁' L₂').Moves T u₀ u₁ a')
  (k₁ : B * (m₁ * P₁.duration) ≤ K) (k₂ : B * (m₂ * P₂.duration) ≤ K) :
  PhyslibColdAtoms.Scattering.sizeOf₂ (a u₁ - a' u₁) ≤
    PhyslibColdAtoms.Scattering.sizeOf₂ (a u₀ - a' u₀) +
      2 * K * θ * PhyslibColdAtoms.Scattering.sizeOf₂ (a' u₀)
```

Hypotheses:

- `[FiniteDimensional ℝ S₁]`
- `[BorelSpace S₁]`
- `[FiniteDimensional ℝ S₂]`
- `[BorelSpace S₂]`
- `n₁ : L₁.Near L₁' P₁ s₁ θ m₁`
- `n₂ : L₂.Near L₂' P₂ s₂ θ m₂`
- `θ0 : 0 ≤ θ`
- `B0 : 0 ≤ B`
- `hR : (PhyslibColdAtoms.Scattering.pairLasers L₁ L₂).Regular A B`
- `hR' : (PhyslibColdAtoms.Scattering.pairLasers L₁' L₂').Regular A B`
- `hu : u₀ ≤ u₁`
- `ha : (PhyslibColdAtoms.Scattering.pairLasers L₁ L₂).Moves T u₀ u₁ a`
- `ha' : (PhyslibColdAtoms.Scattering.pairLasers L₁' L₂').Moves T u₀ u₁ a'`
- `k₁ : B * (m₁ * P₁.duration) ≤ K`
- `k₂ : B * (m₂ * P₂.duration) ≤ K`

### `PhyslibColdAtoms.Scattering.sweeps_regular`

The lasers with a wander are regular, with the bounds of those without one.

```lean
theorem PhyslibColdAtoms.Scattering.sweeps_regular.{u_1, u_2} {ρ₁ : Type u_1} {ρ₂ : Type u_2}
  [DecidableEq ρ₁] [DecidableEq ρ₂] {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {r₁ : ρ₁ → ℤ}
  {r₂ : ρ₂ → ℤ} {B X K : ℝ} (c₁ : A₁.Careful r₁ B X K) (c₂ : A₂.Careful r₂ B X K) (φ₁ φ₂ : ℝ)
  (W : PhyslibColdAtoms.Scattering.Wander) :
  ∃ M,
    0 ≤ M ∧
      ((PhyslibColdAtoms.Scattering.pairLasers (A₁.mirrorSwept r₁ W.mirror₁)
                (A₂.mirrorSwept r₂ W.mirror₂)).Regular
            M B ∧
          (PhyslibColdAtoms.Scattering.pairLasers (A₁.splitSwept r₁ φ₁ W.split₁)
                (A₂.splitSwept r₂ φ₂ W.split₂)).Regular
            M B) ∧
        (PhyslibColdAtoms.Scattering.pairLasers (A₁.mirrorLadder r₁) (A₂.mirrorLadder r₂)).Regular M
            B ∧
          (PhyslibColdAtoms.Scattering.pairLasers (A₁.splitLadder r₁ φ₁)
                (A₂.splitLadder r₂ φ₂)).Regular
            M B
```

Hypotheses:

- `c₁ : A₁.Careful r₁ B X K`
- `c₂ : A₂.Careful r₂ B X K`

### `PhyslibColdAtoms.Scattering.exists_sweptFlight`

**Every start has a flight through lasers whose phase wanders.**

```lean
theorem PhyslibColdAtoms.Scattering.exists_sweptFlight.{u_1, u_2} {ρ₁ : Type u_1} {ρ₂ : Type u_2}
  [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂]
  {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {B X K : ℝ}
  (c₁ : A₁.Careful r₁ B X K) (c₂ : A₂.Careful r₂ B X K) {W : PhyslibColdAtoms.Scattering.Wander}
  {θ : ℝ} (hW : W.Within A₁ A₂ θ) (t : ℝ) {σ ρ₀ ρ' : ℝ} (hσ : 0 ≤ σ) (hρ : ρ₀ ≤ ρ') (φ₁ φ₂ : ℝ)
  (x :
    (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))) :
  ∃ a b, PhyslibColdAtoms.Scattering.SweptFlight A₁ A₂ r₁ r₂ W t σ ρ₀ ρ' φ₁ φ₂ a b ∧ a 0 = x
```

Hypotheses:

- `c₁ : A₁.Careful r₁ B X K`
- `c₂ : A₂.Careful r₂ B X K`
- `hW : W.Within A₁ A₂ θ`
- `hσ : 0 ≤ σ`
- `hρ : ρ₀ ≤ ρ'`

### `PhyslibColdAtoms.Scattering.SweptFlight.unique`

**It has only one.**

```lean
theorem PhyslibColdAtoms.Scattering.SweptFlight.unique.{u_1, u_2} {ρ₁ : Type u_1} {ρ₂ : Type u_2}
  [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂]
  {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {B X K : ℝ}
  (c₁ : A₁.Careful r₁ B X K) (c₂ : A₂.Careful r₂ B X K) {W : PhyslibColdAtoms.Scattering.Wander}
  {t σ ρ₀ ρ' φ₁ φ₂ : ℝ} (hσ : 0 ≤ σ)
  {a b a' b' :
    ℝ →
      (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (h : PhyslibColdAtoms.Scattering.SweptFlight A₁ A₂ r₁ r₂ W t σ ρ₀ ρ' φ₁ φ₂ a b)
  (h' : PhyslibColdAtoms.Scattering.SweptFlight A₁ A₂ r₁ r₂ W t σ ρ₀ ρ' φ₁ φ₂ a' b')
  (h0 : a 0 = a' 0) : (∀ s ∈ Set.Icc 0 σ, a s = a' s) ∧ ∀ s ∈ Set.Icc ρ₀ ρ', b s = b' s
```

Hypotheses:

- `c₁ : A₁.Careful r₁ B X K`
- `c₂ : A₂.Careful r₂ B X K`
- `hσ : 0 ≤ σ`
- `h : PhyslibColdAtoms.Scattering.SweptFlight A₁ A₂ r₁ r₂ W t σ ρ₀ ρ' φ₁ φ₂ a b`
- `h' : PhyslibColdAtoms.Scattering.SweptFlight A₁ A₂ r₁ r₂ W t σ ρ₀ ρ' φ₁ φ₂ a' b'`
- `h0 : a 0 = a' 0`

### `PhyslibColdAtoms.Scattering.SweptFlight.sizeOf₂_sub_le`

**What a wander of the laser phases does to a pair.** The pair with the wander `W`, at most `θ` during the pulses, and the one without a wander start alike. After both pulses their amplitudes differ by
at most the part `4 K θ` of the whole.

```lean
theorem PhyslibColdAtoms.Scattering.SweptFlight.sizeOf₂_sub_le.{u_1, u_2} {ρ₁ : Type u_1} {ρ₂ : Type u_2}
  [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂]
  {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {B X K : ℝ}
  {W : PhyslibColdAtoms.Scattering.Wander} {θ t σ ρ₀ ρ' φ₁ φ₂ : ℝ}
  {a b a' b' :
    ℝ →
      (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (c₁ : A₁.Careful r₁ B X K) (c₂ : A₂.Careful r₂ B X K) (θ0 : 0 ≤ θ) (hW : W.Within A₁ A₂ θ)
  (hσ : 0 ≤ σ) (hρ : ρ₀ ≤ ρ')
  (h : PhyslibColdAtoms.Scattering.SweptFlight A₁ A₂ r₁ r₂ W t σ ρ₀ ρ' φ₁ φ₂ a b)
  (h' : PhyslibColdAtoms.Scattering.LadderFlight A₁ A₂ r₁ r₂ t σ ρ₀ ρ' φ₁ φ₂ a' b')
  (same : a 0 = a' 0) :
  PhyslibColdAtoms.Scattering.sizeOf₂ (b ρ' - b' ρ') ≤
      4 * K * θ * PhyslibColdAtoms.Scattering.sizeOf₂ (a' 0) ∧
    PhyslibColdAtoms.Scattering.sizeOf₂ (b ρ') ≤ PhyslibColdAtoms.Scattering.sizeOf₂ (a' 0) ∧
      PhyslibColdAtoms.Scattering.sizeOf₂ (b' ρ') ≤ PhyslibColdAtoms.Scattering.sizeOf₂ (a' 0)
```

Hypotheses:

- `c₁ : A₁.Careful r₁ B X K`
- `c₂ : A₂.Careful r₂ B X K`
- `θ0 : 0 ≤ θ`
- `hW : W.Within A₁ A₂ θ`
- `hσ : 0 ≤ σ`
- `hρ : ρ₀ ≤ ρ'`
- `h : PhyslibColdAtoms.Scattering.SweptFlight A₁ A₂ r₁ r₂ W t σ ρ₀ ρ' φ₁ φ₂ a b`
- `h' : PhyslibColdAtoms.Scattering.LadderFlight A₁ A₂ r₁ r₂ t σ ρ₀ ρ' φ₁ φ₂ a' b'`
- `same : a 0 = a' 0`

### `PhyslibColdAtoms.Scattering.SweptFlight.abs_count_sub_le`

**Each count changes by at most the part `8 K θ`** of the pairs that start.

```lean
theorem PhyslibColdAtoms.Scattering.SweptFlight.abs_count_sub_le.{u_1, u_2} {ρ₁ : Type u_1} {ρ₂ : Type u_2}
  [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂]
  {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {B X K : ℝ}
  {W : PhyslibColdAtoms.Scattering.Wander} {θ t σ ρ₀ ρ' φ₁ φ₂ : ℝ}
  {a b a' b' :
    ℝ →
      (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (c₁ : A₁.Careful r₁ B X K) (c₂ : A₂.Careful r₂ B X K) (θ0 : 0 ≤ θ) (hW : W.Within A₁ A₂ θ)
  (hσ : 0 ≤ σ) (hρ : ρ₀ ≤ ρ')
  (h : PhyslibColdAtoms.Scattering.SweptFlight A₁ A₂ r₁ r₂ W t σ ρ₀ ρ' φ₁ φ₂ a b)
  (h' : PhyslibColdAtoms.Scattering.LadderFlight A₁ A₂ r₁ r₂ t σ ρ₀ ρ' φ₁ φ₂ a' b')
  (same : a 0 = a' 0)
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (mD : MeasurableSet D) (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) :
  |PhyslibColdAtoms.Scattering.countIn D (b ρ' j) -
        PhyslibColdAtoms.Scattering.countIn D (b' ρ' j)| ≤
    2 * (4 * K * θ) * PhyslibColdAtoms.Scattering.sizeOf₂ (a' 0) ^ 2
```

Hypotheses:

- `c₁ : A₁.Careful r₁ B X K`
- `c₂ : A₂.Careful r₂ B X K`
- `θ0 : 0 ≤ θ`
- `hW : W.Within A₁ A₂ θ`
- `hσ : 0 ≤ σ`
- `hρ : ρ₀ ≤ ρ'`
- `h : PhyslibColdAtoms.Scattering.SweptFlight A₁ A₂ r₁ r₂ W t σ ρ₀ ρ' φ₁ φ₂ a b`
- `h' : PhyslibColdAtoms.Scattering.LadderFlight A₁ A₂ r₁ r₂ t σ ρ₀ ρ' φ₁ φ₂ a' b'`
- `same : a 0 = a' 0`
- `mD : MeasurableSet D`
