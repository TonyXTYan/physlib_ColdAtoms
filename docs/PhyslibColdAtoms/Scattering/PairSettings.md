# The outcome of one atom doesn't depend on the laser phase of the other

Module `PhyslibColdAtoms.Scattering.PairSettings`, source [`PhyslibColdAtoms/Scattering/PairSettings.lean`](../../../PhyslibColdAtoms/Scattering/PairSettings.lean).

## Overview

The two atoms of a pair fly through a mirror pulse and a splitting pulse each. Their motion is that of the first atom followed by that of the second one, so what is read off from the first atom at the end is the same as
something read off from the pair at its start, whatever the lasers of the second atom do. The operations on the two atoms commute. The local
observable pulled back to the start is independent of the remote laser setting. This holds even for
an entangled pair and is compatible with a CHSH violation. Bell local causality would also require
the joint probabilities to factor given a shared variable whose distribution is independent of the
settings. The operator identities supply no such model.

## Key results

* `onFirst`, `onSecond` : operators that act on one atom of a pair. `onFirst_onSecond_comm` : they commute.
* `pushMap_pair` : **the push of a pair is a push of its first atom and one of its second atom.**
* `PairPulses.exists_outcome₁`, `PairPulses.exists_outcome₂` : **the outcome of one atom comes from a state at the start that doesn't depend on the lasers of the other atom.**

## Hypotheses

Real lasers (`Lasers.Hermitian`) that are switched on and off, with bounded strengths and profiles, and no force between the atoms during the pulses.

## A. Operators on one atom

### `PhyslibColdAtoms.Scattering.onFirst`

An operator that acts on the first index.

```lean
def PhyslibColdAtoms.Scattering.onFirst.{u_1, u_2, u_3} {P : Type u_1} [NormedAddCommGroup P]
  [NormedSpace ℂ P] {ι₁ : Type u_2} {ι₂ : Type u_3} [Fintype ι₁] (a : ι₁ → ι₁ → P →L[ℂ] P) :
  (ι₁ × ι₂ → P) →L[ℂ] ι₁ × ι₂ → P
```

Definition:

```lean
noncomputable def onFirst (a : ι₁ → ι₁ → P →L[ℂ] P) : (ι₁ × ι₂ → P) →L[ℂ] (ι₁ × ι₂ → P) := ContinuousLinearMap.pi fun i => ∑ j, a i.1 j ∘L ContinuousLinearMap.proj (j, i.2)
```

### `PhyslibColdAtoms.Scattering.onSecond`

An operator that acts on the second index.

```lean
def PhyslibColdAtoms.Scattering.onSecond.{u_1, u_2, u_3} {P : Type u_1} [NormedAddCommGroup P]
  [NormedSpace ℂ P] {ι₁ : Type u_2} {ι₂ : Type u_3} [Fintype ι₂] (b : ι₂ → ι₂ → P →L[ℂ] P) :
  (ι₁ × ι₂ → P) →L[ℂ] ι₁ × ι₂ → P
```

Definition:

```lean
noncomputable def onSecond (b : ι₂ → ι₂ → P →L[ℂ] P) : (ι₁ × ι₂ → P) →L[ℂ] (ι₁ × ι₂ → P) := ContinuousLinearMap.pi fun i => ∑ j, b i.2 j ∘L ContinuousLinearMap.proj (i.1, j)
```

### `PhyslibColdAtoms.Scattering.onFirst_apply`

```lean
theorem PhyslibColdAtoms.Scattering.onFirst_apply.{u_1, u_2, u_3} {P : Type u_1} [NormedAddCommGroup P]
  [NormedSpace ℂ P] {ι₁ : Type u_2} {ι₂ : Type u_3} [Fintype ι₁] (a : ι₁ → ι₁ → P →L[ℂ] P)
  (x : ι₁ × ι₂ → P) (i : ι₁ × ι₂) :
  (PhyslibColdAtoms.Scattering.onFirst a) x i = ∑ j, (a i.1 j) (x (j, i.2))
```

### `PhyslibColdAtoms.Scattering.onSecond_apply`

```lean
theorem PhyslibColdAtoms.Scattering.onSecond_apply.{u_1, u_2, u_3} {P : Type u_1} [NormedAddCommGroup P]
  [NormedSpace ℂ P] {ι₁ : Type u_2} {ι₂ : Type u_3} [Fintype ι₂] (b : ι₂ → ι₂ → P →L[ℂ] P)
  (x : ι₁ × ι₂ → P) (i : ι₁ × ι₂) :
  (PhyslibColdAtoms.Scattering.onSecond b) x i = ∑ j, (b i.2 j) (x (i.1, j))
```

### `PhyslibColdAtoms.Scattering.onFirst_onSecond_comm`

**What is done to one atom commutes with what is done to the other.**

```lean
theorem PhyslibColdAtoms.Scattering.onFirst_onSecond_comm.{u_1, u_2, u_3} {P : Type u_1}
  [NormedAddCommGroup P] [NormedSpace ℂ P] {ι₁ : Type u_2} {ι₂ : Type u_3} [Fintype ι₁] [Fintype ι₂]
  {a : ι₁ → ι₁ → P →L[ℂ] P} {b : ι₂ → ι₂ → P →L[ℂ] P}
  (h : ∀ (i j : ι₁) (k l : ι₂), Commute (a i j) (b k l)) :
  Commute (PhyslibColdAtoms.Scattering.onFirst a) (PhyslibColdAtoms.Scattering.onSecond b)
```

Hypotheses:

- `h : ∀ (i j : ι₁) (k l : ι₂), Commute (a i j) (b k l)`

### `PhyslibColdAtoms.Scattering.commute_smul_left`

```lean
theorem PhyslibColdAtoms.Scattering.commute_smul_left.{u_1} {P : Type u_1} [NormedAddCommGroup P]
  [NormedSpace ℂ P] {a b : P →L[ℂ] P} (h : Commute a b) (c : ℂ) : Commute (c • a) b
```

Hypotheses:

- `h : Commute a b`

## B. The pushes of the two atoms

### `PhyslibColdAtoms.Scattering.dark`

Lasers that are off, for an atom with the energies `E`.

```lean
def PhyslibColdAtoms.Scattering.dark.{u_5, u_6} {ι : Type u_5} {S : Type u_6} (E : ι → S → ℝ) :
  PhyslibColdAtoms.Scattering.Lasers ι S
```

Definition:

```lean
def dark {ι S : Type*} (E : ι → S → ℝ) : Lasers ι S := ⟨E, fun _ _ _ => 0, fun _ _ _ => 0⟩
```

### `PhyslibColdAtoms.Scattering.phase₁`

A phase that depends on the momentum of the first atom.

```lean
def PhyslibColdAtoms.Scattering.phase₁.{u_1, u_2} {S₁ : Type u_1} {S₂ : Type u_2}
  [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁]
  [BorelSpace S₁] [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
  [MeasurableSpace S₂] [BorelSpace S₂] (θ : S₁ → ℝ) :
  ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both S₁ S₂)) →L[ℂ]
    ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both S₁ S₂))
```

Definition:

```lean
noncomputable def phase₁ (θ : S₁ → ℝ) : Packet (Both S₁ S₂) →L[ℂ] Packet (Both S₁ S₂) := mult fun κ => ph (θ κ.fst)
```

### `PhyslibColdAtoms.Scattering.phase₂`

A phase that depends on the momentum of the second atom.

```lean
def PhyslibColdAtoms.Scattering.phase₂.{u_1, u_2} {S₁ : Type u_1} {S₂ : Type u_2}
  [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁]
  [BorelSpace S₁] [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
  [MeasurableSpace S₂] [BorelSpace S₂] (θ : S₂ → ℝ) :
  ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both S₁ S₂)) →L[ℂ]
    ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both S₁ S₂))
```

Definition:

```lean
noncomputable def phase₂ (θ : S₂ → ℝ) : Packet (Both S₁ S₂) →L[ℂ] Packet (Both S₁ S₂) := mult fun κ => ph (θ κ.snd)
```

### `PhyslibColdAtoms.Scattering.measurable_phase₁`

```lean
theorem PhyslibColdAtoms.Scattering.measurable_phase₁.{u_1, u_2} {S₁ : Type u_1} {S₂ : Type u_2}
  [MeasurableSpace S₁] [MeasurableSpace S₂] {θ : S₁ → ℝ} (h : Measurable θ) :
  Measurable fun κ => θ (WithLp.fst κ)
```

Hypotheses:

- `h : Measurable θ`

### `PhyslibColdAtoms.Scattering.measurable_phase₂`

```lean
theorem PhyslibColdAtoms.Scattering.measurable_phase₂.{u_1, u_2} {S₁ : Type u_1} {S₂ : Type u_2}
  [MeasurableSpace S₁] [MeasurableSpace S₂] {θ : S₂ → ℝ} (h : Measurable θ) :
  Measurable fun κ => θ (WithLp.snd κ)
```

Hypotheses:

- `h : Measurable θ`

### `PhyslibColdAtoms.Scattering.mult_comm'`

Multiplications commute.

```lean
theorem PhyslibColdAtoms.Scattering.mult_comm'.{u_5} {S : Type u_5} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {m m' : S → ℂ}
  (h : PhyslibColdAtoms.Scattering.Tame m) (h' : PhyslibColdAtoms.Scattering.Tame m') :
  Commute (PhyslibColdAtoms.Scattering.mult m) (PhyslibColdAtoms.Scattering.mult m')
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `h : PhyslibColdAtoms.Scattering.Tame m`
- `h' : PhyslibColdAtoms.Scattering.Tame m'`

### `PhyslibColdAtoms.Scattering.atPlace_comm`

Functions of the place commute.

```lean
theorem PhyslibColdAtoms.Scattering.atPlace_comm.{u_5} {S : Type u_5} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {g g' : S → ℂ}
  (h : PhyslibColdAtoms.Scattering.Tame g) (h' : PhyslibColdAtoms.Scattering.Tame g') (T T' : ℝ) :
  Commute (PhyslibColdAtoms.Scattering.atPlace g T) (PhyslibColdAtoms.Scattering.atPlace g' T')
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `h : PhyslibColdAtoms.Scattering.Tame g`
- `h' : PhyslibColdAtoms.Scattering.Tame g'`

### `PhyslibColdAtoms.Scattering.place₁_phase₂`

The place of the first atom commutes with the momentum of the second one.

```lean
theorem PhyslibColdAtoms.Scattering.place₁_phase₂.{u_1, u_2} {S₁ : Type u_1} {S₂ : Type u_2}
  [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁]
  [BorelSpace S₁] [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
  [MeasurableSpace S₂] [BorelSpace S₂] {g : S₁ → ℂ} (hg : PhyslibColdAtoms.Scattering.Tame g)
  (T : ℝ) {θ : S₂ → ℝ} (hθ : Measurable θ) :
  Commute (PhyslibColdAtoms.Scattering.atPlace (fun x => g (WithLp.fst x)) T)
    (PhyslibColdAtoms.Scattering.phase₂ θ)
```

Hypotheses:

- `[FiniteDimensional ℝ S₁]`
- `[BorelSpace S₁]`
- `[FiniteDimensional ℝ S₂]`
- `[BorelSpace S₂]`
- `hg : PhyslibColdAtoms.Scattering.Tame g`
- `hθ : Measurable θ`

### `PhyslibColdAtoms.Scattering.place₂_phase₁`

The place of the second atom commutes with the momentum of the first one.

```lean
theorem PhyslibColdAtoms.Scattering.place₂_phase₁.{u_1, u_2} {S₁ : Type u_1} {S₂ : Type u_2}
  [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁]
  [BorelSpace S₁] [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
  [MeasurableSpace S₂] [BorelSpace S₂] {g : S₂ → ℂ} (hg : PhyslibColdAtoms.Scattering.Tame g)
  (T : ℝ) {θ : S₁ → ℝ} (hθ : Measurable θ) :
  Commute (PhyslibColdAtoms.Scattering.atPlace (fun x => g (WithLp.snd x)) T)
    (PhyslibColdAtoms.Scattering.phase₁ θ)
```

Hypotheses:

- `[FiniteDimensional ℝ S₁]`
- `[BorelSpace S₁]`
- `[FiniteDimensional ℝ S₂]`
- `[BorelSpace S₂]`
- `hg : PhyslibColdAtoms.Scattering.Tame g`
- `hθ : Measurable θ`

### `PhyslibColdAtoms.Scattering.step₁`

What one step of the first atom does to a packet.

```lean
def PhyslibColdAtoms.Scattering.step₁.{u_1, u_2, u_3} {S₁ : Type u_1} {S₂ : Type u_2}
  [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁]
  [BorelSpace S₁] [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
  [MeasurableSpace S₂] [BorelSpace S₂] {ι₁ : Type u_3}
  (L₁ : PhyslibColdAtoms.Scattering.Lasers ι₁ S₁) (T s : ℝ) (i j : ι₁) :
  ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both S₁ S₂)) →L[ℂ]
    ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both S₁ S₂))
```

Definition:

```lean
noncomputable def step₁ (T s : ℝ) (i j : ι₁) : Packet (Both S₁ S₂) →L[ℂ] Packet (Both S₁ S₂) :=
  (-Complex.I * L₁.strength i j s) • (phase₁ (fun κ => s * L₁.energy i κ) * atPlace (fun x : Both S₁ S₂ => L₁.profile i j x.fst) T * phase₁ fun κ => -(s * L₁.energy j κ))
```

### `PhyslibColdAtoms.Scattering.step₂`

What one step of the second atom does to a packet.

```lean
def PhyslibColdAtoms.Scattering.step₂.{u_1, u_2, u_4} {S₁ : Type u_1} {S₂ : Type u_2}
  [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁]
  [BorelSpace S₁] [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
  [MeasurableSpace S₂] [BorelSpace S₂] {ι₂ : Type u_4}
  (L₂ : PhyslibColdAtoms.Scattering.Lasers ι₂ S₂) (T s : ℝ) (i j : ι₂) :
  ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both S₁ S₂)) →L[ℂ]
    ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both S₁ S₂))
```

Definition:

```lean
noncomputable def step₂ (T s : ℝ) (i j : ι₂) : Packet (Both S₁ S₂) →L[ℂ] Packet (Both S₁ S₂) :=
  (-Complex.I * L₂.strength i j s) • (phase₂ (fun κ => s * L₂.energy i κ) * atPlace (fun x : Both S₁ S₂ => L₂.profile i j x.snd) T * phase₂ fun κ => -(s * L₂.energy j κ))
```

### `PhyslibColdAtoms.Scattering.step₁_phase₂`

A step of one atom commutes with a phase of the other.

```lean
theorem PhyslibColdAtoms.Scattering.step₁_phase₂.{u_1, u_2, u_3} {S₁ : Type u_1} {S₂ : Type u_2}
  [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁]
  [BorelSpace S₁] [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
  [MeasurableSpace S₂] [BorelSpace S₂] {ι₁ : Type u_3}
  {L₁ : PhyslibColdAtoms.Scattering.Lasers ι₁ S₁} {A B : ℝ} (h₁ : L₁.Regular A B) (T s : ℝ)
  (i j : ι₁) {θ : S₂ → ℝ} (hθ : Measurable θ) :
  Commute (PhyslibColdAtoms.Scattering.step₁ L₁ T s i j) (PhyslibColdAtoms.Scattering.phase₂ θ)
```

Hypotheses:

- `[FiniteDimensional ℝ S₁]`
- `[BorelSpace S₁]`
- `[FiniteDimensional ℝ S₂]`
- `[BorelSpace S₂]`
- `h₁ : L₁.Regular A B`
- `hθ : Measurable θ`

### `PhyslibColdAtoms.Scattering.step₂_phase₁`

```lean
theorem PhyslibColdAtoms.Scattering.step₂_phase₁.{u_1, u_2, u_4} {S₁ : Type u_1} {S₂ : Type u_2}
  [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁]
  [BorelSpace S₁] [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
  [MeasurableSpace S₂] [BorelSpace S₂] {ι₂ : Type u_4}
  {L₂ : PhyslibColdAtoms.Scattering.Lasers ι₂ S₂} {A B : ℝ} (h₂ : L₂.Regular A B) (T s : ℝ)
  (i j : ι₂) {θ : S₁ → ℝ} (hθ : Measurable θ) :
  Commute (PhyslibColdAtoms.Scattering.step₂ L₂ T s i j) (PhyslibColdAtoms.Scattering.phase₁ θ)
```

Hypotheses:

- `[FiniteDimensional ℝ S₁]`
- `[BorelSpace S₁]`
- `[FiniteDimensional ℝ S₂]`
- `[BorelSpace S₂]`
- `h₂ : L₂.Regular A B`
- `hθ : Measurable θ`

### `PhyslibColdAtoms.Scattering.step₁_step₂`

**Steps of the two atoms commute**, at any times.

```lean
theorem PhyslibColdAtoms.Scattering.step₁_step₂.{u_1, u_2, u_3, u_4} {S₁ : Type u_1} {S₂ : Type u_2}
  [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁]
  [BorelSpace S₁] [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
  [MeasurableSpace S₂] [BorelSpace S₂] {ι₁ : Type u_3} {ι₂ : Type u_4}
  {L₁ : PhyslibColdAtoms.Scattering.Lasers ι₁ S₁} {L₂ : PhyslibColdAtoms.Scattering.Lasers ι₂ S₂}
  {A B A' B' : ℝ} (h₁ : L₁.Regular A B) (h₂ : L₂.Regular A' B') (T T' s s' : ℝ) (i j : ι₁)
  (k l : ι₂) :
  Commute (PhyslibColdAtoms.Scattering.step₁ L₁ T s i j)
    (PhyslibColdAtoms.Scattering.step₂ L₂ T' s' k l)
```

Hypotheses:

- `[FiniteDimensional ℝ S₁]`
- `[BorelSpace S₁]`
- `[FiniteDimensional ℝ S₂]`
- `[BorelSpace S₂]`
- `h₁ : L₁.Regular A B`
- `h₂ : L₂.Regular A' B'`

### `PhyslibColdAtoms.Scattering.step₁_eq`

The phases of the other atom drop out of a step.

```lean
theorem PhyslibColdAtoms.Scattering.step₁_eq.{u_1, u_2, u_3} {S₁ : Type u_1} {S₂ : Type u_2}
  [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁]
  [BorelSpace S₁] [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
  [MeasurableSpace S₂] [BorelSpace S₂] {ι₁ : Type u_3}
  {L₁ : PhyslibColdAtoms.Scattering.Lasers ι₁ S₁} {A B : ℝ} (h₁ : L₁.Regular A B) {E : S₂ → ℝ}
  (hE : Continuous E) (T s : ℝ) (i j : ι₁)
  (x : ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both S₁ S₂))) :
  -Complex.I •
      L₁.strength i j s •
        (PhyslibColdAtoms.Scattering.mult fun κ =>
            PhyslibQuantumMechanics.Bragg.ph (s * (L₁.energy i (WithLp.fst κ) + E (WithLp.snd κ))))
          ((PhyslibColdAtoms.Scattering.atPlace (fun x => L₁.profile i j (WithLp.fst x)) T)
            ((PhyslibColdAtoms.Scattering.mult fun κ =>
                PhyslibQuantumMechanics.Bragg.ph
                  (-(s * (L₁.energy j (WithLp.fst κ) + E (WithLp.snd κ)))))
              x)) =
    (PhyslibColdAtoms.Scattering.step₁ L₁ T s i j) x
```

Hypotheses:

- `[FiniteDimensional ℝ S₁]`
- `[BorelSpace S₁]`
- `[FiniteDimensional ℝ S₂]`
- `[BorelSpace S₂]`
- `h₁ : L₁.Regular A B`
- `hE : Continuous E`

### `PhyslibColdAtoms.Scattering.step₂_eq`

```lean
theorem PhyslibColdAtoms.Scattering.step₂_eq.{u_1, u_2, u_4} {S₁ : Type u_1} {S₂ : Type u_2}
  [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁]
  [BorelSpace S₁] [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
  [MeasurableSpace S₂] [BorelSpace S₂] {ι₂ : Type u_4}
  {L₂ : PhyslibColdAtoms.Scattering.Lasers ι₂ S₂} {A B : ℝ} (h₂ : L₂.Regular A B) {E : S₁ → ℝ}
  (hE : Continuous E) (T s : ℝ) (i j : ι₂)
  (x : ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both S₁ S₂))) :
  -Complex.I •
      L₂.strength i j s •
        (PhyslibColdAtoms.Scattering.mult fun κ =>
            PhyslibQuantumMechanics.Bragg.ph (s * (E (WithLp.fst κ) + L₂.energy i (WithLp.snd κ))))
          ((PhyslibColdAtoms.Scattering.atPlace (fun x => L₂.profile i j (WithLp.snd x)) T)
            ((PhyslibColdAtoms.Scattering.mult fun κ =>
                PhyslibQuantumMechanics.Bragg.ph
                  (-(s * (E (WithLp.fst κ) + L₂.energy j (WithLp.snd κ)))))
              x)) =
    (PhyslibColdAtoms.Scattering.step₂ L₂ T s i j) x
```

Hypotheses:

- `[FiniteDimensional ℝ S₁]`
- `[BorelSpace S₁]`
- `[FiniteDimensional ℝ S₂]`
- `[BorelSpace S₂]`
- `h₂ : L₂.Regular A B`
- `hE : Continuous E`

### `PhyslibColdAtoms.Scattering.pushMap_first`

The push of the first atom alone.

```lean
theorem PhyslibColdAtoms.Scattering.pushMap_first.{u_1, u_2, u_3, u_4} {S₁ : Type u_1} {S₂ : Type u_2}
  [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁]
  [BorelSpace S₁] [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
  [MeasurableSpace S₂] [BorelSpace S₂] {ι₁ : Type u_3} {ι₂ : Type u_4} [Fintype ι₁] [Fintype ι₂]
  [DecidableEq ι₁] [DecidableEq ι₂] {L₁ : PhyslibColdAtoms.Scattering.Lasers ι₁ S₁} {A B : ℝ}
  (h₁ : L₁.Regular A B) {E : ι₂ → S₂ → ℝ} (hE : ∀ (i : ι₂), Continuous (E i)) (T s : ℝ) :
  (PhyslibColdAtoms.Scattering.pairLasers L₁ (PhyslibColdAtoms.Scattering.dark E)).pushMap T s =
    PhyslibColdAtoms.Scattering.onFirst (PhyslibColdAtoms.Scattering.step₁ L₁ T s)
```

Hypotheses:

- `[FiniteDimensional ℝ S₁]`
- `[BorelSpace S₁]`
- `[FiniteDimensional ℝ S₂]`
- `[BorelSpace S₂]`
- `h₁ : L₁.Regular A B`
- `hE : ∀ (i : ι₂), Continuous (E i)`

### `PhyslibColdAtoms.Scattering.pushMap_second`

The push of the second atom alone.

```lean
theorem PhyslibColdAtoms.Scattering.pushMap_second.{u_1, u_2, u_3, u_4} {S₁ : Type u_1} {S₂ : Type u_2}
  [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁]
  [BorelSpace S₁] [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
  [MeasurableSpace S₂] [BorelSpace S₂] {ι₁ : Type u_3} {ι₂ : Type u_4} [Fintype ι₁] [Fintype ι₂]
  [DecidableEq ι₁] [DecidableEq ι₂] {L₂ : PhyslibColdAtoms.Scattering.Lasers ι₂ S₂} {A B : ℝ}
  (h₂ : L₂.Regular A B) {E : ι₁ → S₁ → ℝ} (hE : ∀ (i : ι₁), Continuous (E i)) (T s : ℝ)
  (z : ∀ (i : ι₂) (s : ℝ), L₂.strength i i s = 0) :
  (PhyslibColdAtoms.Scattering.pairLasers (PhyslibColdAtoms.Scattering.dark E) L₂).pushMap T s =
    PhyslibColdAtoms.Scattering.onSecond (PhyslibColdAtoms.Scattering.step₂ L₂ T s)
```

Hypotheses:

- `[FiniteDimensional ℝ S₁]`
- `[BorelSpace S₁]`
- `[FiniteDimensional ℝ S₂]`
- `[BorelSpace S₂]`
- `h₂ : L₂.Regular A B`
- `hE : ∀ (i : ι₁), Continuous (E i)`
- `z : ∀ (i : ι₂) (s : ℝ), L₂.strength i i s = 0`

### `PhyslibColdAtoms.Scattering.pushMap_pair`

**The push of a pair is a push of its first atom and one of its second atom.**

```lean
theorem PhyslibColdAtoms.Scattering.pushMap_pair.{u_1, u_2, u_3, u_4} {S₁ : Type u_1} {S₂ : Type u_2}
  [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁]
  [BorelSpace S₁] [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
  [MeasurableSpace S₂] [BorelSpace S₂] {ι₁ : Type u_3} {ι₂ : Type u_4} [Fintype ι₁] [Fintype ι₂]
  [DecidableEq ι₁] [DecidableEq ι₂] {L₁ : PhyslibColdAtoms.Scattering.Lasers ι₁ S₁}
  {L₂ : PhyslibColdAtoms.Scattering.Lasers ι₂ S₂} (T s : ℝ) :
  (PhyslibColdAtoms.Scattering.pairLasers L₁ L₂).pushMap T s =
    (PhyslibColdAtoms.Scattering.pairLasers L₁ (PhyslibColdAtoms.Scattering.dark L₂.energy)).pushMap
        T s +
      (PhyslibColdAtoms.Scattering.pairLasers (PhyslibColdAtoms.Scattering.dark L₁.energy)
            L₂).pushMap
        T s
```

Hypotheses:

- `[FiniteDimensional ℝ S₁]`
- `[BorelSpace S₁]`
- `[FiniteDimensional ℝ S₂]`
- `[BorelSpace S₂]`

## C. Two pulses with a flight between them

### `PhyslibColdAtoms.Scattering.PairPulses`

**A pair flies through a mirror pulse and a splitting pulse**, with the lasers `M₁`, `M₂` and then `N₁`, `N₂` for its two atoms.

```lean
structure PhyslibColdAtoms.Scattering.PairPulses.{u_1, u_2, u_3, u_4} {S₁ : Type u_1} {S₂ : Type u_2}
  [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁]
  [BorelSpace S₁] [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
  [MeasurableSpace S₂] [BorelSpace S₂] {ι₁ : Type u_3} {ι₂ : Type u_4} [Fintype ι₁] [Fintype ι₂]
  [DecidableEq ι₁] [DecidableEq ι₂] (M₁ N₁ : PhyslibColdAtoms.Scattering.Lasers ι₁ S₁)
  (M₂ N₂ : PhyslibColdAtoms.Scattering.Lasers ι₂ S₂) (t t' σ ρ₀ ρ₁ : ℝ)
  (a b :
    ℝ → ι₁ × ι₂ → ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both S₁ S₂))) :
  Prop
```

Definition:

```lean
structure PairPulses (M₁ N₁ : Lasers ι₁ S₁) (M₂ N₂ : Lasers ι₂ S₂) (t t' σ ρ₀ ρ₁ : ℝ) (a b : ℝ → ι₁ × ι₂ → Packet (Both S₁ S₂)) : Prop where
  mirror : (pairLasers M₁ M₂).Moves t 0 σ a
  split : (pairLasers N₁ N₂).Moves t' ρ₀ ρ₁ b
  flight : ∀ n, b ρ₀ n = mult (fun κ => ph (-(t * (pairLasers M₁ M₂).energy n κ))) (a σ n)
```

### `PhyslibColdAtoms.Scattering.Lasers.OneAtom`

Lasers for one atom of a pair: real, bounded, and without a push that leaves the atom in its state.

```lean
structure PhyslibColdAtoms.Scattering.Lasers.OneAtom.{u_5, u_6} {S : Type u_5} {ι : Type u_6}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S]
  [BorelSpace S] [Fintype ι] (L : PhyslibColdAtoms.Scattering.Lasers ι S) (A B : ℝ) : Prop
```

Definition:

```lean
structure Lasers.OneAtom {S ι : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] [Fintype ι] (L : Lasers ι S) (A B : ℝ) : Prop
    extends L.Sound A B where
  bound : 0 ≤ B
  diag : ∀ i s, L.strength i i s = 0
```

### `PhyslibColdAtoms.Scattering.sound_first`

```lean
theorem PhyslibColdAtoms.Scattering.sound_first.{u_1, u_2, u_3, u_4} {S₁ : Type u_1} {S₂ : Type u_2}
  [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁]
  [BorelSpace S₁] [NormedAddCommGroup S₂] {ι₁ : Type u_3} {ι₂ : Type u_4} [Fintype ι₁]
  [DecidableEq ι₁] [DecidableEq ι₂] {A B : ℝ} {L₁ : PhyslibColdAtoms.Scattering.Lasers ι₁ S₁}
  (h : L₁.OneAtom A B) {E : ι₂ → S₂ → ℝ} (hE : ∀ (i : ι₂), Continuous (E i)) :
  (PhyslibColdAtoms.Scattering.pairLasers L₁ (PhyslibColdAtoms.Scattering.dark E)).Sound A B
```

Hypotheses:

- `[FiniteDimensional ℝ S₁]`
- `[BorelSpace S₁]`
- `h : L₁.OneAtom A B`
- `hE : ∀ (i : ι₂), Continuous (E i)`

### `PhyslibColdAtoms.Scattering.sound_second`

```lean
theorem PhyslibColdAtoms.Scattering.sound_second.{u_1, u_2, u_3, u_4} {S₁ : Type u_1} {S₂ : Type u_2}
  [NormedAddCommGroup S₁] [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
  [MeasurableSpace S₂] [BorelSpace S₂] {ι₁ : Type u_3} {ι₂ : Type u_4} [Fintype ι₂] [DecidableEq ι₁]
  [DecidableEq ι₂] {A B : ℝ} {L₂ : PhyslibColdAtoms.Scattering.Lasers ι₂ S₂} (h : L₂.OneAtom A B)
  {E : ι₁ → S₁ → ℝ} (hE : ∀ (i : ι₁), Continuous (E i)) :
  (PhyslibColdAtoms.Scattering.pairLasers (PhyslibColdAtoms.Scattering.dark E) L₂).Sound A B
```

Hypotheses:

- `[FiniteDimensional ℝ S₂]`
- `[BorelSpace S₂]`
- `h : L₂.OneAtom A B`
- `hE : ∀ (i : ι₁), Continuous (E i)`

### `PhyslibColdAtoms.Scattering.sound_pair`

```lean
theorem PhyslibColdAtoms.Scattering.sound_pair.{u_1, u_2, u_3, u_4} {S₁ : Type u_1} {S₂ : Type u_2}
  [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁]
  [BorelSpace S₁] [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
  [MeasurableSpace S₂] [BorelSpace S₂] {ι₁ : Type u_3} {ι₂ : Type u_4} [Fintype ι₁] [Fintype ι₂]
  [DecidableEq ι₁] [DecidableEq ι₂] {A B A' B' : ℝ} {L₁ : PhyslibColdAtoms.Scattering.Lasers ι₁ S₁}
  {L₂ : PhyslibColdAtoms.Scattering.Lasers ι₂ S₂} (h₁ : L₁.OneAtom A B) (h₂ : L₂.OneAtom A' B') :
  (PhyslibColdAtoms.Scattering.pairLasers L₁ L₂).Sound (max A A') (max B B')
```

Hypotheses:

- `[FiniteDimensional ℝ S₁]`
- `[BorelSpace S₁]`
- `[FiniteDimensional ℝ S₂]`
- `[BorelSpace S₂]`
- `h₁ : L₁.OneAtom A B`
- `h₂ : L₂.OneAtom A' B'`

### `PhyslibColdAtoms.Scattering.weigh₁`

Numbers for the states of one atom.

```lean
def PhyslibColdAtoms.Scattering.weigh₁.{u_1, u_2, u_3, u_4} {S₁ : Type u_1} {S₂ : Type u_2}
  [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁]
  [BorelSpace S₁] [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
  [MeasurableSpace S₂] [BorelSpace S₂] {ι₁ : Type u_3} {ι₂ : Type u_4} [Fintype ι₁] [DecidableEq ι₁]
  (c : ι₁ → ℂ) :
  (ι₁ × ι₂ → ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both S₁ S₂))) →L[ℂ]
    ι₁ × ι₂ → ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both S₁ S₂))
```

Definition:

```lean
noncomputable def weigh₁ (c : ι₁ → ℂ) : (ι₁ × ι₂ → Packet (Both S₁ S₂)) →L[ℂ] (ι₁ × ι₂ → Packet (Both S₁ S₂)) := onFirst fun i j => if i = j then c i • 1 else 0
```

### `PhyslibColdAtoms.Scattering.weigh₂`

```lean
def PhyslibColdAtoms.Scattering.weigh₂.{u_1, u_2, u_3, u_4} {S₁ : Type u_1} {S₂ : Type u_2}
  [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁]
  [BorelSpace S₁] [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
  [MeasurableSpace S₂] [BorelSpace S₂] {ι₁ : Type u_3} {ι₂ : Type u_4} [Fintype ι₂] [DecidableEq ι₂]
  (c : ι₂ → ℂ) :
  (ι₁ × ι₂ → ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both S₁ S₂))) →L[ℂ]
    ι₁ × ι₂ → ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both S₁ S₂))
```

Definition:

```lean
noncomputable def weigh₂ (c : ι₂ → ℂ) : (ι₁ × ι₂ → Packet (Both S₁ S₂)) →L[ℂ] (ι₁ × ι₂ → Packet (Both S₁ S₂)) := onSecond fun i j => if i = j then c i • 1 else 0
```

### `PhyslibColdAtoms.Scattering.weigh₁_apply`

```lean
theorem PhyslibColdAtoms.Scattering.weigh₁_apply.{u_1, u_2, u_3, u_4} {S₁ : Type u_1} {S₂ : Type u_2}
  [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁]
  [BorelSpace S₁] [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
  [MeasurableSpace S₂] [BorelSpace S₂] {ι₁ : Type u_3} {ι₂ : Type u_4} [Fintype ι₁] [DecidableEq ι₁]
  (c : ι₁ → ℂ)
  (x : ι₁ × ι₂ → ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both S₁ S₂)))
  (i : ι₁ × ι₂) : (PhyslibColdAtoms.Scattering.weigh₁ c) x i = c i.1 • x i
```

Hypotheses:

- `[FiniteDimensional ℝ S₁]`
- `[BorelSpace S₁]`
- `[FiniteDimensional ℝ S₂]`
- `[BorelSpace S₂]`

### `PhyslibColdAtoms.Scattering.weigh₂_apply`

```lean
theorem PhyslibColdAtoms.Scattering.weigh₂_apply.{u_1, u_2, u_3, u_4} {S₁ : Type u_1} {S₂ : Type u_2}
  [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁]
  [BorelSpace S₁] [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
  [MeasurableSpace S₂] [BorelSpace S₂] {ι₁ : Type u_3} {ι₂ : Type u_4} [Fintype ι₂] [DecidableEq ι₂]
  (c : ι₂ → ℂ)
  (x : ι₁ × ι₂ → ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both S₁ S₂)))
  (i : ι₁ × ι₂) : (PhyslibColdAtoms.Scattering.weigh₂ c) x i = c i.2 • x i
```

Hypotheses:

- `[FiniteDimensional ℝ S₁]`
- `[BorelSpace S₁]`
- `[FiniteDimensional ℝ S₂]`
- `[BorelSpace S₂]`

### `PhyslibColdAtoms.Scattering.free₁`

The free phases of the first atom.

```lean
def PhyslibColdAtoms.Scattering.free₁.{u_1, u_2, u_3, u_4} {S₁ : Type u_1} {S₂ : Type u_2}
  [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁]
  [BorelSpace S₁] [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
  [MeasurableSpace S₂] [BorelSpace S₂] {ι₁ : Type u_3} {ι₂ : Type u_4} [Fintype ι₁] [DecidableEq ι₁]
  (E : ι₁ → S₁ → ℝ) (t : ℝ) :
  (ι₁ × ι₂ → ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both S₁ S₂))) →L[ℂ]
    ι₁ × ι₂ → ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both S₁ S₂))
```

Definition:

```lean
noncomputable def free₁ (E : ι₁ → S₁ → ℝ) (t : ℝ) : (ι₁ × ι₂ → Packet (Both S₁ S₂)) →L[ℂ] (ι₁ × ι₂ → Packet (Both S₁ S₂)) := onFirst fun i j => if i = j then phase₁ (fun κ => -(t * E i κ)) else 0
```

### `PhyslibColdAtoms.Scattering.free₂`

```lean
def PhyslibColdAtoms.Scattering.free₂.{u_1, u_2, u_3, u_4} {S₁ : Type u_1} {S₂ : Type u_2}
  [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁]
  [BorelSpace S₁] [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
  [MeasurableSpace S₂] [BorelSpace S₂] {ι₁ : Type u_3} {ι₂ : Type u_4} [Fintype ι₂] [DecidableEq ι₂]
  (E : ι₂ → S₂ → ℝ) (t : ℝ) :
  (ι₁ × ι₂ → ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both S₁ S₂))) →L[ℂ]
    ι₁ × ι₂ → ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both S₁ S₂))
```

Definition:

```lean
noncomputable def free₂ (E : ι₂ → S₂ → ℝ) (t : ℝ) : (ι₁ × ι₂ → Packet (Both S₁ S₂)) →L[ℂ] (ι₁ × ι₂ → Packet (Both S₁ S₂)) := onSecond fun i j => if i = j then phase₂ (fun κ => -(t * E i κ)) else 0
```

### `PhyslibColdAtoms.Scattering.free₁_apply`

```lean
theorem PhyslibColdAtoms.Scattering.free₁_apply.{u_1, u_2, u_3, u_4} {S₁ : Type u_1} {S₂ : Type u_2}
  [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁]
  [BorelSpace S₁] [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
  [MeasurableSpace S₂] [BorelSpace S₂] {ι₁ : Type u_3} {ι₂ : Type u_4} [Fintype ι₁] [DecidableEq ι₁]
  (E : ι₁ → S₁ → ℝ) (t : ℝ)
  (x : ι₁ × ι₂ → ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both S₁ S₂)))
  (i : ι₁ × ι₂) :
  (PhyslibColdAtoms.Scattering.free₁ E t) x i =
    (PhyslibColdAtoms.Scattering.phase₁ fun κ => -(t * E i.1 κ)) (x i)
```

Hypotheses:

- `[FiniteDimensional ℝ S₁]`
- `[BorelSpace S₁]`
- `[FiniteDimensional ℝ S₂]`
- `[BorelSpace S₂]`

### `PhyslibColdAtoms.Scattering.free₂_apply`

```lean
theorem PhyslibColdAtoms.Scattering.free₂_apply.{u_1, u_2, u_3, u_4} {S₁ : Type u_1} {S₂ : Type u_2}
  [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁]
  [BorelSpace S₁] [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
  [MeasurableSpace S₂] [BorelSpace S₂] {ι₁ : Type u_3} {ι₂ : Type u_4} [Fintype ι₂] [DecidableEq ι₂]
  (E : ι₂ → S₂ → ℝ) (t : ℝ)
  (x : ι₁ × ι₂ → ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both S₁ S₂)))
  (i : ι₁ × ι₂) :
  (PhyslibColdAtoms.Scattering.free₂ E t) x i =
    (PhyslibColdAtoms.Scattering.phase₂ fun κ => -(t * E i.2 κ)) (x i)
```

Hypotheses:

- `[FiniteDimensional ℝ S₁]`
- `[BorelSpace S₁]`
- `[FiniteDimensional ℝ S₂]`
- `[BorelSpace S₂]`

### `PhyslibColdAtoms.Scattering.free₁_surjective`

```lean
theorem PhyslibColdAtoms.Scattering.free₁_surjective.{u_1, u_2, u_3, u_4} {S₁ : Type u_1} {S₂ : Type u_2}
  [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁]
  [BorelSpace S₁] [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
  [MeasurableSpace S₂] [BorelSpace S₂] {ι₁ : Type u_3} {ι₂ : Type u_4} [Fintype ι₁] [DecidableEq ι₁]
  {E : ι₁ → S₁ → ℝ} (hE : ∀ (i : ι₁), Continuous (E i)) (t : ℝ) :
  Function.Surjective ⇑(PhyslibColdAtoms.Scattering.free₁ E t)
```

Hypotheses:

- `[FiniteDimensional ℝ S₁]`
- `[BorelSpace S₁]`
- `[FiniteDimensional ℝ S₂]`
- `[BorelSpace S₂]`
- `hE : ∀ (i : ι₁), Continuous (E i)`

### `PhyslibColdAtoms.Scattering.free₂_surjective`

```lean
theorem PhyslibColdAtoms.Scattering.free₂_surjective.{u_1, u_2, u_3, u_4} {S₁ : Type u_1} {S₂ : Type u_2}
  [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁]
  [BorelSpace S₁] [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
  [MeasurableSpace S₂] [BorelSpace S₂] {ι₁ : Type u_3} {ι₂ : Type u_4} [Fintype ι₂] [DecidableEq ι₂]
  {E : ι₂ → S₂ → ℝ} (hE : ∀ (i : ι₂), Continuous (E i)) (t : ℝ) :
  Function.Surjective ⇑(PhyslibColdAtoms.Scattering.free₂ E t)
```

Hypotheses:

- `[FiniteDimensional ℝ S₁]`
- `[BorelSpace S₁]`
- `[FiniteDimensional ℝ S₂]`
- `[BorelSpace S₂]`
- `hE : ∀ (i : ι₂), Continuous (E i)`

### `PhyslibColdAtoms.Scattering.oneFlight₁`

What the two pulses and the flight between them do to the first atom, when the lasers of the second one are off.

```lean
def PhyslibColdAtoms.Scattering.oneFlight₁.{u_1, u_2, u_3, u_4} {S₁ : Type u_1} {S₂ : Type u_2}
  [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁]
  [BorelSpace S₁] [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
  [MeasurableSpace S₂] [BorelSpace S₂] {ι₁ : Type u_3} {ι₂ : Type u_4} [Fintype ι₁] [Fintype ι₂]
  [DecidableEq ι₁] [DecidableEq ι₂] {M₁ N₁ : PhyslibColdAtoms.Scattering.Lasers ι₁ S₁} {A B : ℝ}
  (hM : M₁.OneAtom A B) (hN : N₁.OneAtom A B) {E : ι₂ → S₂ → ℝ} (hE : ∀ (i : ι₂), Continuous (E i))
  (t t' σ ρ₀ ρ₁ : ℝ) :
  (ι₁ × ι₂ → ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both S₁ S₂))) →L[ℂ]
    ι₁ × ι₂ → ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both S₁ S₂))
```

Definition:

```lean
noncomputable def oneFlight₁ (hM : M₁.OneAtom A B) (hN : N₁.OneAtom A B) {E : ι₂ → S₂ → ℝ} (hE : ∀ i, Continuous (E i)) (t t' σ ρ₀ ρ₁ : ℝ) :
    (ι₁ × ι₂ → Packet (Both S₁ S₂)) →L[ℂ] (ι₁ × ι₂ → Packet (Both S₁ S₂)) :=
  Lasers.endMap (sound_first hN hE) t' ρ₀ ρ₁ * free₁ M₁.energy t * Lasers.endMap (sound_first hM hE) t 0 σ
```

### `PhyslibColdAtoms.Scattering.oneFlight₂`

The same for the second atom.

```lean
def PhyslibColdAtoms.Scattering.oneFlight₂.{u_1, u_2, u_3, u_4} {S₁ : Type u_1} {S₂ : Type u_2}
  [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁]
  [BorelSpace S₁] [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
  [MeasurableSpace S₂] [BorelSpace S₂] {ι₁ : Type u_3} {ι₂ : Type u_4} [Fintype ι₁] [Fintype ι₂]
  [DecidableEq ι₁] [DecidableEq ι₂] {M₂ N₂ : PhyslibColdAtoms.Scattering.Lasers ι₂ S₂} {A B : ℝ}
  (hM : M₂.OneAtom A B) (hN : N₂.OneAtom A B) {E : ι₁ → S₁ → ℝ} (hE : ∀ (i : ι₁), Continuous (E i))
  (t t' σ ρ₀ ρ₁ : ℝ) :
  (ι₁ × ι₂ → ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both S₁ S₂))) →L[ℂ]
    ι₁ × ι₂ → ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both S₁ S₂))
```

Definition:

```lean
noncomputable def oneFlight₂ (hM : M₂.OneAtom A B) (hN : N₂.OneAtom A B) {E : ι₁ → S₁ → ℝ} (hE : ∀ i, Continuous (E i)) (t t' σ ρ₀ ρ₁ : ℝ) :
    (ι₁ × ι₂ → Packet (Both S₁ S₂)) →L[ℂ] (ι₁ × ι₂ → Packet (Both S₁ S₂)) :=
  Lasers.endMap (sound_second hN hE) t' ρ₀ ρ₁ * free₂ M₂.energy t * Lasers.endMap (sound_second hM hE) t 0 σ
```

### `PhyslibColdAtoms.Scattering.oneFlight₁_surjective`

```lean
theorem PhyslibColdAtoms.Scattering.oneFlight₁_surjective.{u_1, u_2, u_3, u_4} {S₁ : Type u_1}
  {S₂ : Type u_2} [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁]
  [MeasurableSpace S₁] [BorelSpace S₁] [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂]
  [FiniteDimensional ℝ S₂] [MeasurableSpace S₂] [BorelSpace S₂] {ι₁ : Type u_3} {ι₂ : Type u_4}
  [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
  {M₁ N₁ : PhyslibColdAtoms.Scattering.Lasers ι₁ S₁} {A B : ℝ} (hM : M₁.OneAtom A B)
  (hN : N₁.OneAtom A B) {E : ι₂ → S₂ → ℝ} (hE : ∀ (i : ι₂), Continuous (E i)) {t t' σ ρ₀ ρ₁ : ℝ}
  (hσ : 0 ≤ σ) (hρ : ρ₀ ≤ ρ₁) :
  Function.Surjective ⇑(PhyslibColdAtoms.Scattering.oneFlight₁ hM hN hE t t' σ ρ₀ ρ₁)
```

Hypotheses:

- `[FiniteDimensional ℝ S₁]`
- `[BorelSpace S₁]`
- `[FiniteDimensional ℝ S₂]`
- `[BorelSpace S₂]`
- `hM : M₁.OneAtom A B`
- `hN : N₁.OneAtom A B`
- `hE : ∀ (i : ι₂), Continuous (E i)`
- `hσ : 0 ≤ σ`
- `hρ : ρ₀ ≤ ρ₁`

### `PhyslibColdAtoms.Scattering.oneFlight₂_surjective`

```lean
theorem PhyslibColdAtoms.Scattering.oneFlight₂_surjective.{u_1, u_2, u_3, u_4} {S₁ : Type u_1}
  {S₂ : Type u_2} [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁]
  [MeasurableSpace S₁] [BorelSpace S₁] [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂]
  [FiniteDimensional ℝ S₂] [MeasurableSpace S₂] [BorelSpace S₂] {ι₁ : Type u_3} {ι₂ : Type u_4}
  [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
  {M₂ N₂ : PhyslibColdAtoms.Scattering.Lasers ι₂ S₂} {A B : ℝ} (hM : M₂.OneAtom A B)
  (hN : N₂.OneAtom A B) {E : ι₁ → S₁ → ℝ} (hE : ∀ (i : ι₁), Continuous (E i)) {t t' σ ρ₀ ρ₁ : ℝ}
  (hσ : 0 ≤ σ) (hρ : ρ₀ ≤ ρ₁) :
  Function.Surjective ⇑(PhyslibColdAtoms.Scattering.oneFlight₂ hM hN hE t t' σ ρ₀ ρ₁)
```

Hypotheses:

- `[FiniteDimensional ℝ S₁]`
- `[BorelSpace S₁]`
- `[FiniteDimensional ℝ S₂]`
- `[BorelSpace S₂]`
- `hM : M₂.OneAtom A B`
- `hN : N₂.OneAtom A B`
- `hE : ∀ (i : ι₁), Continuous (E i)`
- `hσ : 0 ≤ σ`
- `hρ : ρ₀ ≤ ρ₁`

### `PhyslibColdAtoms.Scattering.commute_oneFlight₁`

Whatever acts on the second atom alone commutes with the flight of the first one.

```lean
theorem PhyslibColdAtoms.Scattering.commute_oneFlight₁.{u_1, u_2, u_3, u_4} {S₁ : Type u_1} {S₂ : Type u_2}
  [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁]
  [BorelSpace S₁] [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
  [MeasurableSpace S₂] [BorelSpace S₂] {ι₁ : Type u_3} {ι₂ : Type u_4} [Fintype ι₁] [Fintype ι₂]
  [DecidableEq ι₁] [DecidableEq ι₂] {M₁ N₁ : PhyslibColdAtoms.Scattering.Lasers ι₁ S₁} {A B : ℝ}
  (hM : M₁.OneAtom A B) (hN : N₁.OneAtom A B) {E : ι₂ → S₂ → ℝ} (hE : ∀ (i : ι₂), Continuous (E i))
  {t t' σ ρ₀ ρ₁ : ℝ} (hσ : 0 ≤ σ) (hρ : ρ₀ ≤ ρ₁)
  {b :
    ι₂ →
      ι₂ →
        ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both S₁ S₂)) →L[ℂ]
          ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both S₁ S₂))}
  (h1 :
    ∀ (s : ℝ) (i j : ι₁) (k l : ι₂), Commute (PhyslibColdAtoms.Scattering.step₁ M₁ t s i j) (b k l))
  (h2 :
    ∀ (s : ℝ) (i j : ι₁) (k l : ι₂),
      Commute (PhyslibColdAtoms.Scattering.step₁ N₁ t' s i j) (b k l))
  (h3 :
    ∀ (i : ι₁) (k l : ι₂),
      Commute (PhyslibColdAtoms.Scattering.phase₁ fun κ => -(t * M₁.energy i κ)) (b k l)) :
  (Commute (PhyslibColdAtoms.Scattering.onSecond b)
        (PhyslibColdAtoms.Scattering.Lasers.endMap ⋯ t' ρ₀ ρ₁) ∧
      Commute (PhyslibColdAtoms.Scattering.onSecond b)
        (PhyslibColdAtoms.Scattering.free₁ M₁.energy t)) ∧
    Commute (PhyslibColdAtoms.Scattering.onSecond b)
      (PhyslibColdAtoms.Scattering.Lasers.endMap ⋯ t 0 σ)
```

Hypotheses:

- `[FiniteDimensional ℝ S₁]`
- `[BorelSpace S₁]`
- `[FiniteDimensional ℝ S₂]`
- `[BorelSpace S₂]`
- `hM : M₁.OneAtom A B`
- `hN : N₁.OneAtom A B`
- `hE : ∀ (i : ι₂), Continuous (E i)`
- `hσ : 0 ≤ σ`
- `hρ : ρ₀ ≤ ρ₁`
- `h1 : ∀ (s : ℝ) (i j : ι₁) (k l : ι₂), Commute (PhyslibColdAtoms.Scattering.step₁ M₁ t s i j) (b k l)`
- `h2 : ∀ (s : ℝ) (i j : ι₁) (k l : ι₂), Commute (PhyslibColdAtoms.Scattering.step₁ N₁ t' s i j) (b k l)`
- `h3 : ∀ (i : ι₁) (k l : ι₂), Commute (PhyslibColdAtoms.Scattering.phase₁ fun κ => -(t * M₁.energy i κ)) (b k l)`

### `PhyslibColdAtoms.Scattering.commute_three`

Three steps of each of two atoms, in another order.

```lean
theorem PhyslibColdAtoms.Scattering.commute_three.{u_5} {R : Type u_5} [Monoid R] {X Q Y X' Q' Y' : R}
  (h :
    ((Commute X X' ∧ Commute X Q') ∧ Commute X Y') ∧
      ((Commute Q X' ∧ Commute Q Q') ∧ Commute Q Y') ∧
        (Commute Y X' ∧ Commute Y Q') ∧ Commute Y Y') :
  Commute (X * Q * Y) (X' * Q' * Y') ∧ X * X' * (Q * Q' * (Y * Y')) = X' * Q' * Y' * (X * Q * Y)
```

Hypotheses:

- `h : ((Commute X X' ∧ Commute X Q') ∧ Commute X Y') ∧ ((Commute Q X' ∧ Commute Q Q') ∧ Commute Q Y') ∧ (Commute Y X' ∧ Commute Y Q') ∧ Commute Y Y'`

### `PhyslibColdAtoms.Scattering.steps_commute`

The three steps of the first atom commute with those of the second one.

```lean
theorem PhyslibColdAtoms.Scattering.steps_commute.{u_1, u_2, u_3, u_4} {S₁ : Type u_1} {S₂ : Type u_2}
  [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁]
  [BorelSpace S₁] [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
  [MeasurableSpace S₂] [BorelSpace S₂] {ι₁ : Type u_3} {ι₂ : Type u_4} [Fintype ι₁] [Fintype ι₂]
  [DecidableEq ι₁] [DecidableEq ι₂] {M₁ N₁ : PhyslibColdAtoms.Scattering.Lasers ι₁ S₁}
  {M₂ N₂ : PhyslibColdAtoms.Scattering.Lasers ι₂ S₂} {A B A' B' : ℝ} (hM₁ : M₁.OneAtom A B)
  (hN₁ : N₁.OneAtom A B) (hM₂ : M₂.OneAtom A' B') (hN₂ : N₂.OneAtom A' B') {t t' σ ρ₀ ρ₁ : ℝ}
  (hσ : 0 ≤ σ) (hρ : ρ₀ ≤ ρ₁)
  {X Q Y X' Q' Y' :
    (ι₁ × ι₂ → ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both S₁ S₂))) →L[ℂ]
      ι₁ × ι₂ → ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both S₁ S₂))}
  (hX : X = PhyslibColdAtoms.Scattering.Lasers.endMap ⋯ t' ρ₀ ρ₁)
  (hQ : Q = PhyslibColdAtoms.Scattering.free₁ M₁.energy t)
  (hY : Y = PhyslibColdAtoms.Scattering.Lasers.endMap ⋯ t 0 σ)
  (hX' : X' = PhyslibColdAtoms.Scattering.Lasers.endMap ⋯ t' ρ₀ ρ₁)
  (hQ' : Q' = PhyslibColdAtoms.Scattering.free₂ M₂.energy t)
  (hY' : Y' = PhyslibColdAtoms.Scattering.Lasers.endMap ⋯ t 0 σ) :
  ((Commute X X' ∧ Commute X Q') ∧ Commute X Y') ∧
    ((Commute Q X' ∧ Commute Q Q') ∧ Commute Q Y') ∧ (Commute Y X' ∧ Commute Y Q') ∧ Commute Y Y'
```

Hypotheses:

- `[FiniteDimensional ℝ S₁]`
- `[BorelSpace S₁]`
- `[FiniteDimensional ℝ S₂]`
- `[BorelSpace S₂]`
- `hM₁ : M₁.OneAtom A B`
- `hN₁ : N₁.OneAtom A B`
- `hM₂ : M₂.OneAtom A' B'`
- `hN₂ : N₂.OneAtom A' B'`
- `hσ : 0 ≤ σ`
- `hρ : ρ₀ ≤ ρ₁`
- `hX : X = PhyslibColdAtoms.Scattering.Lasers.endMap ⋯ t' ρ₀ ρ₁`
- `hQ : Q = PhyslibColdAtoms.Scattering.free₁ M₁.energy t`
- `hY : Y = PhyslibColdAtoms.Scattering.Lasers.endMap ⋯ t 0 σ`
- `hX' : X' = PhyslibColdAtoms.Scattering.Lasers.endMap ⋯ t' ρ₀ ρ₁`
- `hQ' : Q' = PhyslibColdAtoms.Scattering.free₂ M₂.energy t`
- `hY' : Y' = PhyslibColdAtoms.Scattering.Lasers.endMap ⋯ t 0 σ`

### `PhyslibColdAtoms.Scattering.endMap_pair`

One pulse on both atoms is one on the first atom and one on the second one.

```lean
theorem PhyslibColdAtoms.Scattering.endMap_pair.{u_1, u_2, u_3, u_4} {S₁ : Type u_1} {S₂ : Type u_2}
  [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁]
  [BorelSpace S₁] [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
  [MeasurableSpace S₂] [BorelSpace S₂] {ι₁ : Type u_3} {ι₂ : Type u_4} [Fintype ι₁] [Fintype ι₂]
  [DecidableEq ι₁] [DecidableEq ι₂] {A B A' B' : ℝ} {L₁ : PhyslibColdAtoms.Scattering.Lasers ι₁ S₁}
  {L₂ : PhyslibColdAtoms.Scattering.Lasers ι₂ S₂} (h₁ : L₁.OneAtom A B) (h₂ : L₂.OneAtom A' B')
  (T : ℝ) {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁) :
  PhyslibColdAtoms.Scattering.Lasers.endMap ⋯ T s₀ s₁ =
    PhyslibColdAtoms.Scattering.Lasers.endMap ⋯ T s₀ s₁ *
      PhyslibColdAtoms.Scattering.Lasers.endMap ⋯ T s₀ s₁
```

Hypotheses:

- `[FiniteDimensional ℝ S₁]`
- `[BorelSpace S₁]`
- `[FiniteDimensional ℝ S₂]`
- `[BorelSpace S₂]`
- `h₁ : L₁.OneAtom A B`
- `h₂ : L₂.OneAtom A' B'`
- `hs : s₀ ≤ s₁`

### `PhyslibColdAtoms.Scattering.free_pair`

```lean
theorem PhyslibColdAtoms.Scattering.free_pair.{u_1, u_2, u_3, u_4} {S₁ : Type u_1} {S₂ : Type u_2}
  [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁]
  [BorelSpace S₁] [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
  [MeasurableSpace S₂] [BorelSpace S₂] {ι₁ : Type u_3} {ι₂ : Type u_4} [Fintype ι₁] [Fintype ι₂]
  [DecidableEq ι₁] [DecidableEq ι₂] {E₁ : ι₁ → S₁ → ℝ} {E₂ : ι₂ → S₂ → ℝ}
  (c₁ : ∀ (i : ι₁), Continuous (E₁ i)) (c₂ : ∀ (i : ι₂), Continuous (E₂ i)) (t : ℝ)
  (x : ι₁ × ι₂ → ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both S₁ S₂)))
  (n : ι₁ × ι₂) :
  (PhyslibColdAtoms.Scattering.mult fun κ =>
        PhyslibQuantumMechanics.Bragg.ph (-(t * (E₁ n.1 (WithLp.fst κ) + E₂ n.2 (WithLp.snd κ)))))
      (x n) =
    (PhyslibColdAtoms.Scattering.free₁ E₁ t) ((PhyslibColdAtoms.Scattering.free₂ E₂ t) x) n
```

Hypotheses:

- `[FiniteDimensional ℝ S₁]`
- `[BorelSpace S₁]`
- `[FiniteDimensional ℝ S₂]`
- `[BorelSpace S₂]`
- `c₁ : ∀ (i : ι₁), Continuous (E₁ i)`
- `c₂ : ∀ (i : ι₂), Continuous (E₂ i)`

### `PhyslibColdAtoms.Scattering.PairPulses.eq_flights`

**The flight of a pair is the flight of its first atom and then the flight of its second atom**, and the two commute.

```lean
theorem PhyslibColdAtoms.Scattering.PairPulses.eq_flights.{u_1, u_2, u_3, u_4} {S₁ : Type u_1}
  {S₂ : Type u_2} [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁]
  [MeasurableSpace S₁] [BorelSpace S₁] [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂]
  [FiniteDimensional ℝ S₂] [MeasurableSpace S₂] [BorelSpace S₂] {ι₁ : Type u_3} {ι₂ : Type u_4}
  [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
  {M₁ N₁ : PhyslibColdAtoms.Scattering.Lasers ι₁ S₁}
  {M₂ N₂ : PhyslibColdAtoms.Scattering.Lasers ι₂ S₂} {A B A' B' : ℝ} (hM₁ : M₁.OneAtom A B)
  (hN₁ : N₁.OneAtom A B) (hM₂ : M₂.OneAtom A' B') (hN₂ : N₂.OneAtom A' B')
  (e₁ : N₁.energy = M₁.energy) (e₂ : N₂.energy = M₂.energy) {t t' σ ρ₀ ρ₁ : ℝ} (hσ : 0 ≤ σ)
  (hρ : ρ₀ ≤ ρ₁) :
  Commute (PhyslibColdAtoms.Scattering.oneFlight₁ hM₁ hN₁ ⋯ t t' σ ρ₀ ρ₁)
      (PhyslibColdAtoms.Scattering.oneFlight₂ hM₂ hN₂ ⋯ t t' σ ρ₀ ρ₁) ∧
    ∀
      {a b :
        ℝ →
          ι₁ × ι₂ → ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both S₁ S₂))},
      PhyslibColdAtoms.Scattering.PairPulses M₁ N₁ M₂ N₂ t t' σ ρ₀ ρ₁ a b →
        b ρ₁ =
          (PhyslibColdAtoms.Scattering.oneFlight₂ hM₂ hN₂ ⋯ t t' σ ρ₀ ρ₁)
            ((PhyslibColdAtoms.Scattering.oneFlight₁ hM₁ hN₁ ⋯ t t' σ ρ₀ ρ₁) (a 0))
```

Hypotheses:

- `[FiniteDimensional ℝ S₁]`
- `[BorelSpace S₁]`
- `[FiniteDimensional ℝ S₂]`
- `[BorelSpace S₂]`
- `hM₁ : M₁.OneAtom A B`
- `hN₁ : N₁.OneAtom A B`
- `hM₂ : M₂.OneAtom A' B'`
- `hN₂ : N₂.OneAtom A' B'`
- `e₁ : N₁.energy = M₁.energy`
- `e₂ : N₂.energy = M₂.energy`
- `hσ : 0 ≤ σ`
- `hρ : ρ₀ ≤ ρ₁`

### `PhyslibColdAtoms.Scattering.PairPulses.exists_outcome₁`

**The outcome of the first atom comes from a state at the start that doesn't depend on the lasers of the second atom.** `c` are any numbers for the states of the first atom, such as `1` and `-1` for its two outcomes.
The pair that starts as `u` ends as the pair that starts as `ψ`, with these numbers.

```lean
theorem PhyslibColdAtoms.Scattering.PairPulses.exists_outcome₁.{u_1, u_2, u_3, u_4} {S₁ : Type u_1}
  {S₂ : Type u_2} [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁]
  [MeasurableSpace S₁] [BorelSpace S₁] [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂]
  [FiniteDimensional ℝ S₂] [MeasurableSpace S₂] [BorelSpace S₂] {ι₁ : Type u_3} {ι₂ : Type u_4}
  [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
  {M₁ N₁ : PhyslibColdAtoms.Scattering.Lasers ι₁ S₁} {A B : ℝ} (hM₁ : M₁.OneAtom A B)
  (hN₁ : N₁.OneAtom A B) (e₁ : N₁.energy = M₁.energy) {E : ι₂ → S₂ → ℝ}
  (hE : ∀ (i : ι₂), Continuous (E i)) {t t' σ ρ₀ ρ₁ : ℝ} (hσ : 0 ≤ σ) (hρ : ρ₀ ≤ ρ₁) (c : ι₁ → ℂ)
  (ψ : ι₁ × ι₂ → ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both S₁ S₂))) :
  ∃ u,
    ∀ {M₂ N₂ : PhyslibColdAtoms.Scattering.Lasers ι₂ S₂} {A' B' : ℝ},
      M₂.OneAtom A' B' →
        N₂.OneAtom A' B' →
          M₂.energy = E →
            N₂.energy = E →
              ∀
                {a b a' b' :
                  ℝ →
                    ι₁ × ι₂ →
                      ↥(PhyslibColdAtoms.Scattering.Packet
                          (PhyslibColdAtoms.Scattering.Both S₁ S₂))},
                PhyslibColdAtoms.Scattering.PairPulses M₁ N₁ M₂ N₂ t t' σ ρ₀ ρ₁ a b →
                  PhyslibColdAtoms.Scattering.PairPulses M₁ N₁ M₂ N₂ t t' σ ρ₀ ρ₁ a' b' →
                    a 0 = ψ → a' 0 = u → ∀ (i : ι₁ × ι₂), b' ρ₁ i = c i.1 • b ρ₁ i
```

Hypotheses:

- `[FiniteDimensional ℝ S₁]`
- `[BorelSpace S₁]`
- `[FiniteDimensional ℝ S₂]`
- `[BorelSpace S₂]`
- `hM₁ : M₁.OneAtom A B`
- `hN₁ : N₁.OneAtom A B`
- `e₁ : N₁.energy = M₁.energy`
- `hE : ∀ (i : ι₂), Continuous (E i)`
- `hσ : 0 ≤ σ`
- `hρ : ρ₀ ≤ ρ₁`

### `PhyslibColdAtoms.Scattering.PairPulses.exists_outcome₂`

**The same for the second atom.**

```lean
theorem PhyslibColdAtoms.Scattering.PairPulses.exists_outcome₂.{u_1, u_2, u_3, u_4} {S₁ : Type u_1}
  {S₂ : Type u_2} [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁]
  [MeasurableSpace S₁] [BorelSpace S₁] [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂]
  [FiniteDimensional ℝ S₂] [MeasurableSpace S₂] [BorelSpace S₂] {ι₁ : Type u_3} {ι₂ : Type u_4}
  [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
  {M₂ N₂ : PhyslibColdAtoms.Scattering.Lasers ι₂ S₂} {A B : ℝ} (hM₂ : M₂.OneAtom A B)
  (hN₂ : N₂.OneAtom A B) (e₂ : N₂.energy = M₂.energy) {E : ι₁ → S₁ → ℝ}
  (hE : ∀ (i : ι₁), Continuous (E i)) {t t' σ ρ₀ ρ₁ : ℝ} (hσ : 0 ≤ σ) (hρ : ρ₀ ≤ ρ₁) (c : ι₂ → ℂ)
  (ψ : ι₁ × ι₂ → ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both S₁ S₂))) :
  ∃ v,
    ∀ {M₁ N₁ : PhyslibColdAtoms.Scattering.Lasers ι₁ S₁} {A' B' : ℝ},
      M₁.OneAtom A' B' →
        N₁.OneAtom A' B' →
          M₁.energy = E →
            N₁.energy = E →
              ∀
                {a b a' b' :
                  ℝ →
                    ι₁ × ι₂ →
                      ↥(PhyslibColdAtoms.Scattering.Packet
                          (PhyslibColdAtoms.Scattering.Both S₁ S₂))},
                PhyslibColdAtoms.Scattering.PairPulses M₁ N₁ M₂ N₂ t t' σ ρ₀ ρ₁ a b →
                  PhyslibColdAtoms.Scattering.PairPulses M₁ N₁ M₂ N₂ t t' σ ρ₀ ρ₁ a' b' →
                    a 0 = ψ → a' 0 = v → ∀ (i : ι₁ × ι₂), b' ρ₁ i = c i.2 • b ρ₁ i
```

Hypotheses:

- `[FiniteDimensional ℝ S₁]`
- `[BorelSpace S₁]`
- `[FiniteDimensional ℝ S₂]`
- `[BorelSpace S₂]`
- `hM₂ : M₂.OneAtom A B`
- `hN₂ : N₂.OneAtom A B`
- `e₂ : N₂.energy = M₂.energy`
- `hE : ∀ (i : ι₁), Continuous (E i)`
- `hσ : 0 ≤ σ`
- `hρ : ρ₀ ≤ ρ₁`
