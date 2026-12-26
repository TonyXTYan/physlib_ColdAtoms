# A pulse of light on an atom at a known place

Module `PhyslibColdAtoms.Scattering.LightPulse`, source [`PhyslibColdAtoms/Scattering/LightPulse.lean`](../../../PhyslibColdAtoms/Scattering/LightPulse.lean).

## Overview

Two light beams act on an atom with an excited state and any number of momentum states. The atom is at a known place in the beams. The pulse then acts almost as an ideal pulse on two states. This file bounds how far it is off, for any
pulse shape.

## Key results

* `LightFields.lightShift` : the phase that the light shift gives to all momentum states.
* `InLight.near` : **the pulse of light is an ideal pulse** with a light shift, up to the part `lightOff` of the amplitude. This also holds when the excited states go on to other states at a rate `β`, for instance by the emission of a photon. The
  rate `β` counts like a spread of the detuning, and so drops out for a large detuning.

## Hypotheses

Those of `LightBeams`.

## A. The numbers

### `PhyslibColdAtoms.Scattering.lightSpill`

The amplitude that a pulse of light sends to one of the two next rungs. `w` bounds the coupling to the excited state, `w'` its slope in time, `D` is the detuning, `R` the detuning of a wrong step and `T` the duration.

```lean
def PhyslibColdAtoms.Scattering.lightSpill (w w' D R T : ℝ) : ℝ
```

Definition:

```lean
noncomputable def lightSpill (w w' D R T : ℝ) : ℝ := (w ^ 2 / (2 * D) + T * (w * w' / (2 * D) + w ^ 2 / (4 * D) * (w ^ 2 / D))) / R
```

### `PhyslibColdAtoms.Scattering.lightOff`

**How far a pulse of light is from an ideal pulse**, as a part of the amplitude. `ν` bounds the change of the detuning with the motion of the atom.

```lean
def PhyslibColdAtoms.Scattering.lightOff (w w' D ν R T : ℝ) : ℝ
```

Definition:

```lean
noncomputable def lightOff (w w' D ν R T : ℝ) : ℝ :=
  2 * (w / D * (1 + 2 * lightSpill w w' D R T)) + T * (w ^ 2 / D * (2 * lightSpill w w' D R T) + ((w' + ν * w) * (1 + 2 * lightSpill w w' D R T) + w * (w ^ 2 / D)) / D) + 2 * lightSpill w w' D R T
```

### `PhyslibColdAtoms.Scattering.LightFields.lightShift`

**The phase of the light shift** `(Ω₁² + Ω₂²)/4D` for an atom where the fields have the relative strength `√g`.

```lean
def PhyslibColdAtoms.Scattering.LightFields.lightShift (F : PhyslibColdAtoms.Scattering.LightFields)
  (s₀ s g : ℝ) : ℝ
```

Definition:

```lean
noncomputable def LightFields.lightShift (F : LightFields) (s₀ s g : ℝ) : ℝ := (F.w₁ ^ 2 + F.w₂ ^ 2) / (4 * F.D) * g * ∫ x in s₀..s, F.shape (x - s₀) ^ 2
```

### `PhyslibColdAtoms.Scattering.LightFields.hasDerivAt_lightShift`

```lean
theorem PhyslibColdAtoms.Scattering.LightFields.hasDerivAt_lightShift
  (F : PhyslibColdAtoms.Scattering.LightFields) (s₀ s g : ℝ) :
  HasDerivAt (fun s => F.lightShift s₀ s g)
    ((F.w₁ ^ 2 + F.w₂ ^ 2) / (4 * F.D) * g * F.shape (s - s₀) ^ 2) s
```

## B. Outside the pulse

### `PhyslibColdAtoms.Scattering.Lasers.Turns.still`

While the lasers are off nothing happens.

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.Turns.still.{u_1, u_2} {S : Type u_1} [MeasurableSpace S]
  {ι : Type u_2} [Fintype ι] [DecidableEq ι] {L : PhyslibColdAtoms.Scattering.Lasers ι S}
  {u : S → S} {σ₀ σ₁ : ℝ} {W : ℝ → S → Matrix ι ι ℂ} (h : L.Turns u σ₀ σ₁ W) {a b : ℝ} (ha : σ₀ ≤ a)
  (hab : a ≤ b) (hb : b ≤ σ₁) (off : ∀ s ∈ Set.Ico a b, ∀ (i j : ι), L.strength i j s = 0) (κ : S) :
  W b κ = W a κ
```

Hypotheses:

- `h : L.Turns u σ₀ σ₁ W`
- `ha : σ₀ ≤ a`
- `hab : a ≤ b`
- `hb : b ≤ σ₁`
- `off : ∀ s ∈ Set.Ico a b, ∀ (i j : ι), L.strength i j s = 0`

### `PhyslibColdAtoms.Scattering.Lasers.Turns.stay_near`

**Amplitudes that the lasers leave alone.** The amplitudes `v` don't change under the lasers. Then an atom that is near them stays near them.

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.Turns.stay_near.{u_1, u_2} {S : Type u_1} [MeasurableSpace S]
  {ι : Type u_2} [Fintype ι] [DecidableEq ι] {L : PhyslibColdAtoms.Scattering.Lasers ι S}
  {u : S → S} {σ₀ σ₁ : ℝ} {W : ℝ → S → Matrix ι ι ℂ} (h : L.Turns u σ₀ σ₁ W) (hH : L.Hermitian)
  {a b : ℝ} (ha : σ₀ ≤ a) (hab : a ≤ b) (hb : b ≤ σ₁) {κ : S} (i : ι) {v : EuclideanSpace ℂ ι}
  (rest : ∀ s ∈ Set.Ico a b, L.turnRate u s κ v = 0) :
  ‖PhyslibColdAtoms.Scattering.Lasers.amplitudes W κ i b - v‖ ≤
    ‖PhyslibColdAtoms.Scattering.Lasers.amplitudes W κ i a - v‖
```

Hypotheses:

- `h : L.Turns u σ₀ σ₁ W`
- `hH : L.Hermitian`
- `ha : σ₀ ≤ a`
- `hab : a ≤ b`
- `hb : b ≤ σ₁`
- `rest : ∀ s ∈ Set.Ico a b, L.turnRate u s κ v = 0`

### `PhyslibColdAtoms.Scattering.Lasers.Switched.measurable`

Functions that are switched on and off are measurable.

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.Switched.measurable {f : ℝ → ℂ}
  (h : PhyslibColdAtoms.Scattering.Lasers.Switched f) : Measurable f
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Lasers.Switched f`

## C. The guess

### `PhyslibColdAtoms.Scattering.LightFields.coupleAt`

The coupling at the time `s`, where the fields have the relative strength `q`.

```lean
def PhyslibColdAtoms.Scattering.LightFields.coupleAt.{u_1, u_2} {ρ : Type u_1} {ε : Type u_2}
  (F : PhyslibColdAtoms.Scattering.LightFields) (φ₁ φ₂ : ℝ) (r : ρ → ℤ) (m : ε → Option ℤ)
  (s₀ q s : ℝ) (k i : Fin 2 ⊕ ρ ⊕ ε) : ℂ
```

Definition:

```lean
noncomputable def LightFields.coupleAt (r : ρ → ℤ) (m : ε → Option ℤ) (s₀ q s : ℝ) (k i : Fin 2 ⊕ (ρ ⊕ ε)) : ℂ := F.couple φ₁ φ₂ r m k i * ((F.shape (s - s₀) / 2 * q : ℝ) : ℂ)
```

### `PhyslibColdAtoms.Scattering.LightFields.coupleSlope`

Its slope in time.

```lean
def PhyslibColdAtoms.Scattering.LightFields.coupleSlope.{u_1, u_2} {ρ : Type u_1} {ε : Type u_2}
  (F : PhyslibColdAtoms.Scattering.LightFields) (φ₁ φ₂ : ℝ) (r : ρ → ℤ) (m : ε → Option ℤ)
  (s₀ q s : ℝ) (k i : Fin 2 ⊕ ρ ⊕ ε) : ℂ
```

Definition:

```lean
noncomputable def LightFields.coupleSlope (r : ρ → ℤ) (m : ε → Option ℤ) (s₀ q s : ℝ) (k i : Fin 2 ⊕ (ρ ⊕ ε)) : ℂ := F.couple φ₁ φ₂ r m k i * ((F.slope (s - s₀) / 2 * q : ℝ) : ℂ)
```

### `PhyslibColdAtoms.Scattering.hasDerivAt_coupleAt`

```lean
theorem PhyslibColdAtoms.Scattering.hasDerivAt_coupleAt.{u_1, u_2} {ρ : Type u_1} {ε : Type u_2} {r : ρ → ℤ}
  {m : ε → Option ℤ} {F : PhyslibColdAtoms.Scattering.LightFields} {φ₁ φ₂ : ℝ} (s₀ q s : ℝ)
  (k i : Fin 2 ⊕ ρ ⊕ ε) :
  HasDerivAt (fun s => F.coupleAt φ₁ φ₂ r m s₀ q s k i) (F.coupleSlope φ₁ φ₂ r m s₀ q s k i) s
```

### `PhyslibColdAtoms.Scattering.band_couple`

The couplings are small when the fields are.

```lean
theorem PhyslibColdAtoms.Scattering.band_couple.{u_1, u_2} {ρ : Type u_1} {ε : Type u_2} [Fintype ρ]
  [Fintype ε] {r : ρ → ℤ} {m : ε → Option ℤ} {F : PhyslibColdAtoms.Scattering.LightFields}
  {φ₁ φ₂ : ℝ} (R : PhyslibColdAtoms.Scattering.Rungs r m) {x w : ℝ}
  (hx : (F.w₁ + F.w₂) / 2 * |x| ≤ w) :
  (∀ (k : Fin 2 ⊕ ρ ⊕ ε), ∑ i, ‖F.couple φ₁ φ₂ r m k i * ↑(x / 2)‖ ≤ w) ∧
    ∀ (i : Fin 2 ⊕ ρ ⊕ ε), ∑ k, ‖F.couple φ₁ φ₂ r m k i * ↑(x / 2)‖ ≤ w
```

Hypotheses:

- `R : PhyslibColdAtoms.Scattering.Rungs r m`
- `hx : (F.w₁ + F.w₂) / 2 * |x| ≤ w`

### `PhyslibColdAtoms.Scattering.shifted`

The amplitudes `a` of an ideal pulse on the two states, with the phase of the light shift.

```lean
def PhyslibColdAtoms.Scattering.shifted.{u_1, u_2} {ρ : Type u_1} {ε : Type u_2}
  (F : PhyslibColdAtoms.Scattering.LightFields) (s₀ q : ℝ) (a : ℝ → Fin 2 → ℂ) (s : ℝ) :
  Fin 2 ⊕ ρ ⊕ ε → ℂ
```

Definition:

```lean
noncomputable def shifted (s₀ q : ℝ) (a : ℝ → Fin 2 → ℂ) (s : ℝ) : Fin 2 ⊕ (ρ ⊕ ε) → ℂ := Sum.elim (fun i => ph (-F.lightShift s₀ s (q ^ 2)) * a s i) 0
```

### `PhyslibColdAtoms.Scattering.shifted_inr`

```lean
theorem PhyslibColdAtoms.Scattering.shifted_inr.{u_1, u_2} {ρ : Type u_1} {ε : Type u_2}
  {F : PhyslibColdAtoms.Scattering.LightFields} (s₀ q : ℝ) (a : ℝ → Fin 2 → ℂ) (s : ℝ) (x : ρ ⊕ ε) :
  PhyslibColdAtoms.Scattering.shifted F s₀ q a s (Sum.inr x) = 0
```

### `PhyslibColdAtoms.Scattering.twoSteps_shifted`

**What the light does to the two states**: one step on the ladder with half the Rabi frequency `Ω = Ω₁Ω₂/2|D|`, and the light shift.

```lean
theorem PhyslibColdAtoms.Scattering.twoSteps_shifted.{u_1, u_2} {ρ : Type u_1} {ε : Type u_2} [Fintype ρ]
  [Fintype ε] {r : ρ → ℤ} {m : ε → Option ℤ} {F : PhyslibColdAtoms.Scattering.LightFields}
  {φ₁ φ₂ : ℝ} (R : PhyslibColdAtoms.Scattering.Rungs r m) (En : Fin 2 ⊕ ρ ⊕ ε → ℝ) (s₀ q : ℝ)
  (a : ℝ → Fin 2 → ℂ) (s : ℝ) {i : Fin 2 ⊕ ρ ⊕ ε} {n : ℤ}
  (hi : PhyslibColdAtoms.Scattering.nearRung r i = some n) :
  PhyslibColdAtoms.Scattering.twoSteps F.D En (F.coupleAt φ₁ φ₂ r m s₀ q s) s
      (PhyslibColdAtoms.Scattering.shifted F s₀ q a s) i =
    -Complex.I *
      ∑ b,
        (PhyslibColdAtoms.Scattering.hop (φ₁ - φ₂) n (![0, 1] b) *
                ↑(F.w₁ * F.w₂ * F.shape (s - s₀) ^ 2 / (4 * |F.D|) * q ^ 2) +
              if n = ![0, 1] b then
                ↑((F.w₁ ^ 2 + F.w₂ ^ 2) / (4 * F.D) * q ^ 2 * F.shape (s - s₀) ^ 2)
              else 0) *
            PhyslibQuantumMechanics.Bragg.ph (s * (En i - En (Sum.inl b))) *
          (PhyslibQuantumMechanics.Bragg.ph (-F.lightShift s₀ s (q ^ 2)) * a s b)
```

Hypotheses:

- `R : PhyslibColdAtoms.Scattering.Rungs r m`
- `hi : PhyslibColdAtoms.Scattering.nearRung r i = some n`

### `PhyslibColdAtoms.Scattering.twoSteps_far`

The excited states get nothing in two steps.

```lean
theorem PhyslibColdAtoms.Scattering.twoSteps_far.{u_1, u_2} {ρ : Type u_1} {ε : Type u_2} [Fintype ρ]
  [Fintype ε] {r : ρ → ℤ} {m : ε → Option ℤ} {F : PhyslibColdAtoms.Scattering.LightFields}
  {φ₁ φ₂ : ℝ} (En : Fin 2 ⊕ ρ ⊕ ε → ℝ) (s₀ q s : ℝ) (y : Fin 2 ⊕ ρ ⊕ ε → ℂ) {i : Fin 2 ⊕ ρ ⊕ ε}
  (hi : PhyslibColdAtoms.Scattering.nearRung r i = none) :
  PhyslibColdAtoms.Scattering.twoSteps F.D En (F.coupleAt φ₁ φ₂ r m s₀ q s) s y i = 0
```

Hypotheses:

- `hi : PhyslibColdAtoms.Scattering.nearRung r i = none`

### `PhyslibColdAtoms.Scattering.hasDeriv_shifted`

**The amplitudes of an ideal pulse with the light shift** follow the light, as long as the other rungs are left out.

```lean
theorem PhyslibColdAtoms.Scattering.hasDeriv_shifted.{u_1, u_2} {ρ : Type u_1} {ε : Type u_2} [Fintype ρ]
  [Fintype ε] {r : ρ → ℤ} {m : ε → Option ℤ} {F : PhyslibColdAtoms.Scattering.LightFields}
  {φ₁ φ₂ : ℝ} (R : PhyslibColdAtoms.Scattering.Rungs r m) (En : Fin 2 ⊕ ρ ⊕ ε → ℝ) {s₀ q s : ℝ}
  {a : ℝ → Fin 2 → ℂ}
  (da :
    ∀ (i : Fin 2),
      HasDerivWithinAt (fun s => a s i)
        (-Complex.I *
          ∑ k,
            PhyslibColdAtoms.Scattering.hop (φ₁ - φ₂) (![0, 1] i) (![0, 1] k) *
                  ↑(F.w₁ * F.w₂ * F.shape (s - s₀) ^ 2 / (4 * |F.D|) * q ^ 2) *
                PhyslibQuantumMechanics.Bragg.ph (s * (En (Sum.inl i) - En (Sum.inl k))) *
              a s k)
        (Set.Ici s) s)
  (i : Fin 2) :
  HasDerivWithinAt (fun s => PhyslibColdAtoms.Scattering.shifted F s₀ q a s (Sum.inl i))
    (PhyslibColdAtoms.Scattering.twoSteps F.D En (F.coupleAt φ₁ φ₂ r m s₀ q s) s
      (PhyslibColdAtoms.Scattering.shifted F s₀ q a s) (Sum.inl i))
    (Set.Ici s) s
```

Hypotheses:

- `R : PhyslibColdAtoms.Scattering.Rungs r m`
- `da : ∀ (i : Fin 2), HasDerivWithinAt (fun s => a s i) (-Complex.I * ∑ k, PhyslibColdAtoms.Scattering.hop (φ₁ - φ₂) (![0, 1] i) (![0, 1] k) * ↑(F.w₁ * F.w₂ * F.shape (s - s₀) ^ 2 / (4 * |F.D|) * q ^ 2) * PhyslibQuantumMechanics.Bragg.ph (s * (En (Sum.inl i) - En (Sum.inl k))) * a s k) (Set.Ici s) s`

## D. The atoms that go to the next rungs

### `PhyslibColdAtoms.Scattering.continuous_coupleAt`

```lean
theorem PhyslibColdAtoms.Scattering.continuous_coupleAt.{u_1, u_2} {ρ : Type u_1} {ε : Type u_2} {r : ρ → ℤ}
  {m : ε → Option ℤ} {F : PhyslibColdAtoms.Scattering.LightFields} {φ₁ φ₂ : ℝ} (s₀ q : ℝ)
  (k i : Fin 2 ⊕ ρ ⊕ ε) : Continuous fun s => F.coupleAt φ₁ φ₂ r m s₀ q s k i
```

### `PhyslibColdAtoms.Scattering.continuous_shifted`

```lean
theorem PhyslibColdAtoms.Scattering.continuous_shifted.{u_1, u_2} {ρ : Type u_1} {ε : Type u_2}
  {F : PhyslibColdAtoms.Scattering.LightFields} {s₀ q : ℝ} {a : ℝ → Fin 2 → ℂ}
  (ca : ∀ (i : Fin 2), Continuous fun s => a s i) (i : Fin 2 ⊕ ρ ⊕ ε) :
  Continuous fun s => PhyslibColdAtoms.Scattering.shifted F s₀ q a s i
```

Hypotheses:

- `ca : ∀ (i : Fin 2), Continuous fun s => a s i`

### `PhyslibColdAtoms.Scattering.continuous_twoSteps_shifted`

```lean
theorem PhyslibColdAtoms.Scattering.continuous_twoSteps_shifted.{u_1, u_2} {ρ : Type u_1} {ε : Type u_2}
  [Fintype ρ] [Fintype ε] {r : ρ → ℤ} {m : ε → Option ℤ}
  {F : PhyslibColdAtoms.Scattering.LightFields} {φ₁ φ₂ : ℝ} (En : Fin 2 ⊕ ρ ⊕ ε → ℝ) {s₀ q : ℝ}
  {a : ℝ → Fin 2 → ℂ} (ca : ∀ (i : Fin 2), Continuous fun s => a s i) (i : Fin 2 ⊕ ρ ⊕ ε) :
  Continuous fun s =>
    PhyslibColdAtoms.Scattering.twoSteps F.D En (F.coupleAt φ₁ φ₂ r m s₀ q s) s
      (PhyslibColdAtoms.Scattering.shifted F s₀ q a s) i
```

Hypotheses:

- `ca : ∀ (i : Fin 2), Continuous fun s => a s i`

### `PhyslibColdAtoms.Scattering.beyond`

The amplitudes on the other rungs.

```lean
def PhyslibColdAtoms.Scattering.beyond.{u_1, u_2} {ρ : Type u_1} {ε : Type u_2} [Fintype ρ] [Fintype ε]
  (F : PhyslibColdAtoms.Scattering.LightFields) (φ₁ φ₂ : ℝ) (r : ρ → ℤ) (m : ε → Option ℤ)
  (En : Fin 2 ⊕ ρ ⊕ ε → ℝ) (s₀ q : ℝ) (a : ℝ → Fin 2 → ℂ) (s : ℝ) : Fin 2 ⊕ ρ ⊕ ε → ℂ
```

Definition:

```lean
noncomputable def beyond (r : ρ → ℤ) (m : ε → Option ℤ) (En : Fin 2 ⊕ (ρ ⊕ ε) → ℝ) (s₀ q : ℝ) (a : ℝ → Fin 2 → ℂ) (s : ℝ) : Fin 2 ⊕ (ρ ⊕ ε) → ℂ :=
  Sum.elim 0 (Sum.elim (fun j => ∫ x in s₀..s, twoSteps F.D En (F.coupleAt φ₁ φ₂ r m s₀ q x) x (shifted F s₀ q a x) (.inr (.inl j))) 0)
```

### `PhyslibColdAtoms.Scattering.hasDeriv_guess`

What an ideal pulse with the light shift would do in the light of the two beams: the two states, and what goes to the others.

```lean
theorem PhyslibColdAtoms.Scattering.hasDeriv_guess.{u_1, u_2} {ρ : Type u_1} {ε : Type u_2} [Fintype ρ]
  [Fintype ε] {r : ρ → ℤ} {m : ε → Option ℤ} {F : PhyslibColdAtoms.Scattering.LightFields}
  {φ₁ φ₂ : ℝ} (R : PhyslibColdAtoms.Scattering.Rungs r m) (En : Fin 2 ⊕ ρ ⊕ ε → ℝ) {s₀ q s : ℝ}
  {a : ℝ → Fin 2 → ℂ} (ca : ∀ (i : Fin 2), Continuous fun s => a s i)
  (da :
    ∀ (i : Fin 2),
      HasDerivWithinAt (fun s => a s i)
        (-Complex.I *
          ∑ k,
            PhyslibColdAtoms.Scattering.hop (φ₁ - φ₂) (![0, 1] i) (![0, 1] k) *
                  ↑(F.w₁ * F.w₂ * F.shape (s - s₀) ^ 2 / (4 * |F.D|) * q ^ 2) *
                PhyslibQuantumMechanics.Bragg.ph (s * (En (Sum.inl i) - En (Sum.inl k))) *
              a s k)
        (Set.Ici s) s) :
  HasDerivWithinAt
    (fun s =>
      PhyslibColdAtoms.Scattering.shifted F s₀ q a s +
        PhyslibColdAtoms.Scattering.beyond F φ₁ φ₂ r m En s₀ q a s)
    (PhyslibColdAtoms.Scattering.twoSteps F.D En (F.coupleAt φ₁ φ₂ r m s₀ q s) s
      (PhyslibColdAtoms.Scattering.shifted F s₀ q a s))
    (Set.Ici s) s
```

Hypotheses:

- `R : PhyslibColdAtoms.Scattering.Rungs r m`
- `ca : ∀ (i : Fin 2), Continuous fun s => a s i`
- `da : ∀ (i : Fin 2), HasDerivWithinAt (fun s => a s i) (-Complex.I * ∑ k, PhyslibColdAtoms.Scattering.hop (φ₁ - φ₂) (![0, 1] i) (![0, 1] k) * ↑(F.w₁ * F.w₂ * F.shape (s - s₀) ^ 2 / (4 * |F.D|) * q ^ 2) * PhyslibQuantumMechanics.Bragg.ph (s * (En (Sum.inl i) - En (Sum.inl k))) * a s k) (Set.Ici s) s`

### `PhyslibColdAtoms.Scattering.norm_through_onFar`

Couplings between the states in `ε` don't see the others.

```lean
theorem PhyslibColdAtoms.Scattering.norm_through_onFar.{u_1, u_2} {ρ : Type u_1} {ε : Type u_2} [Fintype ρ]
  [Fintype ε] (K : ε → ε → ℂ) (x : Fin 2 ⊕ ρ ⊕ ε → ℂ) :
  ‖PhyslibColdAtoms.Scattering.vec
        (PhyslibColdAtoms.Scattering.through (PhyslibColdAtoms.Scattering.onFar K) x)‖ =
    ‖PhyslibColdAtoms.Scattering.vec
        (PhyslibColdAtoms.Scattering.through K fun e => x (Sum.inr (Sum.inr e)))‖
```

### `PhyslibColdAtoms.Scattering.PassOn`

**The excited states go on to others at most at the rate `b`.** `K` are the couplings of all states in `ε` with each other, and `m` tells which of them are the excited states that the beams reach.

```lean
def PhyslibColdAtoms.Scattering.PassOn.{u_2} {ε : Type u_2} [Fintype ε] (m : ε → Option ℤ)
  (K : ε → ε → ℂ) (b : ℝ) : Prop
```

Definition:

```lean
def PassOn (m : ε → Option ℤ) (K : ε → ε → ℂ) (b : ℝ) : Prop := ∀ x : ε → ℂ, (∀ e, m e = none → x e = 0) → ‖vec (through K x)‖ ≤ b * ‖vec x‖
```

### `PhyslibColdAtoms.Scattering.InLight`

**An atom at one place in the light**, with one momentum: what the bounds need. `a` are the amplitudes of an ideal pulse with this strength, and `q` the relative strength of the fields. `K` are the other couplings of the excited states.

```lean
structure PhyslibColdAtoms.Scattering.InLight.{u_1, u_2} {ρ : Type u_1} {ε : Type u_2} [Fintype ε]
  (F : PhyslibColdAtoms.Scattering.LightFields) (φ₁ φ₂ : ℝ) (r : ρ → ℤ) (m : ε → Option ℤ)
  (En : Fin 2 ⊕ ρ ⊕ ε → ℝ) (K : ℝ → ε → ε → ℂ) (s₀ T q w w' ν β G : ℝ) (a : ℝ → Fin 2 → ℂ) : Prop
```

Definition:

```lean
structure InLight (r : ρ → ℤ) (m : ε → Option ℤ) (En : Fin 2 ⊕ (ρ ⊕ ε) → ℝ) (K : ℝ → ε → ε → ℂ) (s₀ T q w w' ν β G : ℝ) (a : ℝ → Fin 2 → ℂ) : Prop where
  rungs : Rungs r m
  q_nonneg : 0 ≤ q
  T_nonneg : 0 ≤ T
  cont : ∀ i, Continuous fun s => a s i
  ideal : ∀ s ∈ Ico s₀ (s₀ + T), ∀ i : Fin 2, HasDerivWithinAt (fun s => a s i) (-Complex.I * ∑ k : Fin 2, hop (φ₁ - φ₂) (![0, 1] i) (![0, 1] k) * (F.w₁ * F.w₂ * F.shape (s - s₀) ^ 2 / (4 * |F.D|) * q ^ 2 : ℝ) *
      ph (s * (En (.inl i) - En (.inl k))) * a s k) (Ici s) s
  size : ∀ s ∈ Icc s₀ (s₀ + T), ‖vec (a s)‖ ≤ 1
  field : ∀ s ∈ Icc 0 T, (F.w₁ + F.w₂) / 2 * |F.shape s| * q ≤ w
  slope : ∀ s ∈ Icc 0 T, (F.w₁ + F.w₂) / 2 * |F.slope s| * q ≤ w'
  gap_pos : 0 < G
  gap : ∀ j (b : Fin 2), (r j = ![0, 1] b + 1 ∨ ![0, 1] b = r j + 1) → G ≤ |En (.inr (.inl j)) - En (.inl b)|
  ν_nonneg : 0 ≤ ν
  drift : ∀ e k i n, m e = some k → nearRung r i = some n → -1 ≤ n → n ≤ 2 → (n = k ∨ n = k + 1) → |En (.inr (.inr e)) - En i + F.D| ≤ ν
  β_nonneg : 0 ≤ β
  symm : ∀ s e e', conj (K s e e') = K s e' e
  passOn : ∀ s ∈ Ico s₀ (s₀ + T), PassOn m (K s) β
```

### `PhyslibColdAtoms.Scattering.InLight.w_nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.InLight.w_nonneg.{u_1, u_2} {ρ : Type u_1} {ε : Type u_2} [Fintype ε]
  {r : ρ → ℤ} {m : ε → Option ℤ} {F : PhyslibColdAtoms.Scattering.LightFields} {φ₁ φ₂ : ℝ}
  {En : Fin 2 ⊕ ρ ⊕ ε → ℝ} {K : ℝ → ε → ε → ℂ} {s₀ T q w w' ν β G : ℝ} {a : ℝ → Fin 2 → ℂ}
  (h : PhyslibColdAtoms.Scattering.InLight F φ₁ φ₂ r m En K s₀ T q w w' ν β G a) : 0 ≤ w
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.InLight F φ₁ φ₂ r m En K s₀ T q w w' ν β G a`

### `PhyslibColdAtoms.Scattering.InLight.w'_nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.InLight.w'_nonneg.{u_1, u_2} {ρ : Type u_1} {ε : Type u_2} [Fintype ε]
  {r : ρ → ℤ} {m : ε → Option ℤ} {F : PhyslibColdAtoms.Scattering.LightFields} {φ₁ φ₂ : ℝ}
  {En : Fin 2 ⊕ ρ ⊕ ε → ℝ} {K : ℝ → ε → ε → ℂ} {s₀ T q w w' ν β G : ℝ} {a : ℝ → Fin 2 → ℂ}
  (h : PhyslibColdAtoms.Scattering.InLight F φ₁ φ₂ r m En K s₀ T q w w' ν β G a) : 0 ≤ w'
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.InLight F φ₁ φ₂ r m En K s₀ T q w w' ν β G a`

### `PhyslibColdAtoms.Scattering.InLight.spill_nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.InLight.spill_nonneg.{u_1, u_2} {ρ : Type u_1} {ε : Type u_2}
  [Fintype ε] {r : ρ → ℤ} {m : ε → Option ℤ} {F : PhyslibColdAtoms.Scattering.LightFields}
  {φ₁ φ₂ : ℝ} {En : Fin 2 ⊕ ρ ⊕ ε → ℝ} {K : ℝ → ε → ε → ℂ} {s₀ T q w w' ν β G : ℝ}
  {a : ℝ → Fin 2 → ℂ}
  (h : PhyslibColdAtoms.Scattering.InLight F φ₁ φ₂ r m En K s₀ T q w w' ν β G a) :
  0 ≤ PhyslibColdAtoms.Scattering.lightSpill w w' |F.D| G T
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.InLight F φ₁ φ₂ r m En K s₀ T q w w' ν β G a`

### `PhyslibColdAtoms.Scattering.InLight.coupleAt_eq`

```lean
theorem PhyslibColdAtoms.Scattering.InLight.coupleAt_eq.{u_1, u_2} {ρ : Type u_1} {ε : Type u_2} {r : ρ → ℤ}
  {m : ε → Option ℤ} {F : PhyslibColdAtoms.Scattering.LightFields} {φ₁ φ₂ s₀ q : ℝ} (s : ℝ) :
  F.coupleAt φ₁ φ₂ r m s₀ q s = fun k i => F.couple φ₁ φ₂ r m k i * ↑(F.shape (s - s₀) * q / 2)
```

### `PhyslibColdAtoms.Scattering.InLight.coupleSlope_eq`

```lean
theorem PhyslibColdAtoms.Scattering.InLight.coupleSlope_eq.{u_1, u_2} {ρ : Type u_1} {ε : Type u_2}
  {r : ρ → ℤ} {m : ε → Option ℤ} {F : PhyslibColdAtoms.Scattering.LightFields} {φ₁ φ₂ s₀ q : ℝ}
  (s : ℝ) :
  F.coupleSlope φ₁ φ₂ r m s₀ q s = fun k i => F.couple φ₁ φ₂ r m k i * ↑(F.slope (s - s₀) * q / 2)
```

### `PhyslibColdAtoms.Scattering.InLight.band`

```lean
theorem PhyslibColdAtoms.Scattering.InLight.band.{u_1, u_2} {ρ : Type u_1} {ε : Type u_2} [Fintype ρ]
  [Fintype ε] {r : ρ → ℤ} {m : ε → Option ℤ} {F : PhyslibColdAtoms.Scattering.LightFields}
  {φ₁ φ₂ : ℝ} {En : Fin 2 ⊕ ρ ⊕ ε → ℝ} {K : ℝ → ε → ε → ℂ} {s₀ T q w w' ν β G : ℝ}
  {a : ℝ → Fin 2 → ℂ} (h : PhyslibColdAtoms.Scattering.InLight F φ₁ φ₂ r m En K s₀ T q w w' ν β G a)
  {s : ℝ} (hs : s ∈ Set.Icc s₀ (s₀ + T)) :
  PhyslibColdAtoms.Scattering.Band (F.coupleAt φ₁ φ₂ r m s₀ q s) w ∧
    PhyslibColdAtoms.Scattering.Band (fun i k => (starRingEnd ℂ) (F.coupleAt φ₁ φ₂ r m s₀ q s k i))
      w
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.InLight F φ₁ φ₂ r m En K s₀ T q w w' ν β G a`
- `hs : s ∈ Set.Icc s₀ (s₀ + T)`

### `PhyslibColdAtoms.Scattering.InLight.band_slope`

```lean
theorem PhyslibColdAtoms.Scattering.InLight.band_slope.{u_1, u_2} {ρ : Type u_1} {ε : Type u_2} [Fintype ρ]
  [Fintype ε] {r : ρ → ℤ} {m : ε → Option ℤ} {F : PhyslibColdAtoms.Scattering.LightFields}
  {φ₁ φ₂ : ℝ} {En : Fin 2 ⊕ ρ ⊕ ε → ℝ} {K : ℝ → ε → ε → ℂ} {s₀ T q w w' ν β G : ℝ}
  {a : ℝ → Fin 2 → ℂ} (h : PhyslibColdAtoms.Scattering.InLight F φ₁ φ₂ r m En K s₀ T q w w' ν β G a)
  {s : ℝ} (hs : s ∈ Set.Icc s₀ (s₀ + T)) :
  PhyslibColdAtoms.Scattering.Band (F.coupleSlope φ₁ φ₂ r m s₀ q s) w'
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.InLight F φ₁ φ₂ r m En K s₀ T q w w' ν β G a`
- `hs : s ∈ Set.Icc s₀ (s₀ + T)`

### `PhyslibColdAtoms.Scattering.InLight.norm_shifted_apply_le`

```lean
theorem PhyslibColdAtoms.Scattering.InLight.norm_shifted_apply_le.{u_1, u_2} {ρ : Type u_1} {ε : Type u_2}
  [Fintype ε] {r : ρ → ℤ} {m : ε → Option ℤ} {F : PhyslibColdAtoms.Scattering.LightFields}
  {φ₁ φ₂ : ℝ} {En : Fin 2 ⊕ ρ ⊕ ε → ℝ} {K : ℝ → ε → ε → ℂ} {s₀ T q w w' ν β G : ℝ}
  {a : ℝ → Fin 2 → ℂ} (h : PhyslibColdAtoms.Scattering.InLight F φ₁ φ₂ r m En K s₀ T q w w' ν β G a)
  {s : ℝ} (hs : s ∈ Set.Icc s₀ (s₀ + T)) (b : Fin 2) :
  ‖PhyslibColdAtoms.Scattering.shifted F s₀ q a s (Sum.inl b)‖ ≤ 1
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.InLight F φ₁ φ₂ r m En K s₀ T q w w' ν β G a`
- `hs : s ∈ Set.Icc s₀ (s₀ + T)`

### `PhyslibColdAtoms.Scattering.InLight.norm_shifted_le`

```lean
theorem PhyslibColdAtoms.Scattering.InLight.norm_shifted_le.{u_1, u_2} {ρ : Type u_1} {ε : Type u_2}
  [Fintype ρ] [Fintype ε] {r : ρ → ℤ} {m : ε → Option ℤ}
  {F : PhyslibColdAtoms.Scattering.LightFields} {φ₁ φ₂ : ℝ} {En : Fin 2 ⊕ ρ ⊕ ε → ℝ}
  {K : ℝ → ε → ε → ℂ} {s₀ T q w w' ν β G : ℝ} {a : ℝ → Fin 2 → ℂ}
  (h : PhyslibColdAtoms.Scattering.InLight F φ₁ φ₂ r m En K s₀ T q w w' ν β G a) {s : ℝ}
  (hs : s ∈ Set.Icc s₀ (s₀ + T)) :
  ‖PhyslibColdAtoms.Scattering.vec (PhyslibColdAtoms.Scattering.shifted F s₀ q a s)‖ ≤ 1
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.InLight F φ₁ φ₂ r m En K s₀ T q w w' ν β G a`
- `hs : s ∈ Set.Icc s₀ (s₀ + T)`

### `PhyslibColdAtoms.Scattering.InLight.norm_twoSteps_shifted_le`

```lean
theorem PhyslibColdAtoms.Scattering.InLight.norm_twoSteps_shifted_le.{u_1, u_2} {ρ : Type u_1}
  {ε : Type u_2} [Fintype ρ] [Fintype ε] {r : ρ → ℤ} {m : ε → Option ℤ}
  {F : PhyslibColdAtoms.Scattering.LightFields} {φ₁ φ₂ : ℝ} {En : Fin 2 ⊕ ρ ⊕ ε → ℝ}
  {K : ℝ → ε → ε → ℂ} {s₀ T q w w' ν β G : ℝ} {a : ℝ → Fin 2 → ℂ}
  (h : PhyslibColdAtoms.Scattering.InLight F φ₁ φ₂ r m En K s₀ T q w w' ν β G a) {s : ℝ}
  (hs : s ∈ Set.Icc s₀ (s₀ + T)) :
  ‖PhyslibColdAtoms.Scattering.vec
        (PhyslibColdAtoms.Scattering.twoSteps F.D En (F.coupleAt φ₁ φ₂ r m s₀ q s) s
          (PhyslibColdAtoms.Scattering.shifted F s₀ q a s))‖ ≤
    w ^ 2 / |F.D|
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.InLight F φ₁ φ₂ r m En K s₀ T q w w' ν β G a`
- `hs : s ∈ Set.Icc s₀ (s₀ + T)`

### `PhyslibColdAtoms.Scattering.InLight.strength_le`

The strength of the pulse and its slope.

```lean
theorem PhyslibColdAtoms.Scattering.InLight.strength_le.{u_1, u_2} {ρ : Type u_1} {ε : Type u_2} [Fintype ε]
  {r : ρ → ℤ} {m : ε → Option ℤ} {F : PhyslibColdAtoms.Scattering.LightFields} {φ₁ φ₂ : ℝ}
  {En : Fin 2 ⊕ ρ ⊕ ε → ℝ} {K : ℝ → ε → ε → ℂ} {s₀ T q w w' ν β G : ℝ} {a : ℝ → Fin 2 → ℂ}
  (h : PhyslibColdAtoms.Scattering.InLight F φ₁ φ₂ r m En K s₀ T q w w' ν β G a) {x : ℝ}
  (hx : x ∈ Set.Icc s₀ (s₀ + T)) :
  |F.w₁ * F.w₂ * F.shape (x - s₀) ^ 2 / (4 * |F.D|) * q ^ 2| ≤ w ^ 2 / (4 * |F.D|) ∧
    |F.w₁ * F.w₂ * (2 * F.shape (x - s₀) * F.slope (x - s₀)) / (4 * |F.D|) * q ^ 2| ≤
      w * w' / (2 * |F.D|)
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.InLight F φ₁ φ₂ r m En K s₀ T q w w' ν β G a`
- `hx : x ∈ Set.Icc s₀ (s₀ + T)`

### `PhyslibColdAtoms.Scattering.InLight.norm_next_le`

**Few atoms go to the next rung.**

```lean
theorem PhyslibColdAtoms.Scattering.InLight.norm_next_le.{u_1, u_2} {ρ : Type u_1} {ε : Type u_2}
  [Fintype ρ] [Fintype ε] {r : ρ → ℤ} {m : ε → Option ℤ}
  {F : PhyslibColdAtoms.Scattering.LightFields} {φ₁ φ₂ : ℝ} {En : Fin 2 ⊕ ρ ⊕ ε → ℝ}
  {K : ℝ → ε → ε → ℂ} {s₀ T q w w' ν β G : ℝ} {a : ℝ → Fin 2 → ℂ}
  (h : PhyslibColdAtoms.Scattering.InLight F φ₁ φ₂ r m En K s₀ T q w w' ν β G a) {s : ℝ}
  (hs : s ∈ Set.Icc s₀ (s₀ + T)) {j : ρ} {b : Fin 2}
  (hj : r j = ![0, 1] b + 1 ∨ ![0, 1] b = r j + 1)
  (only :
    ∀ (b' : Fin 2), b' ≠ b → PhyslibColdAtoms.Scattering.hop (φ₁ - φ₂) (r j) (![0, 1] b') = 0) :
  ‖∫ (x : ℝ) in s₀..s,
        PhyslibColdAtoms.Scattering.twoSteps F.D En (F.coupleAt φ₁ φ₂ r m s₀ q x) x
          (PhyslibColdAtoms.Scattering.shifted F s₀ q a x) (Sum.inr (Sum.inl j))‖ ≤
    PhyslibColdAtoms.Scattering.lightSpill w w' |F.D| G T
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.InLight F φ₁ φ₂ r m En K s₀ T q w w' ν β G a`
- `hs : s ∈ Set.Icc s₀ (s₀ + T)`
- `hj : r j = ![0, 1] b + 1 ∨ ![0, 1] b = r j + 1`
- `only : ∀ (b' : Fin 2), b' ≠ b → PhyslibColdAtoms.Scattering.hop (φ₁ - φ₂) (r j) (![0, 1] b') = 0`

### `PhyslibColdAtoms.Scattering.InLight.step_eq_zero`

No atom goes further than one step at once.

```lean
theorem PhyslibColdAtoms.Scattering.InLight.step_eq_zero.{u_1, u_2} {ρ : Type u_1} {ε : Type u_2}
  [Fintype ρ] [Fintype ε] {r : ρ → ℤ} {m : ε → Option ℤ}
  {F : PhyslibColdAtoms.Scattering.LightFields} {φ₁ φ₂ : ℝ} {En : Fin 2 ⊕ ρ ⊕ ε → ℝ}
  {K : ℝ → ε → ε → ℂ} {s₀ T q w w' ν β G : ℝ} {a : ℝ → Fin 2 → ℂ}
  (h : PhyslibColdAtoms.Scattering.InLight F φ₁ φ₂ r m En K s₀ T q w w' ν β G a) {j : ρ}
  (h1 : r j ≠ -1) (h2 : r j ≠ 2) (x : ℝ) :
  PhyslibColdAtoms.Scattering.twoSteps F.D En (F.coupleAt φ₁ φ₂ r m s₀ q x) x
      (PhyslibColdAtoms.Scattering.shifted F s₀ q a x) (Sum.inr (Sum.inl j)) =
    0
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.InLight F φ₁ φ₂ r m En K s₀ T q w w' ν β G a`
- `h1 : r j ≠ -1`
- `h2 : r j ≠ 2`

### `PhyslibColdAtoms.Scattering.InLight.norm_beyond_le`

**Few atoms leave the two states.**

```lean
theorem PhyslibColdAtoms.Scattering.InLight.norm_beyond_le.{u_1, u_2} {ρ : Type u_1} {ε : Type u_2}
  [Fintype ρ] [Fintype ε] {r : ρ → ℤ} {m : ε → Option ℤ}
  {F : PhyslibColdAtoms.Scattering.LightFields} {φ₁ φ₂ : ℝ} {En : Fin 2 ⊕ ρ ⊕ ε → ℝ}
  {K : ℝ → ε → ε → ℂ} {s₀ T q w w' ν β G : ℝ} {a : ℝ → Fin 2 → ℂ}
  (h : PhyslibColdAtoms.Scattering.InLight F φ₁ φ₂ r m En K s₀ T q w w' ν β G a) {s : ℝ}
  (hs : s ∈ Set.Icc s₀ (s₀ + T)) :
  ‖PhyslibColdAtoms.Scattering.vec (PhyslibColdAtoms.Scattering.beyond F φ₁ φ₂ r m En s₀ q a s)‖ ≤
    2 * PhyslibColdAtoms.Scattering.lightSpill w w' |F.D| G T
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.InLight F φ₁ φ₂ r m En K s₀ T q w w' ν β G a`
- `hs : s ∈ Set.Icc s₀ (s₀ + T)`

### `PhyslibColdAtoms.Scattering.InLight.beyond_support`

Only the next rungs are in the guess.

```lean
theorem PhyslibColdAtoms.Scattering.InLight.beyond_support.{u_1, u_2} {ρ : Type u_1} {ε : Type u_2}
  [Fintype ρ] [Fintype ε] {r : ρ → ℤ} {m : ε → Option ℤ}
  {F : PhyslibColdAtoms.Scattering.LightFields} {φ₁ φ₂ : ℝ} {En : Fin 2 ⊕ ρ ⊕ ε → ℝ}
  {K : ℝ → ε → ε → ℂ} {s₀ T q w w' ν β G : ℝ} {a : ℝ → Fin 2 → ℂ}
  (h : PhyslibColdAtoms.Scattering.InLight F φ₁ φ₂ r m En K s₀ T q w w' ν β G a) (s : ℝ) {j : ρ}
  (hj : PhyslibColdAtoms.Scattering.beyond F φ₁ φ₂ r m En s₀ q a s (Sum.inr (Sum.inl j)) ≠ 0) :
  -1 ≤ r j ∧ r j ≤ 2
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.InLight F φ₁ φ₂ r m En K s₀ T q w w' ν β G a`
- `hj : PhyslibColdAtoms.Scattering.beyond F φ₁ φ₂ r m En s₀ q a s (Sum.inr (Sum.inl j)) ≠ 0`

### `PhyslibColdAtoms.Scattering.InLight.near`

**A pulse of light is an ideal pulse with a light shift**, up to the part `lightOff` of the amplitude. `f` are the amplitudes of the atom in all its states, and of everything that the excited states go on to.

```lean
theorem PhyslibColdAtoms.Scattering.InLight.near.{u_1, u_2} {ρ : Type u_1} {ε : Type u_2} [Fintype ρ]
  [Fintype ε] {r : ρ → ℤ} {m : ε → Option ℤ} {F : PhyslibColdAtoms.Scattering.LightFields}
  {φ₁ φ₂ : ℝ} {En : Fin 2 ⊕ ρ ⊕ ε → ℝ} {K : ℝ → ε → ε → ℂ} {s₀ T q w w' ν β G : ℝ}
  {a : ℝ → Fin 2 → ℂ} (h : PhyslibColdAtoms.Scattering.InLight F φ₁ φ₂ r m En K s₀ T q w w' ν β G a)
  {f : ℝ → Fin 2 ⊕ ρ ⊕ ε → ℂ} (cf : ContinuousOn f (Set.Icc s₀ (s₀ + T)))
  (df :
    ∀ s ∈ Set.Ico s₀ (s₀ + T),
      HasDerivWithinAt f
        (PhyslibColdAtoms.Scattering.lightRate En (F.coupleAt φ₁ φ₂ r m s₀ q s) s (f s) +
          PhyslibColdAtoms.Scattering.through (PhyslibColdAtoms.Scattering.onFar (K s)) (f s))
        (Set.Ici s) s)
  (start : f s₀ = PhyslibColdAtoms.Scattering.shifted F s₀ q a s₀) :
  ‖PhyslibColdAtoms.Scattering.vec (f (s₀ + T)) -
        PhyslibColdAtoms.Scattering.vec (PhyslibColdAtoms.Scattering.shifted F s₀ q a (s₀ + T))‖ ≤
    PhyslibColdAtoms.Scattering.lightOff w w' |F.D| (ν + β) G T
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.InLight F φ₁ φ₂ r m En K s₀ T q w w' ν β G a`
- `cf : ContinuousOn f (Set.Icc s₀ (s₀ + T))`
- `df : ∀ s ∈ Set.Ico s₀ (s₀ + T), HasDerivWithinAt f (PhyslibColdAtoms.Scattering.lightRate En (F.coupleAt φ₁ φ₂ r m s₀ q s) s (f s) + PhyslibColdAtoms.Scattering.through (PhyslibColdAtoms.Scattering.onFar (K s)) (f s)) (Set.Ici s) s`
- `start : f s₀ = PhyslibColdAtoms.Scattering.shifted F s₀ q a s₀`
