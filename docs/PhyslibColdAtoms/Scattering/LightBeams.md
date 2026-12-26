# Two light beams and an excited state

Module `PhyslibColdAtoms.Scattering.LightBeams`, source [`PhyslibColdAtoms/Scattering/LightBeams.lean`](../../../PhyslibColdAtoms/Scattering/LightBeams.lean).

## Overview

A laser pulse that gives an atom a momentum is made of two light beams. One takes the atom to its excited state, and the other brings it back, one step up the ladder. This file writes down the equation of motion of an atom
with its excited state in each momentum state, in beams of any profile and pulses of any shape.

## Key results

* `LightFields` : the two beams of a pulse. They make a pulse with the Rabi frequency `Ω₁Ω₂/2D`.
* `lightLasers` : the lasers of the whole atom.
* `sum_two_steps` : **two steps over the excited state are one step on the ladder**, or no step with a light shift.

## Hypotheses

The light turns with one frequency (rotating wave), and no light is emitted.

## A. The beams

### `PhyslibColdAtoms.Scattering.LightFields`

**The two light beams of a pulse**, with the Rabi frequencies `w₁ f(s)` and `w₂ f(s)`, both `D` above the resonance, so that the light shifts are positive.

```lean
structure PhyslibColdAtoms.Scattering.LightFields : Type
```

Definition:

```lean
structure LightFields where
  shape : ℝ → ℝ
  slope : ℝ → ℝ
  deriv : ∀ s, HasDerivAt shape (slope s) s
  w₁ : ℝ
  w₂ : ℝ
  D : ℝ
  w₁_nonneg : 0 ≤ w₁
  w₂_nonneg : 0 ≤ w₂
  D_pos : 0 < D
```

### `PhyslibColdAtoms.Scattering.LightFields.continuous_shape`

```lean
theorem PhyslibColdAtoms.Scattering.LightFields.continuous_shape
  (F : PhyslibColdAtoms.Scattering.LightFields) : Continuous F.shape
```

### `PhyslibColdAtoms.Scattering.LightFields.amp`

The coupling of the atom on the rung `n` to the excited state on the rung `m`: the first beam couples equal rungs, and the second one the rung above.

```lean
def PhyslibColdAtoms.Scattering.LightFields.amp (F : PhyslibColdAtoms.Scattering.LightFields)
  (φ₁ φ₂ : ℝ) (m n : ℤ) : ℂ
```

Definition:

```lean
noncomputable def amp (φ₁ φ₂ : ℝ) (m n : ℤ) : ℂ := if n = m then F.w₁ * ph φ₁ else if n = m + 1 then F.w₂ * ph φ₂ else 0
```

### `PhyslibColdAtoms.Scattering.LightFields.amp_self`

```lean
theorem PhyslibColdAtoms.Scattering.LightFields.amp_self (F : PhyslibColdAtoms.Scattering.LightFields)
  (φ₁ φ₂ : ℝ) (m : ℤ) : F.amp φ₁ φ₂ m m = ↑F.w₁ * PhyslibQuantumMechanics.Bragg.ph φ₁
```

### `PhyslibColdAtoms.Scattering.LightFields.amp_above`

```lean
theorem PhyslibColdAtoms.Scattering.LightFields.amp_above (F : PhyslibColdAtoms.Scattering.LightFields)
  (φ₁ φ₂ : ℝ) (m : ℤ) : F.amp φ₁ φ₂ m (m + 1) = ↑F.w₂ * PhyslibQuantumMechanics.Bragg.ph φ₂
```

### `PhyslibColdAtoms.Scattering.LightFields.amp_eq_zero`

```lean
theorem PhyslibColdAtoms.Scattering.LightFields.amp_eq_zero (F : PhyslibColdAtoms.Scattering.LightFields)
  {φ₁ φ₂ : ℝ} {m n : ℤ} (h : n ≠ m) (h' : n ≠ m + 1) : F.amp φ₁ φ₂ m n = 0
```

Hypotheses:

- `h : n ≠ m`
- `h' : n ≠ m + 1`

### `PhyslibColdAtoms.Scattering.LightFields.norm_amp_le`

```lean
theorem PhyslibColdAtoms.Scattering.LightFields.norm_amp_le (F : PhyslibColdAtoms.Scattering.LightFields)
  (φ₁ φ₂ : ℝ) (m n : ℤ) :
  ‖F.amp φ₁ φ₂ m n‖ ≤ (if n = m then F.w₁ else 0) + if n = m + 1 then F.w₂ else 0
```

### `PhyslibColdAtoms.Scattering.LightFields.sum_two_steps`

**Two steps over the excited state** from the rung `b` to the rung `n`: one step on the ladder with the laser phase `φ₁ - φ₂`, or no step, which gives the light shift.

```lean
theorem PhyslibColdAtoms.Scattering.LightFields.sum_two_steps.{u_1}
  (F : PhyslibColdAtoms.Scattering.LightFields) {ε : Type u_1} [Fintype ε] {m : ε → ℤ}
  (inj : Function.Injective m) (φ₁ φ₂ : ℝ) (n : ℤ) {b : ℤ} {e₀ e₁ : ε} (h₀ : m e₀ = b - 1)
  (h₁ : m e₁ = b) :
  ∑ e, (starRingEnd ℂ) (F.amp φ₁ φ₂ (m e) n) * F.amp φ₁ φ₂ (m e) b =
    ↑F.w₁ * ↑F.w₂ * PhyslibColdAtoms.Scattering.hop (φ₁ - φ₂) n b +
      if n = b then ↑F.w₁ ^ 2 + ↑F.w₂ ^ 2 else 0
```

Hypotheses:

- `inj : Function.Injective m`
- `h₀ : m e₀ = b - 1`
- `h₁ : m e₁ = b`

## B. The lasers of the whole atom

### `PhyslibColdAtoms.Scattering.nearRung`

The rung of a state of the atom in its ground state: the two of an ideal pulse, and others. The excited states have none.

```lean
def PhyslibColdAtoms.Scattering.nearRung.{u_1, u_2} {ρ : Type u_1} {ε : Type u_2} (r : ρ → ℤ) :
  Fin 2 ⊕ ρ ⊕ ε → Option ℤ
```

Definition:

```lean
def nearRung (r : ρ → ℤ) : Fin 2 ⊕ (ρ ⊕ ε) → Option ℤ := Sum.elim (fun a => some (![0, 1] a)) (Sum.elim (fun q => some (r q)) fun _ => none)
```

### `PhyslibColdAtoms.Scattering.farRung`

The rung of an excited state.

```lean
def PhyslibColdAtoms.Scattering.farRung.{u_1, u_2} {ρ : Type u_1} {ε : Type u_2} (m : ε → ℤ) :
  Fin 2 ⊕ ρ ⊕ ε → Option ℤ
```

Definition:

```lean
def farRung (m : ε → ℤ) : Fin 2 ⊕ (ρ ⊕ ε) → Option ℤ := Sum.elim (fun _ => none) (Sum.elim (fun _ => none) fun e => some (m e))
```

### `PhyslibColdAtoms.Scattering.Rungs`

**The rungs of an atom and of its excited state.** Each is there once. The excited state has the rungs that the two states of an ideal pulse are coupled to.

```lean
structure PhyslibColdAtoms.Scattering.Rungs.{u_1, u_2} {ρ : Type u_1} {ε : Type u_2} (r : ρ → ℤ) (m : ε → ℤ) :
  Prop
```

Definition:

```lean
structure Rungs (r : ρ → ℤ) (m : ε → ℤ) : Prop where
  near : Function.Injective r
  other : ∀ q, r q ≠ 0 ∧ r q ≠ 1
  far : Function.Injective m
  below : ∃ e, m e = -1
  zero : ∃ e, m e = 0
  one : ∃ e, m e = 1
```

### `PhyslibColdAtoms.Scattering.Rungs.near_unique`

```lean
theorem PhyslibColdAtoms.Scattering.Rungs.near_unique.{u_1, u_2} {ρ : Type u_1} {ε : Type u_2} {r : ρ → ℤ}
  {m : ε → ℤ} (h : PhyslibColdAtoms.Scattering.Rungs r m) {i j : Fin 2 ⊕ ρ ⊕ ε} {n : ℤ}
  (hi : PhyslibColdAtoms.Scattering.nearRung r i = some n)
  (hj : PhyslibColdAtoms.Scattering.nearRung r j = some n) : i = j
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Rungs r m`
- `hi : PhyslibColdAtoms.Scattering.nearRung r i = some n`
- `hj : PhyslibColdAtoms.Scattering.nearRung r j = some n`

### `PhyslibColdAtoms.Scattering.Rungs.far_unique`

```lean
theorem PhyslibColdAtoms.Scattering.Rungs.far_unique.{u_1, u_2} {ρ : Type u_1} {ε : Type u_2} {r : ρ → ℤ}
  {m : ε → ℤ} (h : PhyslibColdAtoms.Scattering.Rungs r m) {i j : Fin 2 ⊕ ρ ⊕ ε} {n : ℤ}
  (hi : PhyslibColdAtoms.Scattering.farRung m i = some n)
  (hj : PhyslibColdAtoms.Scattering.farRung m j = some n) : i = j
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Rungs r m`
- `hi : PhyslibColdAtoms.Scattering.farRung m i = some n`
- `hj : PhyslibColdAtoms.Scattering.farRung m j = some n`

### `PhyslibColdAtoms.Scattering.LightFields.couple`

The coupling of a state `i` to an excited state `k`.

```lean
def PhyslibColdAtoms.Scattering.LightFields.couple.{u_1, u_2} {ρ : Type u_1} {ε : Type u_2}
  (F : PhyslibColdAtoms.Scattering.LightFields) (φ₁ φ₂ : ℝ) (r : ρ → ℤ) (m : ε → ℤ)
  (k i : Fin 2 ⊕ ρ ⊕ ε) : ℂ
```

Definition:

```lean
noncomputable def LightFields.couple (F : LightFields) (φ₁ φ₂ : ℝ) (r : ρ → ℤ) (m : ε → ℤ) (k i : Fin 2 ⊕ (ρ ⊕ ε)) : ℂ :=
  match farRung m k, nearRung r i with
  | some a, some b => F.amp φ₁ φ₂ a b
  | _, _ => 0
```

### `PhyslibColdAtoms.Scattering.couple_ne_zero`

```lean
theorem PhyslibColdAtoms.Scattering.couple_ne_zero.{u_1, u_2} {ρ : Type u_1} {ε : Type u_2} {r : ρ → ℤ}
  {m : ε → ℤ} (F : PhyslibColdAtoms.Scattering.LightFields) (φ₁ φ₂ : ℝ) {k i : Fin 2 ⊕ ρ ⊕ ε}
  (h : F.couple φ₁ φ₂ r m k i ≠ 0) :
  (∃ a, PhyslibColdAtoms.Scattering.farRung m k = some a) ∧
    PhyslibColdAtoms.Scattering.nearRung r k = none ∧
      ∃ b, PhyslibColdAtoms.Scattering.nearRung r i = some b
```

Hypotheses:

- `h : F.couple φ₁ φ₂ r m k i ≠ 0`

### `PhyslibColdAtoms.Scattering.norm_couple_le`

```lean
theorem PhyslibColdAtoms.Scattering.norm_couple_le.{u_1, u_2} {ρ : Type u_1} {ε : Type u_2} {r : ρ → ℤ}
  {m : ε → ℤ} (F : PhyslibColdAtoms.Scattering.LightFields) (φ₁ φ₂ : ℝ) (k i : Fin 2 ⊕ ρ ⊕ ε) :
  ‖F.couple φ₁ φ₂ r m k i‖ ≤
    (if
          ∃ a,
            PhyslibColdAtoms.Scattering.farRung m k = some a ∧
              PhyslibColdAtoms.Scattering.nearRung r i = some a then
        F.w₁
      else 0) +
      if
          ∃ a,
            PhyslibColdAtoms.Scattering.farRung m k = some a ∧
              PhyslibColdAtoms.Scattering.nearRung r i = some (a + 1) then
        F.w₂
      else 0
```

### `PhyslibColdAtoms.Scattering.sum_ite_le_of_unique`

```lean
theorem PhyslibColdAtoms.Scattering.sum_ite_le_of_unique.{u_3} {ι : Type u_3} [Fintype ι] {p : ι → Prop}
  [DecidablePred p] (h : ∀ (i j : ι), p i → p j → i = j) {w : ℝ} (hw : 0 ≤ w) :
  (∑ i, if p i then w else 0) ≤ w
```

Hypotheses:

- `h : ∀ (i j : ι), p i → p j → i = j`
- `hw : 0 ≤ w`

### `PhyslibColdAtoms.Scattering.sum_couple_le`

Each state is coupled to at most one state by each beam.

```lean
theorem PhyslibColdAtoms.Scattering.sum_couple_le.{u_1, u_2} {ρ : Type u_1} {ε : Type u_2} {r : ρ → ℤ}
  {m : ε → ℤ} (F : PhyslibColdAtoms.Scattering.LightFields) (φ₁ φ₂ : ℝ) [Fintype ρ] [Fintype ε]
  (h : PhyslibColdAtoms.Scattering.Rungs r m) :
  (∀ (k : Fin 2 ⊕ ρ ⊕ ε), ∑ i, ‖F.couple φ₁ φ₂ r m k i‖ ≤ F.w₁ + F.w₂) ∧
    ∀ (i : Fin 2 ⊕ ρ ⊕ ε), ∑ k, ‖F.couple φ₁ φ₂ r m k i‖ ≤ F.w₁ + F.w₂
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Rungs r m`

### `PhyslibColdAtoms.Scattering.sum_couple_two`

Two steps over the excited state, for an atom in one of the two states.

```lean
theorem PhyslibColdAtoms.Scattering.sum_couple_two.{u_1, u_2} {ρ : Type u_1} {ε : Type u_2} {r : ρ → ℤ}
  {m : ε → ℤ} (F : PhyslibColdAtoms.Scattering.LightFields) (φ₁ φ₂ : ℝ) [Fintype ρ] [Fintype ε]
  (h : PhyslibColdAtoms.Scattering.Rungs r m) {i : Fin 2 ⊕ ρ ⊕ ε} {n : ℤ}
  (hi : PhyslibColdAtoms.Scattering.nearRung r i = some n) (b : Fin 2) :
  ∑ k, (starRingEnd ℂ) (F.couple φ₁ φ₂ r m k i) * F.couple φ₁ φ₂ r m k (Sum.inl b) =
    ↑F.w₁ * ↑F.w₂ * PhyslibColdAtoms.Scattering.hop (φ₁ - φ₂) n (![0, 1] b) +
      if n = ![0, 1] b then ↑F.w₁ ^ 2 + ↑F.w₂ ^ 2 else 0
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Rungs r m`
- `hi : PhyslibColdAtoms.Scattering.nearRung r i = some n`

## C. Their equation of motion

### `PhyslibColdAtoms.Scattering.allEnergies`

The energies over `ħ` of all states: `E` for the atom in its ground state and `E'` for the excited one, in the frame that turns with the light.

```lean
def PhyslibColdAtoms.Scattering.allEnergies.{u_1, u_2, u_3} {ρ : Type u_1} {ε : Type u_2} {S : Type u_3}
  (E : Fin 2 ⊕ ρ → S → ℝ) (E' : ε → S → ℝ) (i : Fin 2 ⊕ ρ ⊕ ε) : S → ℝ
```

Definition:

```lean
def allEnergies (i : Fin 2 ⊕ (ρ ⊕ ε)) : S → ℝ := i.elim (fun a => E (.inl a)) (Sum.elim (fun q => E (.inr q)) E')
```

### `PhyslibColdAtoms.Scattering.lightLasers`

**The lasers of the whole atom**: the pulse of the two beams `F` from the time `s₀` on, for the time `T`, with the profile `h` and the phases `φ₁` and `φ₂`.

```lean
def PhyslibColdAtoms.Scattering.lightLasers.{u_1, u_2, u_3} {ρ : Type u_1} {ε : Type u_2}
  (F : PhyslibColdAtoms.Scattering.LightFields) (φ₁ φ₂ : ℝ) {S : Type u_3} (E : Fin 2 ⊕ ρ → S → ℝ)
  (E' : ε → S → ℝ) (r : ρ → ℤ) (m : ε → ℤ) (T s₀ : ℝ) (h : S → ℝ) :
  PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ ⊕ ε) S
```

Definition:

```lean
noncomputable def lightLasers (r : ρ → ℤ) (m : ε → ℤ) (T s₀ : ℝ) (h : S → ℝ) : Lasers (Fin 2 ⊕ (ρ ⊕ ε)) S where
  energy := allEnergies E E'
  strength i j s := (F.couple φ₁ φ₂ r m i j + conj (F.couple φ₁ φ₂ r m j i)) * ((if s ∈ Ico s₀ (s₀ + T) then F.shape (s - s₀) / 2 else 0 : ℝ) : ℂ)
  profile _ _ v := h v
```

### `PhyslibColdAtoms.Scattering.lightLasers_diagonal`

```lean
theorem PhyslibColdAtoms.Scattering.lightLasers_diagonal.{u_1, u_2, u_3} {ρ : Type u_1} {ε : Type u_2}
  {r : ρ → ℤ} {m : ε → ℤ} (F : PhyslibColdAtoms.Scattering.LightFields) (φ₁ φ₂ : ℝ) {S : Type u_3}
  {E : Fin 2 ⊕ ρ → S → ℝ} {E' : ε → S → ℝ} {T s₀ : ℝ} {h : S → ℝ} (i : Fin 2 ⊕ ρ ⊕ ε) (s : ℝ) :
  (PhyslibColdAtoms.Scattering.lightLasers F φ₁ φ₂ E E' r m T s₀ h).strength i i s = 0
```

### `PhyslibColdAtoms.Scattering.lightLasers_hermitian`

```lean
theorem PhyslibColdAtoms.Scattering.lightLasers_hermitian.{u_1, u_2, u_3} {ρ : Type u_1} {ε : Type u_2}
  {r : ρ → ℤ} {m : ε → ℤ} (F : PhyslibColdAtoms.Scattering.LightFields) (φ₁ φ₂ : ℝ) {S : Type u_3}
  {E : Fin 2 ⊕ ρ → S → ℝ} {E' : ε → S → ℝ} {T s₀ : ℝ} {h : S → ℝ} [NormedAddCommGroup S]
  [MeasurableSpace S] : (PhyslibColdAtoms.Scattering.lightLasers F φ₁ φ₂ E E' r m T s₀ h).Hermitian
```

### `PhyslibColdAtoms.Scattering.switched_light`

```lean
theorem PhyslibColdAtoms.Scattering.switched_light.{u_1, u_2, u_3} {ρ : Type u_1} {ε : Type u_2} {r : ρ → ℤ}
  {m : ε → ℤ} (F : PhyslibColdAtoms.Scattering.LightFields) (φ₁ φ₂ : ℝ) {S : Type u_3}
  {E : Fin 2 ⊕ ρ → S → ℝ} {E' : ε → S → ℝ} {T s₀ : ℝ} {h : S → ℝ} :
  PhyslibColdAtoms.Scattering.Lasers.Switched fun s i j =>
    (PhyslibColdAtoms.Scattering.lightLasers F φ₁ φ₂ E E' r m T s₀ h).strength i j s
```

### `PhyslibColdAtoms.Scattering.measurable_light`

```lean
theorem PhyslibColdAtoms.Scattering.measurable_light.{u_1, u_2, u_3} {ρ : Type u_1} {ε : Type u_2}
  {r : ρ → ℤ} {m : ε → ℤ} (F : PhyslibColdAtoms.Scattering.LightFields) (φ₁ φ₂ : ℝ) {S : Type u_3}
  {E : Fin 2 ⊕ ρ → S → ℝ} {E' : ε → S → ℝ} {T s₀ : ℝ} {h : S → ℝ} (i j : Fin 2 ⊕ ρ ⊕ ε) :
  Measurable ((PhyslibColdAtoms.Scattering.lightLasers F φ₁ φ₂ E E' r m T s₀ h).strength i j)
```

### `PhyslibColdAtoms.Scattering.lightLasers_regular`

```lean
theorem PhyslibColdAtoms.Scattering.lightLasers_regular.{u_1, u_2, u_3} {ρ : Type u_1} {ε : Type u_2}
  {r : ρ → ℤ} {m : ε → ℤ} (F : PhyslibColdAtoms.Scattering.LightFields) (φ₁ φ₂ : ℝ) [Fintype ρ]
  [Fintype ε] {S : Type u_3} {E : Fin 2 ⊕ ρ → S → ℝ} {E' : ε → S → ℝ} {T s₀ : ℝ} {h : S → ℝ}
  [NormedAddCommGroup S] [MeasurableSpace S] (R : PhyslibColdAtoms.Scattering.Rungs r m)
  (cE : ∀ (i : Fin 2 ⊕ ρ), Continuous (E i)) (cE' : ∀ (e : ε), Continuous (E' e))
  (ch : Continuous h) {H : ℝ} (hH : ∀ (v : S), |h v| ≤ H) :
  ∃ A, 0 ≤ A ∧ (PhyslibColdAtoms.Scattering.lightLasers F φ₁ φ₂ E E' r m T s₀ h).Regular A H
```

Hypotheses:

- `R : PhyslibColdAtoms.Scattering.Rungs r m`
- `cE : ∀ (i : Fin 2 ⊕ ρ), Continuous (E i)`
- `cE' : ∀ (e : ε), Continuous (E' e)`
- `ch : Continuous h`
- `hH : ∀ (v : S), |h v| ≤ H`
