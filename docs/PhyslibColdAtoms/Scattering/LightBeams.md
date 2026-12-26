# Two light beams and an excited state

Module `PhyslibColdAtoms.Scattering.LightBeams`, source [`PhyslibColdAtoms/Scattering/LightBeams.lean`](../../../PhyslibColdAtoms/Scattering/LightBeams.lean).

## Overview

A laser pulse that gives an atom a momentum is made of two light beams. One takes the atom to its excited state, and the other brings it back, one step up the ladder. This file writes down the equation of motion of an atom
with its excited state in each momentum state, in beams of any profile and pulses of any shape.

## Key results

* `LightFields` : the two beams of a pulse. They make a pulse with the Rabi frequency `Ω₁Ω₂/2|D|`.
* `lightLasers` : the lasers of the whole atom.
* `sum_two_steps` : **two steps over the excited state are one step on the ladder**, or no step with a light shift.

## Hypotheses

The light turns with one frequency (rotating wave), above or below the resonance. What the excited states do apart from it is any motion `Q` among them and further states, such as the emission of a photon into a quantum field.

## A. The beams

### `PhyslibColdAtoms.Scattering.LightFields`

**The two light beams of a pulse**, with the Rabi frequencies `w₁ f(s)` and `w₂ f(s)`, both `D` above the resonance, or below it for `D < 0`. The light shifts have the sign of `D`.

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
  D_ne : D ≠ 0
```

### `PhyslibColdAtoms.Scattering.LightFields.continuous_shape`

```lean
theorem PhyslibColdAtoms.Scattering.LightFields.continuous_shape
  (F : PhyslibColdAtoms.Scattering.LightFields) : Continuous F.shape
```

### `PhyslibColdAtoms.Scattering.LightFields.sgn`

The sign of the detuning.

```lean
def PhyslibColdAtoms.Scattering.LightFields.sgn (F : PhyslibColdAtoms.Scattering.LightFields) : ℝ
```

Definition:

```lean
noncomputable def sgn : ℝ := F.D / |F.D|
```

### `PhyslibColdAtoms.Scattering.LightFields.abs_sgn`

```lean
theorem PhyslibColdAtoms.Scattering.LightFields.abs_sgn (F : PhyslibColdAtoms.Scattering.LightFields) :
  |F.sgn| = 1
```

### `PhyslibColdAtoms.Scattering.LightFields.sgn_sq`

```lean
theorem PhyslibColdAtoms.Scattering.LightFields.sgn_sq (F : PhyslibColdAtoms.Scattering.LightFields) :
  F.sgn * F.sgn = 1
```

### `PhyslibColdAtoms.Scattering.LightFields.sgn_div`

```lean
theorem PhyslibColdAtoms.Scattering.LightFields.sgn_div (F : PhyslibColdAtoms.Scattering.LightFields) :
  F.sgn * F.D⁻¹ = |F.D|⁻¹
```

### `PhyslibColdAtoms.Scattering.LightFields.amp`

The coupling of the atom on the rung `n` to the excited state on the rung `m`: the first beam couples equal rungs, and the second one the rung above. **Light below the resonance gives a pulse the opposite sign.** So there the phase of the first beam is counted from `π` on, and `φ₁ - φ₂` is the phase of
the pulse in both cases.

```lean
def PhyslibColdAtoms.Scattering.LightFields.amp (F : PhyslibColdAtoms.Scattering.LightFields)
  (φ₁ φ₂ : ℝ) (m n : ℤ) : ℂ
```

Definition:

```lean
noncomputable def amp (φ₁ φ₂ : ℝ) (m n : ℤ) : ℂ := if n = m then F.w₁ * (F.sgn * ph φ₁) else if n = m + 1 then F.w₂ * ph φ₂ else 0
```

### `PhyslibColdAtoms.Scattering.LightFields.amp_self`

```lean
theorem PhyslibColdAtoms.Scattering.LightFields.amp_self (F : PhyslibColdAtoms.Scattering.LightFields)
  (φ₁ φ₂ : ℝ) (m : ℤ) : F.amp φ₁ φ₂ m m = ↑F.w₁ * (↑F.sgn * PhyslibQuantumMechanics.Bragg.ph φ₁)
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

### `PhyslibColdAtoms.Scattering.LightFields.ampAt`

The same for states that may have no rung. The beams don't reach those.

```lean
def PhyslibColdAtoms.Scattering.LightFields.ampAt (F : PhyslibColdAtoms.Scattering.LightFields)
  (φ₁ φ₂ : ℝ) (m : Option ℤ) (n : ℤ) : ℂ
```

Definition:

```lean
noncomputable def ampAt (φ₁ φ₂ : ℝ) (m : Option ℤ) (n : ℤ) : ℂ :=
  match m with
  | some m => F.amp φ₁ φ₂ m n
  | none => 0
```

### `PhyslibColdAtoms.Scattering.LightFields.two_steps`

The two paths over the excited rungs `b - 1` and `b`.

```lean
theorem PhyslibColdAtoms.Scattering.LightFields.two_steps (F : PhyslibColdAtoms.Scattering.LightFields)
  (φ₁ φ₂ : ℝ) (n b : ℤ) :
  (starRingEnd ℂ) (F.amp φ₁ φ₂ (b - 1) n) * F.amp φ₁ φ₂ (b - 1) b +
      (starRingEnd ℂ) (F.amp φ₁ φ₂ b n) * F.amp φ₁ φ₂ b b =
    ↑F.w₁ * ↑F.w₂ * ↑F.sgn * PhyslibColdAtoms.Scattering.hop (φ₁ - φ₂) n b +
      if n = b then ↑F.w₁ ^ 2 + ↑F.w₂ ^ 2 else 0
```

### `PhyslibColdAtoms.Scattering.LightFields.sum_two_steps`

**Two steps over the excited state** from the rung `b` to the rung `n`: one step on the ladder with the laser phase `φ₁ - φ₂`, or no step, which gives the light shift.

```lean
theorem PhyslibColdAtoms.Scattering.LightFields.sum_two_steps.{u_1}
  (F : PhyslibColdAtoms.Scattering.LightFields) {ε : Type u_1} [Fintype ε] {m : ε → Option ℤ}
  (inj : ∀ (e e' : ε) (n : ℤ), m e = some n → m e' = some n → e = e') (φ₁ φ₂ : ℝ) (n : ℤ) {b : ℤ}
  {e₀ e₁ : ε} (h₀ : m e₀ = some (b - 1)) (h₁ : m e₁ = some b) :
  ∑ e, (starRingEnd ℂ) (F.ampAt φ₁ φ₂ (m e) n) * F.ampAt φ₁ φ₂ (m e) b =
    ↑F.w₁ * ↑F.w₂ * ↑F.sgn * PhyslibColdAtoms.Scattering.hop (φ₁ - φ₂) n b +
      if n = b then ↑F.w₁ ^ 2 + ↑F.w₂ ^ 2 else 0
```

Hypotheses:

- `inj : ∀ (e e' : ε) (n : ℤ), m e = some n → m e' = some n → e = e'`
- `h₀ : m e₀ = some (b - 1)`
- `h₁ : m e₁ = some b`

## B. The lasers of the whole atom

### `PhyslibColdAtoms.Scattering.nearRung`

The rung of a state of the atom in its ground state: the two of an ideal pulse, and others. The states in `ε` have none.

```lean
def PhyslibColdAtoms.Scattering.nearRung.{u_1, u_2} {ρ : Type u_1} {ε : Type u_2} (r : ρ → ℤ) :
  Fin 2 ⊕ ρ ⊕ ε → Option ℤ
```

Definition:

```lean
def nearRung (r : ρ → ℤ) : Fin 2 ⊕ (ρ ⊕ ε) → Option ℤ := Sum.elim (fun a => some (![0, 1] a)) (Sum.elim (fun q => some (r q)) fun _ => none)
```

### `PhyslibColdAtoms.Scattering.farRung`

The rung of an excited state. Other states in `ε`, such as those with a photon that the atom has emitted, have none.

```lean
def PhyslibColdAtoms.Scattering.farRung.{u_1, u_2} {ρ : Type u_1} {ε : Type u_2} (m : ε → Option ℤ) :
  Fin 2 ⊕ ρ ⊕ ε → Option ℤ
```

Definition:

```lean
def farRung (m : ε → Option ℤ) : Fin 2 ⊕ (ρ ⊕ ε) → Option ℤ := Sum.elim (fun _ => none) (Sum.elim (fun _ => none) m)
```

### `PhyslibColdAtoms.Scattering.Rungs`

**The rungs of an atom and of its excited state.** Each is there once. The excited state has the rungs that the two states of an ideal pulse are coupled to.

```lean
structure PhyslibColdAtoms.Scattering.Rungs.{u_1, u_2} {ρ : Type u_1} {ε : Type u_2} (r : ρ → ℤ)
  (m : ε → Option ℤ) : Prop
```

Definition:

```lean
structure Rungs (r : ρ → ℤ) (m : ε → Option ℤ) : Prop where
  near : Function.Injective r
  other : ∀ q, r q ≠ 0 ∧ r q ≠ 1
  far : ∀ e e' n, m e = some n → m e' = some n → e = e'
  below : ∃ e, m e = some (-1)
  zero : ∃ e, m e = some 0
  one : ∃ e, m e = some 1
```

### `PhyslibColdAtoms.Scattering.Rungs.near_unique`

```lean
theorem PhyslibColdAtoms.Scattering.Rungs.near_unique.{u_1, u_2} {ρ : Type u_1} {ε : Type u_2} {r : ρ → ℤ}
  {m : ε → Option ℤ} (h : PhyslibColdAtoms.Scattering.Rungs r m) {i j : Fin 2 ⊕ ρ ⊕ ε} {n : ℤ}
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
  {m : ε → Option ℤ} (h : PhyslibColdAtoms.Scattering.Rungs r m) {i j : Fin 2 ⊕ ρ ⊕ ε} {n : ℤ}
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
  (F : PhyslibColdAtoms.Scattering.LightFields) (φ₁ φ₂ : ℝ) (r : ρ → ℤ) (m : ε → Option ℤ)
  (k i : Fin 2 ⊕ ρ ⊕ ε) : ℂ
```

Definition:

```lean
noncomputable def LightFields.couple (F : LightFields) (φ₁ φ₂ : ℝ) (r : ρ → ℤ) (m : ε → Option ℤ) (k i : Fin 2 ⊕ (ρ ⊕ ε)) : ℂ :=
  match farRung m k, nearRung r i with
  | some a, some b => F.amp φ₁ φ₂ a b
  | _, _ => 0
```

### `PhyslibColdAtoms.Scattering.couple_ne_zero`

```lean
theorem PhyslibColdAtoms.Scattering.couple_ne_zero.{u_1, u_2} {ρ : Type u_1} {ε : Type u_2} {r : ρ → ℤ}
  {m : ε → Option ℤ} (F : PhyslibColdAtoms.Scattering.LightFields) (φ₁ φ₂ : ℝ) {k i : Fin 2 ⊕ ρ ⊕ ε}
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
  {m : ε → Option ℤ} (F : PhyslibColdAtoms.Scattering.LightFields) (φ₁ φ₂ : ℝ)
  (k i : Fin 2 ⊕ ρ ⊕ ε) :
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
  {m : ε → Option ℤ} (F : PhyslibColdAtoms.Scattering.LightFields) (φ₁ φ₂ : ℝ) [Fintype ρ]
  [Fintype ε] (h : PhyslibColdAtoms.Scattering.Rungs r m) :
  (∀ (k : Fin 2 ⊕ ρ ⊕ ε), ∑ i, ‖F.couple φ₁ φ₂ r m k i‖ ≤ F.w₁ + F.w₂) ∧
    ∀ (i : Fin 2 ⊕ ρ ⊕ ε), ∑ k, ‖F.couple φ₁ φ₂ r m k i‖ ≤ F.w₁ + F.w₂
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Rungs r m`

### `PhyslibColdAtoms.Scattering.sum_couple_two`

Two steps over the excited state, for an atom in one of the two states.

```lean
theorem PhyslibColdAtoms.Scattering.sum_couple_two.{u_1, u_2} {ρ : Type u_1} {ε : Type u_2} {r : ρ → ℤ}
  {m : ε → Option ℤ} (F : PhyslibColdAtoms.Scattering.LightFields) (φ₁ φ₂ : ℝ) [Fintype ρ]
  [Fintype ε] (h : PhyslibColdAtoms.Scattering.Rungs r m) {i : Fin 2 ⊕ ρ ⊕ ε} {n : ℤ}
  (hi : PhyslibColdAtoms.Scattering.nearRung r i = some n) (b : Fin 2) :
  ∑ k, (starRingEnd ℂ) (F.couple φ₁ φ₂ r m k i) * F.couple φ₁ φ₂ r m k (Sum.inl b) =
    ↑F.w₁ * ↑F.w₂ * ↑F.sgn * PhyslibColdAtoms.Scattering.hop (φ₁ - φ₂) n (![0, 1] b) +
      if n = ![0, 1] b then ↑F.w₁ ^ 2 + ↑F.w₂ ^ 2 else 0
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Rungs r m`
- `hi : PhyslibColdAtoms.Scattering.nearRung r i = some n`

## C. Their equation of motion

### `PhyslibColdAtoms.Scattering.allEnergies`

The energies over `ħ` of all states: `E` for the atom in its ground state and `E'` for the others, in the frame that turns with the light.

```lean
def PhyslibColdAtoms.Scattering.allEnergies.{u_1, u_2, u_3} {ρ : Type u_1} {ε : Type u_2} {S : Type u_3}
  (E : Fin 2 ⊕ ρ → S → ℝ) (E' : ε → S → ℝ) (i : Fin 2 ⊕ ρ ⊕ ε) : S → ℝ
```

Definition:

```lean
def allEnergies (E' : ε → S → ℝ) (i : Fin 2 ⊕ (ρ ⊕ ε)) : S → ℝ := i.elim (fun a => E (.inl a)) (Sum.elim (fun q => E (.inr q)) E')
```

### `PhyslibColdAtoms.Scattering.onFar`

Couplings between the states in `ε` only.

```lean
def PhyslibColdAtoms.Scattering.onFar.{u_1, u_2} {ρ : Type u_1} {ε : Type u_2} (K : ε → ε → ℂ)
  (i j : Fin 2 ⊕ ρ ⊕ ε) : ℂ
```

Definition:

```lean
def onFar (K : ε → ε → ℂ) (i j : Fin 2 ⊕ (ρ ⊕ ε)) : ℂ :=
  match i, j with
  | .inr (.inr e), .inr (.inr e') => K e e'
  | _, _ => 0
```

### `PhyslibColdAtoms.Scattering.lightLasers`

**The lasers of the whole atom**: the pulse of the two beams `F` from the time `s₀` on, for the time `T`, with the profile `h` and the phases `φ₁` and `φ₂`. `Q` holds the energies of the states in `ε`, and everything that couples these states to
each other.

```lean
def PhyslibColdAtoms.Scattering.lightLasers.{u_1, u_2, u_3} {ρ : Type u_1} {ε : Type u_2}
  (F : PhyslibColdAtoms.Scattering.LightFields) (φ₁ φ₂ : ℝ) {S : Type u_3} (E : Fin 2 ⊕ ρ → S → ℝ)
  (Q : PhyslibColdAtoms.Scattering.Lasers ε S) (r : ρ → ℤ) (m : ε → Option ℤ) (T s₀ : ℝ)
  (h : S → ℝ) : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ ⊕ ε) S
```

Definition:

```lean
noncomputable def lightLasers (Q : Lasers ε S) (r : ρ → ℤ) (m : ε → Option ℤ) (T s₀ : ℝ) (h : S → ℝ) : Lasers (Fin 2 ⊕ (ρ ⊕ ε)) S where
  energy := allEnergies E Q.energy
  strength i j s := (F.couple φ₁ φ₂ r m i j + conj (F.couple φ₁ φ₂ r m j i)) * ((if s ∈ Ico s₀ (s₀ + T) then F.shape (s - s₀) / 2 else 0 : ℝ) : ℂ) + onFar (fun e e' => Q.strength e e' s) i j
  profile i j v :=
    match i, j with
    | .inr (.inr e), .inr (.inr e') => Q.profile e e' v
    | _, _ => h v
```

### `PhyslibColdAtoms.Scattering.couple_far`

```lean
theorem PhyslibColdAtoms.Scattering.couple_far.{u_1, u_2} {ρ : Type u_1} {ε : Type u_2} {r : ρ → ℤ}
  {m : ε → Option ℤ} (F : PhyslibColdAtoms.Scattering.LightFields) (φ₁ φ₂ : ℝ) (e e' : ε) :
  F.couple φ₁ φ₂ r m (Sum.inr (Sum.inr e)) (Sum.inr (Sum.inr e')) = 0
```

### `PhyslibColdAtoms.Scattering.light_apply`

The light and the rest act on different pairs of states.

```lean
theorem PhyslibColdAtoms.Scattering.light_apply.{u_1, u_2, u_3} {ρ : Type u_1} {ε : Type u_2} {r : ρ → ℤ}
  {m : ε → Option ℤ} (F : PhyslibColdAtoms.Scattering.LightFields) (φ₁ φ₂ : ℝ) {S : Type u_3}
  {E : Fin 2 ⊕ ρ → S → ℝ} {Q : PhyslibColdAtoms.Scattering.Lasers ε S} {T s₀ : ℝ} {h : S → ℝ}
  (i j : Fin 2 ⊕ ρ ⊕ ε) (s : ℝ) (v : S) :
  (PhyslibColdAtoms.Scattering.lightLasers F φ₁ φ₂ E Q r m T s₀ h).strength i j s *
      (PhyslibColdAtoms.Scattering.lightLasers F φ₁ φ₂ E Q r m T s₀ h).profile i j v =
    (F.couple φ₁ φ₂ r m i j + (starRingEnd ℂ) (F.couple φ₁ φ₂ r m j i)) *
          ↑(if s ∈ Set.Ico s₀ (s₀ + T) then F.shape (s - s₀) / 2 else 0) *
        ↑(h v) +
      PhyslibColdAtoms.Scattering.onFar (fun e e' => Q.strength e e' s * Q.profile e e' v) i j
```

### `PhyslibColdAtoms.Scattering.lightLasers_diagonal`

```lean
theorem PhyslibColdAtoms.Scattering.lightLasers_diagonal.{u_1, u_2, u_3} {ρ : Type u_1} {ε : Type u_2}
  {r : ρ → ℤ} {m : ε → Option ℤ} (F : PhyslibColdAtoms.Scattering.LightFields) (φ₁ φ₂ : ℝ)
  {S : Type u_3} {E : Fin 2 ⊕ ρ → S → ℝ} {Q : PhyslibColdAtoms.Scattering.Lasers ε S} {T s₀ : ℝ}
  {h : S → ℝ} (hQ : ∀ (e : ε) (s : ℝ), Q.strength e e s = 0) (i : Fin 2 ⊕ ρ ⊕ ε) (s : ℝ) :
  (PhyslibColdAtoms.Scattering.lightLasers F φ₁ φ₂ E Q r m T s₀ h).strength i i s = 0
```

Hypotheses:

- `hQ : ∀ (e : ε) (s : ℝ), Q.strength e e s = 0`

### `PhyslibColdAtoms.Scattering.lightLasers_hermitian`

```lean
theorem PhyslibColdAtoms.Scattering.lightLasers_hermitian.{u_1, u_2, u_3} {ρ : Type u_1} {ε : Type u_2}
  {r : ρ → ℤ} {m : ε → Option ℤ} (F : PhyslibColdAtoms.Scattering.LightFields) (φ₁ φ₂ : ℝ)
  {S : Type u_3} {E : Fin 2 ⊕ ρ → S → ℝ} {Q : PhyslibColdAtoms.Scattering.Lasers ε S} {T s₀ : ℝ}
  {h : S → ℝ} [NormedAddCommGroup S] [MeasurableSpace S] (hQ : Q.Hermitian) :
  (PhyslibColdAtoms.Scattering.lightLasers F φ₁ φ₂ E Q r m T s₀ h).Hermitian
```

Hypotheses:

- `hQ : Q.Hermitian`

### `PhyslibColdAtoms.Scattering.switched_light`

```lean
theorem PhyslibColdAtoms.Scattering.switched_light.{u_1, u_2, u_3} {ρ : Type u_1} {ε : Type u_2} {r : ρ → ℤ}
  {m : ε → Option ℤ} (F : PhyslibColdAtoms.Scattering.LightFields) (φ₁ φ₂ : ℝ) {S : Type u_3}
  {E : Fin 2 ⊕ ρ → S → ℝ} {Q : PhyslibColdAtoms.Scattering.Lasers ε S} {T s₀ : ℝ} {h : S → ℝ}
  (hQ : PhyslibColdAtoms.Scattering.Lasers.Switched fun s i j => Q.strength i j s) :
  PhyslibColdAtoms.Scattering.Lasers.Switched fun s i j =>
    (PhyslibColdAtoms.Scattering.lightLasers F φ₁ φ₂ E Q r m T s₀ h).strength i j s
```

Hypotheses:

- `hQ : PhyslibColdAtoms.Scattering.Lasers.Switched fun s i j => Q.strength i j s`

### `PhyslibColdAtoms.Scattering.lightLasers_regular`

```lean
theorem PhyslibColdAtoms.Scattering.lightLasers_regular.{u_1, u_2, u_3} {ρ : Type u_1} {ε : Type u_2}
  {r : ρ → ℤ} {m : ε → Option ℤ} (F : PhyslibColdAtoms.Scattering.LightFields) (φ₁ φ₂ : ℝ)
  [Fintype ρ] [Fintype ε] {S : Type u_3} {E : Fin 2 ⊕ ρ → S → ℝ}
  {Q : PhyslibColdAtoms.Scattering.Lasers ε S} {T s₀ : ℝ} {h : S → ℝ} [NormedAddCommGroup S]
  [MeasurableSpace S] (R : PhyslibColdAtoms.Scattering.Rungs r m)
  (cE : ∀ (i : Fin 2 ⊕ ρ), Continuous (E i)) (ch : Continuous h) {A H : ℝ} (A0 : 0 ≤ A)
  (hQ : Q.Regular A H) (hH : ∀ (v : S), |h v| ≤ H) :
  ∃ A', 0 ≤ A' ∧ (PhyslibColdAtoms.Scattering.lightLasers F φ₁ φ₂ E Q r m T s₀ h).Regular A' H
```

Hypotheses:

- `R : PhyslibColdAtoms.Scattering.Rungs r m`
- `cE : ∀ (i : Fin 2 ⊕ ρ), Continuous (E i)`
- `ch : Continuous h`
- `A0 : 0 ≤ A`
- `hQ : Q.Regular A H`
- `hH : ∀ (v : S), |h v| ≤ H`
