# `S` of real pulses over many trials

Module `PhyslibColdAtoms.Scattering.SquareTrials`, source [`PhyslibColdAtoms/Scattering/SquareTrials.lean`](../../../PhyslibColdAtoms/Scattering/SquareTrials.lean).

## Overview

In each trial the four correlations are scalar products of vectors at the start of the flight, two for each atom (`PairPulses.exists_outcome₁`). They are close to those of ideal pulses (`SquareFlight`), and near the
maximum `S` loses only the square of what they are off by (`SquareLoss`). This file puts the parts together.

## Key results

* `AtomLasers.eventually_square` : **`S > 2√2 - δ` when the amplitudes are off by at most the part `z` with `z² ≤ δ/50`**, for `S` from the mean counts over all trials and any lasers.
* `eventually_square` : the same for the other rungs of the ladder and a wander of the laser phases.

## Hypotheses

Those of `SquareFlight`, and counts that have a mean.

### `PhyslibColdAtoms.Scattering.outcome`

The outcome of an atom on its ladder: `1` and `-1` for its two states, and `0` for the other rungs.

```lean
def PhyslibColdAtoms.Scattering.outcome {ρ : Type} : Fin 2 ⊕ ρ → ℂ
```

Definition:

```lean
def outcome {ρ : Type} : Fin 2 ⊕ ρ → ℂ := Sum.elim (fun i => (sign i : ℂ)) 0
```

### `PhyslibColdAtoms.Scattering.norm_outcome_le`

```lean
theorem PhyslibColdAtoms.Scattering.norm_outcome_le {ρ : Type} (j : Fin 2 ⊕ ρ) :
  ‖PhyslibColdAtoms.Scattering.outcome j‖ ≤ 1
```

### `PhyslibColdAtoms.Scattering.inner_outcomes`

The scalar product of the two outcomes is their correlation.

```lean
theorem PhyslibColdAtoms.Scattering.inner_outcomes {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  (b :
    (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))) :
  inner ℝ
      (PhyslibColdAtoms.Scattering.asVector fun j => PhyslibColdAtoms.Scattering.outcome j.1 • b j)
      (PhyslibColdAtoms.Scattering.asVector fun j =>
        PhyslibColdAtoms.Scattering.outcome j.2 • b j) =
    ∑ i,
      PhyslibColdAtoms.Scattering.sign i.1 * PhyslibColdAtoms.Scattering.sign i.2 *
        ‖b (PhyslibColdAtoms.Scattering.rung₂ i)‖ ^ 2
```

### `PhyslibColdAtoms.Scattering.sum_two_le_first`

```lean
theorem PhyslibColdAtoms.Scattering.sum_two_le_first {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  (b :
    (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))) :
  ∑ i, ‖b (PhyslibColdAtoms.Scattering.rung₂ i)‖ ^ 2 ≤
    (PhyslibColdAtoms.Scattering.sizeOf₂ fun j => PhyslibColdAtoms.Scattering.outcome j.1 • b j) ^ 2
```

### `PhyslibColdAtoms.Scattering.sum_two_le_second`

```lean
theorem PhyslibColdAtoms.Scattering.sum_two_le_second {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  (b :
    (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))) :
  ∑ i, ‖b (PhyslibColdAtoms.Scattering.rung₂ i)‖ ^ 2 ≤
    (PhyslibColdAtoms.Scattering.sizeOf₂ fun j => PhyslibColdAtoms.Scattering.outcome j.2 • b j) ^ 2
```

### `PhyslibColdAtoms.Scattering.countIn_compl`

```lean
theorem PhyslibColdAtoms.Scattering.countIn_compl
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (mD : MeasurableSet D)
  (g :
    ↥(PhyslibColdAtoms.Scattering.Packet
        (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3))) :
  PhyslibColdAtoms.Scattering.countIn D g + PhyslibColdAtoms.Scattering.countIn Dᶜ g = ‖g‖ ^ 2
```

Hypotheses:

- `mD : MeasurableSet D`

### `PhyslibColdAtoms.Scattering.abs_corr_sub_inner_le`

The correlation of the counts in `D` is almost the scalar product.

```lean
theorem PhyslibColdAtoms.Scattering.abs_corr_sub_inner_le {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  (b :
    (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3)))
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (mD : MeasurableSet D) :
  |(PhyslibQuantumMechanics.Bell.corr fun i j =>
          PhyslibColdAtoms.Scattering.countIn D (b (PhyslibColdAtoms.Scattering.rung₂ (i, j)))) -
        inner ℝ
          (PhyslibColdAtoms.Scattering.asVector fun j =>
            PhyslibColdAtoms.Scattering.outcome j.1 • b j)
          (PhyslibColdAtoms.Scattering.asVector fun j =>
            PhyslibColdAtoms.Scattering.outcome j.2 • b j)| ≤
    ∑ i, PhyslibColdAtoms.Scattering.countIn Dᶜ (b (PhyslibColdAtoms.Scattering.rung₂ i))
```

Hypotheses:

- `mD : MeasurableSet D`

### `PhyslibColdAtoms.Scattering.sum_counts_le`

```lean
theorem PhyslibColdAtoms.Scattering.sum_counts_le {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  (b :
    (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3)))
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (mD : MeasurableSet D) :
  PhyslibColdAtoms.Scattering.countIn D (b (PhyslibColdAtoms.Scattering.rung₂ (0, 0))) +
          PhyslibColdAtoms.Scattering.countIn D (b (PhyslibColdAtoms.Scattering.rung₂ (0, 1))) +
        PhyslibColdAtoms.Scattering.countIn D (b (PhyslibColdAtoms.Scattering.rung₂ (1, 0))) +
      PhyslibColdAtoms.Scattering.countIn D (b (PhyslibColdAtoms.Scattering.rung₂ (1, 1))) ≤
    PhyslibColdAtoms.Scattering.sizeOf₂ b ^ 2
```

Hypotheses:

- `mD : MeasurableSet D`

### `PhyslibColdAtoms.Scattering.exists_trial_vectors`

**The vectors of one trial.** `u` stands for the outcome of the first atom and depends only on its own laser phase, and `v` stands for that of the second atom.

```lean
theorem PhyslibColdAtoms.Scattering.exists_trial_vectors {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  [DecidableEq ρ₁] [DecidableEq ρ₂] {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {C₁ C₂ : Type}
  {B B₁ B₂ : ℝ} {k₁ : PhyslibColdAtoms.Scattering.AtomLasers A₁ ρ₁ C₁ B₁}
  {k₂ : PhyslibColdAtoms.Scattering.AtomLasers A₂ ρ₂ C₂ B₂} {σ ρ₀ ρ' : ℝ}
  (I : PhyslibColdAtoms.Scattering.InTime A₁ A₂ B σ ρ₀ ρ') {t : ℝ} {d₁ : ℝ → C₁} {d₂ : ℝ → C₂}
  (x :
    (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3)))
  {a b :
    ℝ →
      ℝ →
        ℝ →
          (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
            ↥(PhyslibColdAtoms.Scattering.Packet
                (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                  PhyslibColdAtoms.Scattering.Space3))}
  (fly : ∀ (φ₁ φ₂ : ℝ), k₁.Flight k₂ (d₁ φ₁) (d₂ φ₂) t σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂) (b φ₁ φ₂))
  (start : ∀ (φ₁ φ₂ : ℝ), a φ₁ φ₂ 0 = x) :
  ∃ u v,
    ∀ (φ₁ φ₂ : ℝ),
      (∃ a' b',
          k₁.Flight k₂ (d₁ φ₁) (d₂ φ₂) t σ ρ₀ ρ' φ₁ φ₂ a' b' ∧
            a' 0 = u φ₁ ∧
              ∀ (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)),
                b' ρ' j = PhyslibColdAtoms.Scattering.outcome j.1 • b φ₁ φ₂ ρ' j) ∧
        ∃ a' b',
          k₁.Flight k₂ (d₁ φ₁) (d₂ φ₂) t σ ρ₀ ρ' φ₁ φ₂ a' b' ∧
            a' 0 = v φ₂ ∧
              ∀ (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)),
                b' ρ' j = PhyslibColdAtoms.Scattering.outcome j.2 • b φ₁ φ₂ ρ' j
```

Hypotheses:

- `I : PhyslibColdAtoms.Scattering.InTime A₁ A₂ B σ ρ₀ ρ'`
- `fly : ∀ (φ₁ φ₂ : ℝ), k₁.Flight k₂ (d₁ φ₁) (d₂ φ₂) t σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂) (b φ₁ φ₂)`
- `start : ∀ (φ₁ φ₂ : ℝ), a φ₁ φ₂ 0 = x`

### `PhyslibColdAtoms.Scattering.NearStart`

A start that ends as the pair with the numbers `c` for its outcomes is near the start `q`, up to `E`, for any choice of the lasers.

```lean
def PhyslibColdAtoms.Scattering.NearStart {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁]
  [DecidableEq ρ₂] {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {C₁ C₂ : Type} {B₁ B₂ : ℝ}
  (k₁ : PhyslibColdAtoms.Scattering.AtomLasers A₁ ρ₁ C₁ B₁)
  (k₂ : PhyslibColdAtoms.Scattering.AtomLasers A₂ ρ₂ C₂ B₂) (t σ ρ₀ ρ' φ₁ φ₂ : ℝ)
  (c : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → ℂ)
  (x q :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3)))
  (E : ℝ) : Prop
```

Definition:

```lean
def NearStart (k₁ : AtomLasers A₁ ρ₁ C₁ B₁) (k₂ : AtomLasers A₂ ρ₂ C₂ B₂) (t σ ρ₀ ρ' φ₁ φ₂ : ℝ) (c : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → ℂ) (x q : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) (E : ℝ) : Prop :=
  ∀ (d₁ : C₁) (d₂ : C₂) (a b a' b' : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)), k₁.Flight k₂ d₁ d₂ t σ ρ₀ ρ' φ₁ φ₂ a b →
    k₁.Flight k₂ d₁ d₂ t σ ρ₀ ρ' φ₁ φ₂ a' b' → a 0 = extend x → (∀ j, b' ρ' j = c j • b ρ' j) → ‖asVector (a' 0) - startVector A₁ A₂ ρ₁ ρ₂ t q‖ ≤ E
```

### `PhyslibColdAtoms.Scattering.FewLost`

Most pairs stay in the two states and keep the selected momenta, up to `E`.

```lean
def PhyslibColdAtoms.Scattering.FewLost {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁]
  [DecidableEq ρ₂] {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {C₁ C₂ : Type} {B₁ B₂ : ℝ}
  (k₁ : PhyslibColdAtoms.Scattering.AtomLasers A₁ ρ₁ C₁ B₁)
  (k₂ : PhyslibColdAtoms.Scattering.AtomLasers A₂ ρ₂ C₂ B₂) (t σ ρ₀ ρ' φ₁ φ₂ : ℝ)
  (D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3))
  (x :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3)))
  (T E : ℝ) : Prop
```

Definition:

```lean
def FewLost (k₁ : AtomLasers A₁ ρ₁ C₁ B₁) (k₂ : AtomLasers A₂ ρ₂ C₂ B₂) (t σ ρ₀ ρ' φ₁ φ₂ : ℝ) (D : Set (Both Space3 Space3)) (x : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) (T E : ℝ) : Prop :=
  ∀ (d₁ : C₁) (d₂ : C₂) (a b : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)), k₁.Flight k₂ d₁ d₂ t σ ρ₀ ρ' φ₁ φ₂ a b →
    a 0 = extend x → T - ∑ i, ‖b ρ' (rung₂ i)‖ ^ 2 ≤ E ∧ ∑ i, countIn Dᶜ (b ρ' (rung₂ i)) ≤ E
```

### `PhyslibColdAtoms.Scattering.trial_sizes`

What the two vectors of a trial have to do with the pair after its pulses.

```lean
theorem PhyslibColdAtoms.Scattering.trial_sizes {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁]
  [DecidableEq ρ₂] {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {C₁ C₂ : Type} {B B₁ B₂ : ℝ}
  {k₁ : PhyslibColdAtoms.Scattering.AtomLasers A₁ ρ₁ C₁ B₁}
  {k₂ : PhyslibColdAtoms.Scattering.AtomLasers A₂ ρ₂ C₂ B₂} {σ ρ₀ ρ' t : ℝ} {d₁ : ℝ → C₁}
  {d₂ : ℝ → C₂}
  {x :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  {a b :
    ℝ →
      ℝ →
        ℝ →
          (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
            ↥(PhyslibColdAtoms.Scattering.Packet
                (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                  PhyslibColdAtoms.Scattering.Space3))}
  {u v :
    ℝ →
      (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (I : PhyslibColdAtoms.Scattering.InTime A₁ A₂ B σ ρ₀ ρ')
  (fly : ∀ (φ₁ φ₂ : ℝ), k₁.Flight k₂ (d₁ φ₁) (d₂ φ₂) t σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂) (b φ₁ φ₂))
  (begins : ∀ (φ₁ φ₂ : ℝ), a φ₁ φ₂ 0 = PhyslibColdAtoms.Scattering.extend x)
  (huv :
    ∀ (φ₁ φ₂ : ℝ),
      (∃ a' b',
          k₁.Flight k₂ (d₁ φ₁) (d₂ φ₂) t σ ρ₀ ρ' φ₁ φ₂ a' b' ∧
            a' 0 = u φ₁ ∧
              ∀ (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)),
                b' ρ' j = PhyslibColdAtoms.Scattering.outcome j.1 • b φ₁ φ₂ ρ' j) ∧
        ∃ a' b',
          k₁.Flight k₂ (d₁ φ₁) (d₂ φ₂) t σ ρ₀ ρ' φ₁ φ₂ a' b' ∧
            a' 0 = v φ₂ ∧
              ∀ (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)),
                b' ρ' j = PhyslibColdAtoms.Scattering.outcome j.2 • b φ₁ φ₂ ρ' j)
  (φ₁ φ₂ : ℝ) :
  (PhyslibColdAtoms.Scattering.sizeOf₂ (b φ₁ φ₂ ρ') = PhyslibColdAtoms.Scattering.sizeOf₂ x ∧
      PhyslibColdAtoms.Scattering.sizeOf₂ (u φ₁) =
        PhyslibColdAtoms.Scattering.sizeOf₂ fun j =>
          PhyslibColdAtoms.Scattering.outcome j.1 • b φ₁ φ₂ ρ' j) ∧
    (PhyslibColdAtoms.Scattering.sizeOf₂ (v φ₂) =
        PhyslibColdAtoms.Scattering.sizeOf₂ fun j =>
          PhyslibColdAtoms.Scattering.outcome j.2 • b φ₁ φ₂ ρ' j) ∧
      inner ℝ (PhyslibColdAtoms.Scattering.asVector (u φ₁))
          (PhyslibColdAtoms.Scattering.asVector (v φ₂)) =
        inner ℝ
          (PhyslibColdAtoms.Scattering.asVector fun j =>
            PhyslibColdAtoms.Scattering.outcome j.1 • b φ₁ φ₂ ρ' j)
          (PhyslibColdAtoms.Scattering.asVector fun j =>
            PhyslibColdAtoms.Scattering.outcome j.2 • b φ₁ φ₂ ρ' j)
```

Hypotheses:

- `I : PhyslibColdAtoms.Scattering.InTime A₁ A₂ B σ ρ₀ ρ'`
- `fly : ∀ (φ₁ φ₂ : ℝ), k₁.Flight k₂ (d₁ φ₁) (d₂ φ₂) t σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂) (b φ₁ φ₂)`
- `begins : ∀ (φ₁ φ₂ : ℝ), a φ₁ φ₂ 0 = PhyslibColdAtoms.Scattering.extend x`
- `huv : ∀ (φ₁ φ₂ : ℝ), (∃ a' b', k₁.Flight k₂ (d₁ φ₁) (d₂ φ₂) t σ ρ₀ ρ' φ₁ φ₂ a' b' ∧ a' 0 = u φ₁ ∧ ∀ (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), b' ρ' j = PhyslibColdAtoms.Scattering.outcome j.1 • b φ₁ φ₂ ρ' j) ∧ ∃ a' b', k₁.Flight k₂ (d₁ φ₁) (d₂ φ₂) t σ ρ₀ ρ' φ₁ φ₂ a' b' ∧ a' 0 = v φ₂ ∧ ∀ (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), b' ρ' j = PhyslibColdAtoms.Scattering.outcome j.2 • b φ₁ φ₂ ρ' j`

### `PhyslibColdAtoms.Scattering.trial_best`

**`S` of the vectors of one trial.**

```lean
theorem PhyslibColdAtoms.Scattering.trial_best {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁]
  [DecidableEq ρ₂] {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {C₁ C₂ : Type} {B B₁ B₂ : ℝ}
  {k₁ : PhyslibColdAtoms.Scattering.AtomLasers A₁ ρ₁ C₁ B₁}
  {k₂ : PhyslibColdAtoms.Scattering.AtomLasers A₂ ρ₂ C₂ B₂} {σ ρ₀ ρ' : ℝ}
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  {t : ℝ} {d₁ : ℝ → C₁} {d₂ : ℝ → C₂}
  {x :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  {a b :
    ℝ →
      ℝ →
        ℝ →
          (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
            ↥(PhyslibColdAtoms.Scattering.Packet
                (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                  PhyslibColdAtoms.Scattering.Space3))}
  {u v :
    ℝ →
      (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (I : PhyslibColdAtoms.Scattering.InTime A₁ A₂ B σ ρ₀ ρ')
  (fly : ∀ (φ₁ φ₂ : ℝ), k₁.Flight k₂ (d₁ φ₁) (d₂ φ₂) t σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂) (b φ₁ φ₂))
  (begins : ∀ (φ₁ φ₂ : ℝ), a φ₁ φ₂ 0 = PhyslibColdAtoms.Scattering.extend x)
  (huv :
    ∀ (φ₁ φ₂ : ℝ),
      (∃ a' b',
          k₁.Flight k₂ (d₁ φ₁) (d₂ φ₂) t σ ρ₀ ρ' φ₁ φ₂ a' b' ∧
            a' 0 = u φ₁ ∧
              ∀ (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)),
                b' ρ' j = PhyslibColdAtoms.Scattering.outcome j.1 • b φ₁ φ₂ ρ' j) ∧
        ∃ a' b',
          k₁.Flight k₂ (d₁ φ₁) (d₂ φ₂) t σ ρ₀ ρ' φ₁ φ₂ a' b' ∧
            a' 0 = v φ₂ ∧
              ∀ (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)),
                b' ρ' j = PhyslibColdAtoms.Scattering.outcome j.2 • b φ₁ φ₂ ρ' j)
  {T Z «δ» : ℝ} (f0 : 0 < T) (Z0 : 0 ≤ Z) (ZZ : Z ^ 2 = «δ» / 48)
  {q r :
    ℝ →
      Fin 2 × Fin 2 →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  {a₀ a₁ b₀ b₁ : ℝ}
  (best :
    (2 * √2 - «δ» / 5000) * T ^ 2 ≤
      PhyslibColdAtoms.Scattering.vectorCHSH (PhyslibColdAtoms.Scattering.asVector (q a₀))
        (PhyslibColdAtoms.Scattering.asVector (q a₁)) (PhyslibColdAtoms.Scattering.asVector (r b₀))
        (PhyslibColdAtoms.Scattering.asVector (r b₁)))
  (nq : ∀ (φ : ℝ), PhyslibColdAtoms.Scattering.sizeOf₂ (q φ) ^ 2 ≤ T ^ 2)
  (nr : ∀ (φ : ℝ), PhyslibColdAtoms.Scattering.sizeOf₂ (r φ) ^ 2 ≤ T ^ 2)
  (f1 : PhyslibColdAtoms.Scattering.FewLost k₁ k₂ t σ ρ₀ ρ' a₀ b₀ D x (T ^ 2) (Z ^ 2 * T ^ 2))
  (f2 : PhyslibColdAtoms.Scattering.FewLost k₁ k₂ t σ ρ₀ ρ' a₀ b₁ D x (T ^ 2) (Z ^ 2 * T ^ 2))
  (f3 : PhyslibColdAtoms.Scattering.FewLost k₁ k₂ t σ ρ₀ ρ' a₁ b₀ D x (T ^ 2) (Z ^ 2 * T ^ 2))
  (u1 :
    PhyslibColdAtoms.Scattering.NearStart k₁ k₂ t σ ρ₀ ρ' a₀ b₀
      (fun j => PhyslibColdAtoms.Scattering.outcome j.1) x (q a₀)
      (√(T ^ 2 - PhyslibColdAtoms.Scattering.sizeOf₂ (q a₀) ^ 2) + 2 * Z * T))
  (u2 :
    PhyslibColdAtoms.Scattering.NearStart k₁ k₂ t σ ρ₀ ρ' a₁ b₀
      (fun j => PhyslibColdAtoms.Scattering.outcome j.1) x (q a₁)
      (√(T ^ 2 - PhyslibColdAtoms.Scattering.sizeOf₂ (q a₁) ^ 2) + 2 * Z * T))
  (v1 :
    PhyslibColdAtoms.Scattering.NearStart k₁ k₂ t σ ρ₀ ρ' a₀ b₀
      (fun j => PhyslibColdAtoms.Scattering.outcome j.2) x (r b₀)
      (√(T ^ 2 - PhyslibColdAtoms.Scattering.sizeOf₂ (r b₀) ^ 2) + 2 * Z * T))
  (v2 :
    PhyslibColdAtoms.Scattering.NearStart k₁ k₂ t σ ρ₀ ρ' a₀ b₁
      (fun j => PhyslibColdAtoms.Scattering.outcome j.2) x (r b₁)
      (√(T ^ 2 - PhyslibColdAtoms.Scattering.sizeOf₂ (r b₁) ^ 2) + 2 * Z * T)) :
  (2 * √2 - 7 / 8 * «δ») * T ^ 2 ≤
    PhyslibColdAtoms.Scattering.vectorCHSH (PhyslibColdAtoms.Scattering.asVector (u a₀))
      (PhyslibColdAtoms.Scattering.asVector (u a₁)) (PhyslibColdAtoms.Scattering.asVector (v b₀))
      (PhyslibColdAtoms.Scattering.asVector (v b₁))
```

Hypotheses:

- `I : PhyslibColdAtoms.Scattering.InTime A₁ A₂ B σ ρ₀ ρ'`
- `fly : ∀ (φ₁ φ₂ : ℝ), k₁.Flight k₂ (d₁ φ₁) (d₂ φ₂) t σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂) (b φ₁ φ₂)`
- `begins : ∀ (φ₁ φ₂ : ℝ), a φ₁ φ₂ 0 = PhyslibColdAtoms.Scattering.extend x`
- `huv : ∀ (φ₁ φ₂ : ℝ), (∃ a' b', k₁.Flight k₂ (d₁ φ₁) (d₂ φ₂) t σ ρ₀ ρ' φ₁ φ₂ a' b' ∧ a' 0 = u φ₁ ∧ ∀ (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), b' ρ' j = PhyslibColdAtoms.Scattering.outcome j.1 • b φ₁ φ₂ ρ' j) ∧ ∃ a' b', k₁.Flight k₂ (d₁ φ₁) (d₂ φ₂) t σ ρ₀ ρ' φ₁ φ₂ a' b' ∧ a' 0 = v φ₂ ∧ ∀ (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), b' ρ' j = PhyslibColdAtoms.Scattering.outcome j.2 • b φ₁ φ₂ ρ' j`
- `f0 : 0 < T`
- `Z0 : 0 ≤ Z`
- `ZZ : Z ^ 2 = «δ» / 48`
- `best : (2 * √2 - «δ» / 5000) * T ^ 2 ≤ PhyslibColdAtoms.Scattering.vectorCHSH (PhyslibColdAtoms.Scattering.asVector (q a₀)) (PhyslibColdAtoms.Scattering.asVector (q a₁)) (PhyslibColdAtoms.Scattering.asVector (r b₀)) (PhyslibColdAtoms.Scattering.asVector (r b₁))`
- `nq : ∀ (φ : ℝ), PhyslibColdAtoms.Scattering.sizeOf₂ (q φ) ^ 2 ≤ T ^ 2`
- `nr : ∀ (φ : ℝ), PhyslibColdAtoms.Scattering.sizeOf₂ (r φ) ^ 2 ≤ T ^ 2`
- `f1 : PhyslibColdAtoms.Scattering.FewLost k₁ k₂ t σ ρ₀ ρ' a₀ b₀ D x (T ^ 2) (Z ^ 2 * T ^ 2)`
- `f2 : PhyslibColdAtoms.Scattering.FewLost k₁ k₂ t σ ρ₀ ρ' a₀ b₁ D x (T ^ 2) (Z ^ 2 * T ^ 2)`
- `f3 : PhyslibColdAtoms.Scattering.FewLost k₁ k₂ t σ ρ₀ ρ' a₁ b₀ D x (T ^ 2) (Z ^ 2 * T ^ 2)`
- `u1 : PhyslibColdAtoms.Scattering.NearStart k₁ k₂ t σ ρ₀ ρ' a₀ b₀ (fun j => PhyslibColdAtoms.Scattering.outcome j.1) x (q a₀) (√(T ^ 2 - PhyslibColdAtoms.Scattering.sizeOf₂ (q a₀) ^ 2) + 2 * Z * T)`
- `u2 : PhyslibColdAtoms.Scattering.NearStart k₁ k₂ t σ ρ₀ ρ' a₁ b₀ (fun j => PhyslibColdAtoms.Scattering.outcome j.1) x (q a₁) (√(T ^ 2 - PhyslibColdAtoms.Scattering.sizeOf₂ (q a₁) ^ 2) + 2 * Z * T)`
- `v1 : PhyslibColdAtoms.Scattering.NearStart k₁ k₂ t σ ρ₀ ρ' a₀ b₀ (fun j => PhyslibColdAtoms.Scattering.outcome j.2) x (r b₀) (√(T ^ 2 - PhyslibColdAtoms.Scattering.sizeOf₂ (r b₀) ^ 2) + 2 * Z * T)`
- `v2 : PhyslibColdAtoms.Scattering.NearStart k₁ k₂ t σ ρ₀ ρ' a₀ b₁ (fun j => PhyslibColdAtoms.Scattering.outcome j.2) x (r b₁) (√(T ^ 2 - PhyslibColdAtoms.Scattering.sizeOf₂ (r b₁) ^ 2) + 2 * Z * T)`

### `PhyslibColdAtoms.Scattering.AtomLasers.eventually_square`

**Pulse errors cost `S` only their square.** `f` is the pair long after the collision, with momenta in `D`, and ideal pulses give it almost `S = 2√2`. The real lasers may reach any number of other states of the atoms, and
their choice may differ from trial to trial (`ω`), for each atom in a way of its own. They are near ideal, up to the part `z` of the whole. When `z²` is at most `δ/50`, long enough flights have `S > 2√2 - δ`.

```lean
theorem PhyslibColdAtoms.Scattering.AtomLasers.eventually_square {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  [DecidableEq ρ₁] [DecidableEq ρ₂] {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {C₁ C₂ : Type}
  {B B₁ B₂ : ℝ} {k₁ : PhyslibColdAtoms.Scattering.AtomLasers A₁ ρ₁ C₁ B₁}
  {k₂ : PhyslibColdAtoms.Scattering.AtomLasers A₂ ρ₂ C₂ B₂} {σ ρ₀ ρ' : ℝ}
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  {z : ℝ} (N : k₁.Near k₂ D σ ρ₀ ρ' z) (z0 : 0 ≤ z)
  (I : PhyslibColdAtoms.Scattering.InTime A₁ A₂ B σ ρ₀ ρ') (mD : MeasurableSet D)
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
  (f0 : 0 < PhyslibColdAtoms.Scattering.sizeOf₂ f) {«δ» : ℝ} (δ0 : 0 < «δ») (δ1 : «δ» ≤ 1 / 5)
  (off : z ^ 2 ≤ «δ» / 50) {a₀ a₁ b₀ b₁ : ℝ}
  (best :
    2 * √2 - «δ» / 5000 ≤
      PhyslibColdAtoms.Scattering.countCHSH
        (fun φ₁ φ₂ i j =>
          ∫ (κ :
            PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3),
            PhyslibColdAtoms.Scattering.modelCount A₁ A₂ φ₁ φ₂ (fun n => ↑↑(f n)) 0 i j κ)
        a₀ a₁ b₀ b₁)
  {t : ℕ → ℝ} (ht : Filter.Tendsto t Filter.atTop Filter.atTop)
  {ψ :
    ℕ →
      Fin 2 × Fin 2 →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (hψ :
    Filter.Tendsto (fun n => ‖ψ n - PhyslibColdAtoms.Scattering.freeStart A₁ A₂ (t n) f‖)
      Filter.atTop (nhds 0)) :
  ∀ᶠ (n : ℕ) in Filter.atTop,
    ∀ {Ω : Type} [inst : MeasurableSpace Ω] (ν : MeasureTheory.Measure Ω)
      [MeasureTheory.IsProbabilityMeasure ν] {d₁ : ℝ → Ω → C₁} {d₂ : ℝ → Ω → C₂}
      {a b :
        ℝ →
          ℝ →
            Ω →
              ℝ →
                (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
                  ↥(PhyslibColdAtoms.Scattering.Packet
                      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                        PhyslibColdAtoms.Scattering.Space3))},
      (∀ (φ₁ φ₂ : ℝ) (ω : Ω),
          k₁.Flight k₂ (d₁ φ₁ ω) (d₂ φ₂ ω) (t n) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ ω) (b φ₁ φ₂ ω)) →
        (∀ (φ₁ φ₂ : ℝ) (ω : Ω), a φ₁ φ₂ ω 0 = PhyslibColdAtoms.Scattering.extend (ψ n)) →
          (∀ (φ₁ φ₂ : ℝ) (i j : Fin 2),
              MeasureTheory.AEStronglyMeasurable
                (fun ω =>
                  PhyslibColdAtoms.Scattering.countIn D
                    (b φ₁ φ₂ ω ρ' (PhyslibColdAtoms.Scattering.rung₂ (i, j))))
                ν) →
            2 * √2 - «δ» <
              PhyslibColdAtoms.Scattering.countCHSH
                (fun φ₁ φ₂ i j =>
                  ∫ (ω : Ω),
                    PhyslibColdAtoms.Scattering.countIn D
                      (b φ₁ φ₂ ω ρ' (PhyslibColdAtoms.Scattering.rung₂ (i, j))) ∂ν)
                a₀ a₁ b₀ b₁
```

Hypotheses:

- `N : k₁.Near k₂ D σ ρ₀ ρ' z`
- `z0 : 0 ≤ z`
- `I : PhyslibColdAtoms.Scattering.InTime A₁ A₂ B σ ρ₀ ρ'`
- `mD : MeasurableSet D`
- `hf : ∀ (i : Fin 2 × Fin 2), ∀ᵐ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), κ ∉ D → ↑↑(f i) κ = 0`
- `f0 : 0 < PhyslibColdAtoms.Scattering.sizeOf₂ f`
- `δ0 : 0 < «δ»`
- `δ1 : «δ» ≤ 1 / 5`
- `off : z ^ 2 ≤ «δ» / 50`
- `best : 2 * √2 - «δ» / 5000 ≤ PhyslibColdAtoms.Scattering.countCHSH (fun φ₁ φ₂ i j => ∫ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), PhyslibColdAtoms.Scattering.modelCount A₁ A₂ φ₁ φ₂ (fun n => ↑↑(f n)) 0 i j κ) a₀ a₁ b₀ b₁`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `hψ : Filter.Tendsto (fun n => ‖ψ n - PhyslibColdAtoms.Scattering.freeStart A₁ A₂ (t n) f‖) Filter.atTop (nhds 0)`

### `PhyslibColdAtoms.Scattering.eventually_square`

**Pulse errors cost `S` only their square.** `f` is the pair long after the collision, with momenta in `D`, and ideal pulses give it almost `S = 2√2`. The real pulses reach any number of other rungs, and the laser
phases wander, for each atom in a way of its own that may differ from trial to trial (`ω`). The amplitudes are off by at most the part `offBy B X K Y` of the whole. When the square of this part is at most `δ/50`, long
enough flights have `S > 2√2 - δ`.

```lean
theorem PhyslibColdAtoms.Scattering.eventually_square {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  [DecidableEq ρ₁] [DecidableEq ρ₂] {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {B σ ρ₀ ρ' : ℝ}
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {X K Y : ℝ}
  (Q : PhyslibColdAtoms.Scattering.Sequence A₁ A₂ r₁ r₂ B X K Y σ ρ₀ ρ' D) (mD : MeasurableSet D)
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
  (f0 : 0 < PhyslibColdAtoms.Scattering.sizeOf₂ f) {«δ» : ℝ} (δ0 : 0 < «δ») (δ1 : «δ» ≤ 1 / 5)
  (off : PhyslibColdAtoms.Scattering.offBy B X K Y ^ 2 ≤ «δ» / 50) {a₀ a₁ b₀ b₁ : ℝ}
  (best :
    2 * √2 - «δ» / 5000 ≤
      PhyslibColdAtoms.Scattering.countCHSH
        (fun φ₁ φ₂ i j =>
          ∫ (κ :
            PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3),
            PhyslibColdAtoms.Scattering.modelCount A₁ A₂ φ₁ φ₂ (fun n => ↑↑(f n)) 0 i j κ)
        a₀ a₁ b₀ b₁)
  {t : ℕ → ℝ} (ht : Filter.Tendsto t Filter.atTop Filter.atTop)
  {ψ :
    ℕ →
      Fin 2 × Fin 2 →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (hψ :
    Filter.Tendsto (fun n => ‖ψ n - PhyslibColdAtoms.Scattering.freeStart A₁ A₂ (t n) f‖)
      Filter.atTop (nhds 0)) :
  ∀ᶠ (n : ℕ) in Filter.atTop,
    ∀ {Ω : Type} [inst : MeasurableSpace Ω] (ν : MeasureTheory.Measure Ω)
      [MeasureTheory.IsProbabilityMeasure ν] {d₁ d₂ : ℝ → Ω → PhyslibColdAtoms.Scattering.Drift},
      (∀ (φ₁ φ₂ : ℝ) (ω : Ω), ((d₁ φ₁ ω).both (d₂ φ₂ ω)).Within A₁ A₂ Y) →
        ∀
          {a b :
            ℝ →
              ℝ →
                Ω →
                  ℝ →
                    (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
                      ↥(PhyslibColdAtoms.Scattering.Packet
                          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                            PhyslibColdAtoms.Scattering.Space3))},
          (∀ (φ₁ φ₂ : ℝ) (ω : Ω),
              PhyslibColdAtoms.Scattering.SweptFlight A₁ A₂ r₁ r₂ ((d₁ φ₁ ω).both (d₂ φ₂ ω)) (t n) σ
                ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ ω) (b φ₁ φ₂ ω)) →
            (∀ (φ₁ φ₂ : ℝ) (ω : Ω), a φ₁ φ₂ ω 0 = PhyslibColdAtoms.Scattering.extend (ψ n)) →
              (∀ (φ₁ φ₂ : ℝ) (i j : Fin 2),
                  MeasureTheory.AEStronglyMeasurable
                    (fun ω =>
                      PhyslibColdAtoms.Scattering.countIn D
                        (b φ₁ φ₂ ω ρ' (PhyslibColdAtoms.Scattering.rung₂ (i, j))))
                    ν) →
                2 * √2 - «δ» <
                  PhyslibColdAtoms.Scattering.countCHSH
                    (fun φ₁ φ₂ i j =>
                      ∫ (ω : Ω),
                        PhyslibColdAtoms.Scattering.countIn D
                          (b φ₁ φ₂ ω ρ' (PhyslibColdAtoms.Scattering.rung₂ (i, j))) ∂ν)
                    a₀ a₁ b₀ b₁
```

Hypotheses:

- `Q : PhyslibColdAtoms.Scattering.Sequence A₁ A₂ r₁ r₂ B X K Y σ ρ₀ ρ' D`
- `mD : MeasurableSet D`
- `hf : ∀ (i : Fin 2 × Fin 2), ∀ᵐ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), κ ∉ D → ↑↑(f i) κ = 0`
- `f0 : 0 < PhyslibColdAtoms.Scattering.sizeOf₂ f`
- `δ0 : 0 < «δ»`
- `δ1 : «δ» ≤ 1 / 5`
- `off : PhyslibColdAtoms.Scattering.offBy B X K Y ^ 2 ≤ «δ» / 50`
- `best : 2 * √2 - «δ» / 5000 ≤ PhyslibColdAtoms.Scattering.countCHSH (fun φ₁ φ₂ i j => ∫ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), PhyslibColdAtoms.Scattering.modelCount A₁ A₂ φ₁ φ₂ (fun n => ↑↑(f n)) 0 i j κ) a₀ a₁ b₀ b₁`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `hψ : Filter.Tendsto (fun n => ‖ψ n - PhyslibColdAtoms.Scattering.freeStart A₁ A₂ (t n) f‖) Filter.atTop (nhds 0)`
