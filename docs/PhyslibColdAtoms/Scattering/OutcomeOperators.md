# The outcomes of two atoms as operators on the pair before its pulses

Module `PhyslibColdAtoms.Scattering.OutcomeOperators`, source [`PhyslibColdAtoms/Scattering/OutcomeOperators.lean`](../../../PhyslibColdAtoms/Scattering/OutcomeOperators.lean).

## Overview

Long after the collision the counts of a pair with two momentum states for each atom are those of a model. This file writes them as mean values: for each laser phase of the first atom there is a Hermitian `2 × 2` matrix for each
momentum, `readout`, that gives the difference of its two outcomes. The second atom has its own. The correlation of both outcomes is the scalar product of the two vectors that they make of the pair.

## Key results

* `readout` : the matrix of one atom.
* `sum_branchProb_eq` : **the counts of the model are the mean values of two such matrices, one for each atom.**
* `sum_modelCount_first`, `sum_modelCount_second`, `sum_modelCount_both` : the same for the packets of a pair.

## Hypotheses

Those of the model in `LaserBeams`, which `AtomPlaces` derives.

## A. The matrix of one atom

### `PhyslibColdAtoms.Scattering.readout`

**The outcome of one atom as a matrix**, for the number `s i` that is read off for the outcome `i`.

```lean
def PhyslibColdAtoms.Scattering.readout (s : Fin 2 → ℝ) (U : PhyslibColdAtoms.Scattering.Branches)
  (m n : Fin 2) : ℂ
```

Definition:

```lean
noncomputable def readout (s : Fin 2 → ℝ) (U : Branches) (m n : Fin 2) : ℂ := ∑ k, ∑ i, (s i : ℂ) * (conj (U k i m) * U k i n)
```

### `PhyslibColdAtoms.Scattering.conj_readout`

```lean
theorem PhyslibColdAtoms.Scattering.conj_readout (s : Fin 2 → ℝ) (U : PhyslibColdAtoms.Scattering.Branches)
  (m n : Fin 2) :
  (starRingEnd ℂ) (PhyslibColdAtoms.Scattering.readout s U m n) =
    PhyslibColdAtoms.Scattering.readout s U n m
```

### `PhyslibColdAtoms.Scattering.readout_one`

No atom gets lost.

```lean
theorem PhyslibColdAtoms.Scattering.readout_one {U : PhyslibColdAtoms.Scattering.Branches} (h : U.Complete)
  (m n : Fin 2) : PhyslibColdAtoms.Scattering.readout (fun x => 1) U m n = if m = n then 1 else 0
```

Hypotheses:

- `h : U.Complete`

### `PhyslibColdAtoms.Scattering.sum_branchProb_eq`

**The counts of the model as mean values.**

```lean
theorem PhyslibColdAtoms.Scattering.sum_branchProb_eq (s s' : Fin 2 → ℝ)
  (U V : PhyslibColdAtoms.Scattering.Branches) (v : PhyslibQuantumMechanics.Bell.PairState) :
  ↑(∑ i, ∑ j, s i * s' j * PhyslibColdAtoms.Scattering.branchProb U V v i j) =
    ∑ m,
      ∑ n,
        PhyslibColdAtoms.Scattering.readout s U m.1 n.1 *
            PhyslibColdAtoms.Scattering.readout s' V m.2 n.2 *
          ((starRingEnd ℂ) (v m) * v n)
```

## B. The operators on the packets of a pair

### `PhyslibColdAtoms.Scattering.matFirst`

A matrix for each momentum of the first atom.

```lean
def PhyslibColdAtoms.Scattering.matFirst (w : Fin 2 → Fin 2 → PhyslibColdAtoms.Scattering.Space3 → ℂ)
  (f :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3)))
  (m : Fin 2 × Fin 2) :
  ↥(PhyslibColdAtoms.Scattering.Packet
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3))
```

Definition:

```lean
noncomputable def matFirst (w : Fin 2 → Fin 2 → Space3 → ℂ) (f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) (m : Fin 2 × Fin 2) : Packet (Both Space3 Space3) :=
  ∑ n, mult (fun κ => w m.1 n κ.fst) (f (n, m.2))
```

### `PhyslibColdAtoms.Scattering.matSecond`

A matrix for each momentum of the second atom.

```lean
def PhyslibColdAtoms.Scattering.matSecond (w : Fin 2 → Fin 2 → PhyslibColdAtoms.Scattering.Space3 → ℂ)
  (f :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3)))
  (m : Fin 2 × Fin 2) :
  ↥(PhyslibColdAtoms.Scattering.Packet
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3))
```

Definition:

```lean
noncomputable def matSecond (w : Fin 2 → Fin 2 → Space3 → ℂ) (f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) (m : Fin 2 × Fin 2) : Packet (Both Space3 Space3) :=
  ∑ n, mult (fun κ => w m.2 n κ.snd) (f (m.1, n))
```

### `PhyslibColdAtoms.Scattering.matFirst_ae`

```lean
theorem PhyslibColdAtoms.Scattering.matFirst_ae {w : Fin 2 → Fin 2 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hw : ∀ (m n : Fin 2), PhyslibColdAtoms.Scattering.Tame (w m n))
  (f :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3)))
  (m : Fin 2 × Fin 2) :
  ↑↑(PhyslibColdAtoms.Scattering.matFirst w f m) =ᵐ[MeasureTheory.volume] fun κ =>
    ∑ n, w m.1 n (WithLp.fst κ) * ↑↑(f (n, m.2)) κ
```

Hypotheses:

- `hw : ∀ (m n : Fin 2), PhyslibColdAtoms.Scattering.Tame (w m n)`

### `PhyslibColdAtoms.Scattering.matSecond_ae`

```lean
theorem PhyslibColdAtoms.Scattering.matSecond_ae
  {w : Fin 2 → Fin 2 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hw : ∀ (m n : Fin 2), PhyslibColdAtoms.Scattering.Tame (w m n))
  (f :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3)))
  (m : Fin 2 × Fin 2) :
  ↑↑(PhyslibColdAtoms.Scattering.matSecond w f m) =ᵐ[MeasureTheory.volume] fun κ =>
    ∑ n, w m.2 n (WithLp.snd κ) * ↑↑(f (m.1, n)) κ
```

Hypotheses:

- `hw : ∀ (m n : Fin 2), PhyslibColdAtoms.Scattering.Tame (w m n)`

### `PhyslibColdAtoms.Scattering.matFirst_off`

Where there are no pairs, a matrix makes none.

```lean
theorem PhyslibColdAtoms.Scattering.matFirst_off
  {w : Fin 2 → Fin 2 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hw : ∀ (m n : Fin 2), PhyslibColdAtoms.Scattering.Tame (w m n))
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
  (m : Fin 2 × Fin 2) :
  ∀ᵐ (κ :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
      PhyslibColdAtoms.Scattering.Space3),
    κ ∉ D → ↑↑(PhyslibColdAtoms.Scattering.matFirst w f m) κ = 0
```

Hypotheses:

- `hw : ∀ (m n : Fin 2), PhyslibColdAtoms.Scattering.Tame (w m n)`
- `hf : ∀ (i : Fin 2 × Fin 2), ∀ᵐ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), κ ∉ D → ↑↑(f i) κ = 0`

### `PhyslibColdAtoms.Scattering.matSecond_off`

```lean
theorem PhyslibColdAtoms.Scattering.matSecond_off
  {w : Fin 2 → Fin 2 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hw : ∀ (m n : Fin 2), PhyslibColdAtoms.Scattering.Tame (w m n))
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
  (m : Fin 2 × Fin 2) :
  ∀ᵐ (κ :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
      PhyslibColdAtoms.Scattering.Space3),
    κ ∉ D → ↑↑(PhyslibColdAtoms.Scattering.matSecond w f m) κ = 0
```

Hypotheses:

- `hw : ∀ (m n : Fin 2), PhyslibColdAtoms.Scattering.Tame (w m n)`
- `hf : ∀ (i : Fin 2 × Fin 2), ∀ᵐ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), κ ∉ D → ↑↑(f i) κ = 0`

### `PhyslibColdAtoms.Scattering.sum_inner_eq`

```lean
theorem PhyslibColdAtoms.Scattering.sum_inner_eq
  (f g :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))) :
  ∑ m, inner ℂ (f m) (g m) =
    ∫ (κ :
      PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3),
      ∑ m, (starRingEnd ℂ) (↑↑(f m) κ) * ↑↑(g m) κ
```

## C. The counts of the model

### `PhyslibColdAtoms.Scattering.FlyingAtom.readout`

The matrices of an atom in its two beams, for the laser phase `φ` of the splitting pulse.

```lean
def PhyslibColdAtoms.Scattering.FlyingAtom.readout (A : PhyslibColdAtoms.Scattering.FlyingAtom) (φ : ℝ)
  (s : Fin 2 → ℝ) (m n : Fin 2) (κ : PhyslibColdAtoms.Scattering.Space3) : ℂ
```

Definition:

```lean
noncomputable def FlyingAtom.readout (A : FlyingAtom) (φ : ℝ) (s : Fin 2 → ℝ) (m n : Fin 2) (κ : Space3) : ℂ := Scattering.readout s (A.branches 0 φ κ) m n
```

### `PhyslibColdAtoms.Scattering.FlyingAtom.tame_readout`

```lean
theorem PhyslibColdAtoms.Scattering.FlyingAtom.tame_readout (A : PhyslibColdAtoms.Scattering.FlyingAtom)
  (φ : ℝ) (s : Fin 2 → ℝ) (m n : Fin 2) : PhyslibColdAtoms.Scattering.Tame (A.readout φ s m n)
```

### `PhyslibColdAtoms.Scattering.sum_integral_modelCount`

```lean
theorem PhyslibColdAtoms.Scattering.sum_integral_modelCount (A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom)
  (φ₁ φ₂ : ℝ) (s s' : Fin 2 → ℝ)
  (f :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))) :
  ↑(∑ i,
        ∑ j,
          s i * s' j *
            ∫ (κ :
              PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                PhyslibColdAtoms.Scattering.Space3),
              PhyslibColdAtoms.Scattering.modelCount A₁ A₂ φ₁ φ₂ (fun n => ↑↑(f n)) 0 i j κ) =
    ∫ (κ :
      PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3),
      ∑ m,
        ∑ n,
          A₁.readout φ₁ s m.1 n.1 (WithLp.fst κ) * A₂.readout φ₂ s' m.2 n.2 (WithLp.snd κ) *
            ((starRingEnd ℂ) (↑↑(f m) κ) * ↑↑(f n) κ)
```

### `PhyslibColdAtoms.Scattering.sum_modelCount_first`

**The outcome of the first atom** is a mean value.

```lean
theorem PhyslibColdAtoms.Scattering.sum_modelCount_first (A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom)
  (φ₁ φ₂ : ℝ) (s : Fin 2 → ℝ)
  (f :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))) :
  ↑(∑ i,
        ∑ j,
          s i *
            ∫ (κ :
              PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                PhyslibColdAtoms.Scattering.Space3),
              PhyslibColdAtoms.Scattering.modelCount A₁ A₂ φ₁ φ₂ (fun n => ↑↑(f n)) 0 i j κ) =
    ∑ m, inner ℂ (f m) (PhyslibColdAtoms.Scattering.matFirst (A₁.readout φ₁ s) f m)
```

### `PhyslibColdAtoms.Scattering.sum_modelCount_second`

**The outcome of the second atom.**

```lean
theorem PhyslibColdAtoms.Scattering.sum_modelCount_second (A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom)
  (φ₁ φ₂ : ℝ) (s : Fin 2 → ℝ)
  (f :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))) :
  ↑(∑ i,
        ∑ j,
          s j *
            ∫ (κ :
              PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                PhyslibColdAtoms.Scattering.Space3),
              PhyslibColdAtoms.Scattering.modelCount A₁ A₂ φ₁ φ₂ (fun n => ↑↑(f n)) 0 i j κ) =
    ∑ m, inner ℂ (f m) (PhyslibColdAtoms.Scattering.matSecond (A₂.readout φ₂ s) f m)
```

### `PhyslibColdAtoms.Scattering.sum_modelCount_both`

**The correlation of both outcomes** is the scalar product of what the two atoms make of the pair, each with its own laser phase.

```lean
theorem PhyslibColdAtoms.Scattering.sum_modelCount_both (A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom)
  (φ₁ φ₂ : ℝ) (s s' : Fin 2 → ℝ)
  (f :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))) :
  ↑(∑ i,
        ∑ j,
          s i * s' j *
            ∫ (κ :
              PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                PhyslibColdAtoms.Scattering.Space3),
              PhyslibColdAtoms.Scattering.modelCount A₁ A₂ φ₁ φ₂ (fun n => ↑↑(f n)) 0 i j κ) =
    ∑ m,
      inner ℂ (PhyslibColdAtoms.Scattering.matFirst (A₁.readout φ₁ s) f m)
        (PhyslibColdAtoms.Scattering.matSecond (A₂.readout φ₂ s') f m)
```
