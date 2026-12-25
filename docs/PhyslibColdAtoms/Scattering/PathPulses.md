# An atom whose two paths see different laser strengths

Module `PhyslibColdAtoms.Scattering.PathPulses`, source [`PhyslibColdAtoms/Scattering/PathPulses.lean`](../../../PhyslibColdAtoms/Scattering/PathPulses.lean).

## Overview

An atom comes to the mirror pulse on two paths, and long after the collision these are far apart. So a laser beam with a profile has another
strength on each of them. The mirror pulse moves the two parts of the atom with two different areas. What it misses flies on, and is far
from the rest when the splitting pulse comes. There are then three places where the atom can be: the place where the two paths meet, and
one for the missed part of each path. The splitting pulse has its own strength at each of them, and parts at different places don't interfere.
So three `2 × 2` matrices describe what the lasers do to one momentum of the atom, one matrix for each place.

## Key results

* `Branches`, `Branches.Complete` : the three matrices, and the condition that no atom gets lost.
* `branchProb`, `sum_branchProb`, `corr_branchProb` : the four outcomes of a pair.
* `Branches.Complete.contraction` : the bias and the turn of the measurement together.
* `branches_point_ge`, `chsh_branch_ge` : what such pulses cost one pair, first without crossed pairs and then with them.
* `pathPulses`, `pathPulses_facts` : a mirror pulse with two strengths and a splitting pulse with three. **The missed parts only cost the
  square of their amplitude**, and two unequal mirror strengths the square of their difference.

## Hypotheses

A pulse moves an atom between two momenta. What the mirror pulse misses is far from the rest when the splitting pulse comes, so it doesn't interfere.
`AtomPlaces` derives this from the equation of motion, as a limit for a long flight.

## A. Three places

### `PhyslibColdAtoms.Scattering.Branches`

What the lasers do to one momentum of an atom: one matrix for each of the three places where the atom can be at the end.

```lean
abbrev PhyslibColdAtoms.Scattering.Branches : Type
```

Definition:

```lean
abbrev Branches := Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
```

### `PhyslibColdAtoms.Scattering.Branches.Complete`

**No atom gets lost**, all places together.

```lean
structure PhyslibColdAtoms.Scattering.Branches.Complete (U : PhyslibColdAtoms.Scattering.Branches) : Prop
```

Definition:

```lean
structure Complete : Prop where
  first : ∑ k, (Complex.normSq (U k 0 0) + Complex.normSq (U k 1 0)) = 1
  second : ∑ k, (Complex.normSq (U k 0 1) + Complex.normSq (U k 1 1)) = 1
  cross : ∑ k, (conj (U k 0 0) * U k 0 1 + conj (U k 1 0) * U k 1 1) = 0
```

### `PhyslibColdAtoms.Scattering.Branches.bias₀`

How much more often than not an atom from the first momentum comes out in it.

```lean
def PhyslibColdAtoms.Scattering.Branches.bias₀ (U : PhyslibColdAtoms.Scattering.Branches) : ℝ
```

Definition:

```lean
noncomputable def bias₀ : ℝ := ∑ k, (Complex.normSq (U k 0 0) - Complex.normSq (U k 1 0))
```

### `PhyslibColdAtoms.Scattering.Branches.bias₁`

The same for the second momentum.

```lean
def PhyslibColdAtoms.Scattering.Branches.bias₁ (U : PhyslibColdAtoms.Scattering.Branches) : ℝ
```

Definition:

```lean
noncomputable def bias₁ : ℝ := ∑ k, (Complex.normSq (U k 1 1) - Complex.normSq (U k 0 1))
```

### `PhyslibColdAtoms.Scattering.Branches.turn`

How the coherence of the two momenta becomes a difference of the outcomes.

```lean
def PhyslibColdAtoms.Scattering.Branches.turn (U : PhyslibColdAtoms.Scattering.Branches) : ℂ
```

Definition:

```lean
noncomputable def turn : ℂ := ∑ k, pulseTurn (U k)
```

### `PhyslibColdAtoms.Scattering.Branches.single`

An atom that is always at one place, with one matrix for all of it.

```lean
def PhyslibColdAtoms.Scattering.Branches.single (A : Matrix (Fin 2) (Fin 2) ℂ) :
  PhyslibColdAtoms.Scattering.Branches
```

Definition:

```lean
def single (A : Matrix (Fin 2) (Fin 2) ℂ) : Branches := ![A, 0, 0]
```

### `PhyslibColdAtoms.Scattering.Branches.single_complete`

```lean
theorem PhyslibColdAtoms.Scattering.Branches.single_complete {A : Matrix (Fin 2) (Fin 2) ℂ}
  (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
  (PhyslibColdAtoms.Scattering.Branches.single A).Complete
```

Hypotheses:

- `hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ`

### `PhyslibColdAtoms.Scattering.Branches.Complete.contraction`

**The bias and the turn together** are at most one, as for a single matrix.

```lean
theorem PhyslibColdAtoms.Scattering.Branches.Complete.contraction {U : PhyslibColdAtoms.Scattering.Branches}
  (h : U.Complete) : U.bias₀ ^ 2 + ‖U.turn‖ ^ 2 ≤ 1 ∧ U.bias₁ ^ 2 + ‖U.turn‖ ^ 2 ≤ 1
```

Hypotheses:

- `h : U.Complete`

### `PhyslibColdAtoms.Scattering.Branches.Complete.abs_bias₀_le`

```lean
theorem PhyslibColdAtoms.Scattering.Branches.Complete.abs_bias₀_le
  {U : PhyslibColdAtoms.Scattering.Branches} (h : U.Complete) : |U.bias₀| ≤ 1
```

Hypotheses:

- `h : U.Complete`

### `PhyslibColdAtoms.Scattering.Branches.Complete.abs_bias₁_le`

```lean
theorem PhyslibColdAtoms.Scattering.Branches.Complete.abs_bias₁_le
  {U : PhyslibColdAtoms.Scattering.Branches} (h : U.Complete) : |U.bias₁| ≤ 1
```

Hypotheses:

- `h : U.Complete`

### `PhyslibColdAtoms.Scattering.Branches.Complete.norm_turn_le`

```lean
theorem PhyslibColdAtoms.Scattering.Branches.Complete.norm_turn_le
  {U : PhyslibColdAtoms.Scattering.Branches} (h : U.Complete) : ‖U.turn‖ ≤ 1
```

Hypotheses:

- `h : U.Complete`

### `PhyslibColdAtoms.Scattering.Branches.Complete.norm_entry_le`

Each entry of each matrix is at most one.

```lean
theorem PhyslibColdAtoms.Scattering.Branches.Complete.norm_entry_le
  {U : PhyslibColdAtoms.Scattering.Branches} (h : U.Complete) (k : Fin 3) (i j : Fin 2) :
  ‖U k i j‖ ≤ 1
```

Hypotheses:

- `h : U.Complete`

## B. The outcomes of a pair

### `PhyslibColdAtoms.Scattering.branchProb`

**The probability of one outcome of a pair**: the sum over the places where the two atoms can be.

```lean
def PhyslibColdAtoms.Scattering.branchProb (U V : PhyslibColdAtoms.Scattering.Branches)
  (ψ : PhyslibQuantumMechanics.Bell.PairState) (i j : Fin 2) : ℝ
```

Definition:

```lean
noncomputable def branchProb (U V : Branches) (ψ : PairState) (i j : Fin 2) : ℝ := ∑ k, ∑ l, outProb (U k) (V l) ψ i j
```

### `PhyslibColdAtoms.Scattering.branchProb_nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.branchProb_nonneg (U V : PhyslibColdAtoms.Scattering.Branches)
  (ψ : PhyslibQuantumMechanics.Bell.PairState) (i j : Fin 2) :
  0 ≤ PhyslibColdAtoms.Scattering.branchProb U V ψ i j
```

### `PhyslibColdAtoms.Scattering.branchProb_single`

For one place it is `outProb`.

```lean
theorem PhyslibColdAtoms.Scattering.branchProb_single (A A' : Matrix (Fin 2) (Fin 2) ℂ) (u v v' w : ℂ) :
  PhyslibColdAtoms.Scattering.branchProb (PhyslibColdAtoms.Scattering.Branches.single A)
      (PhyslibColdAtoms.Scattering.Branches.single A')
      (PhyslibColdAtoms.Scattering.fourPair u v v' w) =
    PhyslibQuantumMechanics.Bell.outProb A A' (PhyslibColdAtoms.Scattering.fourPair u v v' w)
```

### `PhyslibColdAtoms.Scattering.corr_any`

The correlation for two matrices of any kind.

```lean
theorem PhyslibColdAtoms.Scattering.corr_any (A A' : Matrix (Fin 2) (Fin 2) ℂ) (u v v' w : ℂ) :
  PhyslibQuantumMechanics.Bell.corr
      (PhyslibQuantumMechanics.Bell.outProb A A' (PhyslibColdAtoms.Scattering.fourPair u v v' w)) =
    (Complex.normSq (A 0 0) - Complex.normSq (A 1 0)) *
                (Complex.normSq (A' 0 0) - Complex.normSq (A' 1 0)) *
              ‖u‖ ^ 2 +
            (Complex.normSq (A 1 1) - Complex.normSq (A 0 1)) *
                (Complex.normSq (A' 1 1) - Complex.normSq (A' 0 1)) *
              ‖w‖ ^ 2 +
          2 *
            (PhyslibColdAtoms.Scattering.pulseTurn A * PhyslibColdAtoms.Scattering.pulseTurn A' *
                ((starRingEnd ℂ) u * w)).re -
        ((Complex.normSq (A 0 0) - Complex.normSq (A 1 0)) *
                (Complex.normSq (A' 1 1) - Complex.normSq (A' 0 1)) *
              ‖v‖ ^ 2 +
            (Complex.normSq (A 1 1) - Complex.normSq (A 0 1)) *
                (Complex.normSq (A' 0 0) - Complex.normSq (A' 1 0)) *
              ‖v'‖ ^ 2 -
          2 *
            (PhyslibColdAtoms.Scattering.pulseTurn A *
                  (starRingEnd ℂ) (PhyslibColdAtoms.Scattering.pulseTurn A') *
                ((starRingEnd ℂ) v * v')).re) +
      2 *
        ((Complex.normSq (A 0 0) - Complex.normSq (A 1 0)) *
                (PhyslibColdAtoms.Scattering.pulseTurn A' * ((starRingEnd ℂ) u * v)).re -
              (Complex.normSq (A 1 1) - Complex.normSq (A 0 1)) *
                (PhyslibColdAtoms.Scattering.pulseTurn A' * ((starRingEnd ℂ) v' * w)).re +
            (Complex.normSq (A' 0 0) - Complex.normSq (A' 1 0)) *
              (PhyslibColdAtoms.Scattering.pulseTurn A * ((starRingEnd ℂ) u * v')).re -
          (Complex.normSq (A' 1 1) - Complex.normSq (A' 0 1)) *
            (PhyslibColdAtoms.Scattering.pulseTurn A * ((starRingEnd ℂ) v * w)).re)
```

### `PhyslibColdAtoms.Scattering.sum_any`

The sum of the four outcomes for two matrices of any kind.

```lean
theorem PhyslibColdAtoms.Scattering.sum_any (A A' : Matrix (Fin 2) (Fin 2) ℂ) (u v v' w : ℂ) :
  PhyslibQuantumMechanics.Bell.outProb A A' (PhyslibColdAtoms.Scattering.fourPair u v v' w) 0 0 +
          PhyslibQuantumMechanics.Bell.outProb A A' (PhyslibColdAtoms.Scattering.fourPair u v v' w)
            0 1 +
        PhyslibQuantumMechanics.Bell.outProb A A' (PhyslibColdAtoms.Scattering.fourPair u v v' w) 1
          0 +
      PhyslibQuantumMechanics.Bell.outProb A A' (PhyslibColdAtoms.Scattering.fourPair u v v' w) 1
        1 =
    (Complex.normSq (A 0 0) + Complex.normSq (A 1 0)) *
                    (Complex.normSq (A' 0 0) + Complex.normSq (A' 1 0)) *
                  ‖u‖ ^ 2 +
                (Complex.normSq (A 0 1) + Complex.normSq (A 1 1)) *
                    (Complex.normSq (A' 0 1) + Complex.normSq (A' 1 1)) *
                  ‖w‖ ^ 2 +
              (Complex.normSq (A 0 0) + Complex.normSq (A 1 0)) *
                  (Complex.normSq (A' 0 1) + Complex.normSq (A' 1 1)) *
                ‖v‖ ^ 2 +
            (Complex.normSq (A 0 1) + Complex.normSq (A 1 1)) *
                (Complex.normSq (A' 0 0) + Complex.normSq (A' 1 0)) *
              ‖v'‖ ^ 2 +
          2 *
            (((starRingEnd ℂ) (A 0 0) * A 0 1 + (starRingEnd ℂ) (A 1 0) * A 1 1) *
                  ((starRingEnd ℂ) (A' 0 0) * A' 0 1 + (starRingEnd ℂ) (A' 1 0) * A' 1 1) *
                ((starRingEnd ℂ) u * w)).re +
        2 *
          (((starRingEnd ℂ) (A 0 0) * A 0 1 + (starRingEnd ℂ) (A 1 0) * A 1 1) *
                (starRingEnd ℂ)
                  ((starRingEnd ℂ) (A' 0 0) * A' 0 1 + (starRingEnd ℂ) (A' 1 0) * A' 1 1) *
              ((starRingEnd ℂ) v * v')).re +
      2 *
        ((Complex.normSq (A 0 0) + Complex.normSq (A 1 0)) *
                (((starRingEnd ℂ) (A' 0 0) * A' 0 1 + (starRingEnd ℂ) (A' 1 0) * A' 1 1) *
                    ((starRingEnd ℂ) u * v)).re +
              (Complex.normSq (A 0 1) + Complex.normSq (A 1 1)) *
                (((starRingEnd ℂ) (A' 0 0) * A' 0 1 + (starRingEnd ℂ) (A' 1 0) * A' 1 1) *
                    ((starRingEnd ℂ) v' * w)).re +
            (Complex.normSq (A' 0 0) + Complex.normSq (A' 1 0)) *
              (((starRingEnd ℂ) (A 0 0) * A 0 1 + (starRingEnd ℂ) (A 1 0) * A 1 1) *
                  ((starRingEnd ℂ) u * v')).re +
          (Complex.normSq (A' 0 1) + Complex.normSq (A' 1 1)) *
            (((starRingEnd ℂ) (A 0 0) * A 0 1 + (starRingEnd ℂ) (A 1 0) * A 1 1) *
                ((starRingEnd ℂ) v * w)).re)
```

### `PhyslibColdAtoms.Scattering.sum_places`

Sums over the places of both atoms of products of one factor for each atom.

```lean
theorem PhyslibColdAtoms.Scattering.sum_places.{u_1} {R : Type u_1} [CommRing R] (f g : Fin 3 → R) (c : R) :
  ∑ k, ∑ l, f k * g l * c = ((∑ k, f k) * ∑ l, g l) * c
```

### `PhyslibColdAtoms.Scattering.sum_branchProb`

**The four outcomes add up to the weight.**

```lean
theorem PhyslibColdAtoms.Scattering.sum_branchProb {U V : PhyslibColdAtoms.Scattering.Branches}
  (hU : U.Complete) (hV : V.Complete) (u v v' w : ℂ) :
  PhyslibColdAtoms.Scattering.branchProb U V (PhyslibColdAtoms.Scattering.fourPair u v v' w) 0 0 +
          PhyslibColdAtoms.Scattering.branchProb U V (PhyslibColdAtoms.Scattering.fourPair u v v' w)
            0 1 +
        PhyslibColdAtoms.Scattering.branchProb U V (PhyslibColdAtoms.Scattering.fourPair u v v' w) 1
          0 +
      PhyslibColdAtoms.Scattering.branchProb U V (PhyslibColdAtoms.Scattering.fourPair u v v' w) 1
        1 =
    ‖u‖ ^ 2 + ‖w‖ ^ 2 + (‖v‖ ^ 2 + ‖v'‖ ^ 2)
```

Hypotheses:

- `hU : U.Complete`
- `hV : V.Complete`

### `PhyslibColdAtoms.Scattering.corr_branchProb`

**The correlation of a pair**: the first line is the one without crossed pairs.

```lean
theorem PhyslibColdAtoms.Scattering.corr_branchProb (U V : PhyslibColdAtoms.Scattering.Branches)
  (u v v' w : ℂ) :
  PhyslibQuantumMechanics.Bell.corr
      (PhyslibColdAtoms.Scattering.branchProb U V (PhyslibColdAtoms.Scattering.fourPair u v v' w)) =
    U.bias₀ * V.bias₀ * ‖u‖ ^ 2 + U.bias₁ * V.bias₁ * ‖w‖ ^ 2 +
          2 * (U.turn * V.turn * ((starRingEnd ℂ) u * w)).re -
        (U.bias₀ * V.bias₁ * ‖v‖ ^ 2 + U.bias₁ * V.bias₀ * ‖v'‖ ^ 2 -
          2 * (U.turn * (starRingEnd ℂ) V.turn * ((starRingEnd ℂ) v * v')).re) +
      2 *
        (U.bias₀ * (V.turn * ((starRingEnd ℂ) u * v)).re -
              U.bias₁ * (V.turn * ((starRingEnd ℂ) v' * w)).re +
            V.bias₀ * (U.turn * ((starRingEnd ℂ) u * v')).re -
          V.bias₁ * (U.turn * ((starRingEnd ℂ) v * w)).re)
```

## C. The price for one pair

### `PhyslibColdAtoms.Scattering.branches_point_ge`

**The Bell pairs.** The measurements of the two atoms turn the coherence nearly as two splitting pulses `S`, `S'` behind mirrors with the phases
`eA`, `eB`, up to `dA` and `dB`, and have biases of at most `βA`, `βB`.

```lean
theorem PhyslibColdAtoms.Scattering.branches_point_ge {UA UB : ℝ → PhyslibColdAtoms.Scattering.Branches}
  {S S' : PhyslibQuantumMechanics.Bragg.PulseShape} (hS : S.duration = S'.duration)
  {ΔA ΔB dA dB βA βB κ q : ℝ} (hκ : 0 < κ) {eA eB : ℂ} (nA : ‖eA‖ = 1) (nB : ‖eB‖ = 1)
  (tA :
    ∀ (φ : ℝ),
      ‖(UA φ).turn -
            Complex.I * PhyslibQuantumMechanics.Bragg.ph φ * (starRingEnd ℂ) (S.turn ΔA) * eA‖ ≤
        dA)
  (tB :
    ∀ (φ : ℝ),
      ‖(UB φ).turn -
            Complex.I * PhyslibQuantumMechanics.Bragg.ph φ * (starRingEnd ℂ) (S'.turn ΔB) * eB‖ ≤
        dB)
  (hB : ∀ (φ : ℝ), (UB φ).Complete) (bA : ∀ (φ : ℝ), |(UA φ).bias₀| ≤ βA ∧ |(UA φ).bias₁| ≤ βA)
  (bB : ∀ (φ : ℝ), |(UB φ).bias₀| ≤ βB ∧ |(UB φ).bias₁| ≤ βB)
  (hq :
    2 * √2 * (dA + dB) + (βA ^ 2 + βB ^ 2) +
        2 * √2 *
          ((S.bias ΔA ^ 2 + S'.bias ΔB ^ 2) / 2 + (|ΔA + ΔB| * S.duration + S.mismatch S') ^ 2 / 2 +
            (|ΔA + ΔB| * S.duration + S.mismatch S') ^ 2 / (2 * κ)) ≤
      q)
  (u w : ℂ) (α : ℝ) :
  2 * √2 *
        ((1 + κ) *
            (2 * (PhyslibQuantumMechanics.Bragg.ph α * (eA * eB * ((starRingEnd ℂ) u * w))).re) -
          κ * (‖u‖ ^ 2 + ‖w‖ ^ 2)) -
      q * (‖u‖ ^ 2 + ‖w‖ ^ 2) ≤
    PhyslibQuantumMechanics.Bell.bellS
      (fun φA φB =>
        (UA φA).bias₀ * (UB φB).bias₀ * ‖u‖ ^ 2 + (UA φA).bias₁ * (UB φB).bias₁ * ‖w‖ ^ 2 +
          2 * ((UA φA).turn * (UB φB).turn * ((starRingEnd ℂ) u * w)).re)
      α (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4)
```

Hypotheses:

- `hS : S.duration = S'.duration`
- `hκ : 0 < κ`
- `nA : ‖eA‖ = 1`
- `nB : ‖eB‖ = 1`
- `tA : ∀ (φ : ℝ), ‖(UA φ).turn - Complex.I * PhyslibQuantumMechanics.Bragg.ph φ * (starRingEnd ℂ) (S.turn ΔA) * eA‖ ≤ dA`
- `tB : ∀ (φ : ℝ), ‖(UB φ).turn - Complex.I * PhyslibQuantumMechanics.Bragg.ph φ * (starRingEnd ℂ) (S'.turn ΔB) * eB‖ ≤ dB`
- `hB : ∀ (φ : ℝ), (UB φ).Complete`
- `bA : ∀ (φ : ℝ), |(UA φ).bias₀| ≤ βA ∧ |(UA φ).bias₁| ≤ βA`
- `bB : ∀ (φ : ℝ), |(UB φ).bias₀| ≤ βB ∧ |(UB φ).bias₁| ≤ βB`
- `hq : 2 * √2 * (dA + dB) + (βA ^ 2 + βB ^ 2) + 2 * √2 * ((S.bias ΔA ^ 2 + S'.bias ΔB ^ 2) / 2 + (|ΔA + ΔB| * S.duration + S.mismatch S') ^ 2 / 2 + (|ΔA + ΔB| * S.duration + S.mismatch S') ^ 2 / (2 * κ)) ≤ q`

### `PhyslibColdAtoms.Scattering.abs_corr_branch_sub_le`

What the crossed pairs change in the correlation, as in `abs_corr_four_sub_le`.

```lean
theorem PhyslibColdAtoms.Scattering.abs_corr_branch_sub_le {U V : PhyslibColdAtoms.Scattering.Branches}
  (hU : U.Complete) (hV : V.Complete) {β β' : ℝ} (b₀ : |U.bias₀| ≤ β) (b₁ : |U.bias₁| ≤ β)
  (b₀' : |V.bias₀| ≤ β') (b₁' : |V.bias₁| ≤ β') (u v v' w : ℂ) :
  |PhyslibQuantumMechanics.Bell.corr
          (PhyslibColdAtoms.Scattering.branchProb U V
            (PhyslibColdAtoms.Scattering.fourPair u v v' w)) -
        (U.bias₀ * V.bias₀ * ‖u‖ ^ 2 + U.bias₁ * V.bias₁ * ‖w‖ ^ 2 +
          2 * (U.turn * V.turn * ((starRingEnd ℂ) u * w)).re)| ≤
    ‖v‖ ^ 2 + ‖v'‖ ^ 2 + 2 * ((β + β') * (√(‖u‖ ^ 2 + ‖w‖ ^ 2) * √(‖v‖ ^ 2 + ‖v'‖ ^ 2)))
```

Hypotheses:

- `hU : U.Complete`
- `hV : V.Complete`
- `b₀ : |U.bias₀| ≤ β`
- `b₁ : |U.bias₁| ≤ β`
- `b₀' : |V.bias₀| ≤ β'`
- `b₁' : |V.bias₁| ≤ β'`

### `PhyslibColdAtoms.Scattering.chsh_branch_ge`

The CHSH sum with crossed pairs, as in `chsh_four_ge`.

```lean
theorem PhyslibColdAtoms.Scattering.chsh_branch_ge {UA UB : ℝ → PhyslibColdAtoms.Scattering.Branches}
  (hA : ∀ (φ : ℝ), (UA φ).Complete) (hB : ∀ (φ : ℝ), (UB φ).Complete) {βA βB τ : ℝ} (hτ : 0 < τ)
  (bA : ∀ (φ : ℝ), |(UA φ).bias₀| ≤ βA ∧ |(UA φ).bias₁| ≤ βA)
  (bB : ∀ (φ : ℝ), |(UB φ).bias₀| ≤ βB ∧ |(UB φ).bias₁| ≤ βB) (u v v' w : ℂ) (a₀ a₁ b₀ b₁ : ℝ) :
  PhyslibQuantumMechanics.Bell.bellS
          (fun φ₁ φ₂ =>
            (UA φ₁).bias₀ * (UB φ₂).bias₀ * ‖u‖ ^ 2 + (UA φ₁).bias₁ * (UB φ₂).bias₁ * ‖w‖ ^ 2 +
              2 * ((UA φ₁).turn * (UB φ₂).turn * ((starRingEnd ℂ) u * w)).re)
          a₀ a₁ b₀ b₁ -
        τ * (βA + βB) ^ 2 * (‖u‖ ^ 2 + ‖w‖ ^ 2) -
      (4 + 16 / τ) * (‖v‖ ^ 2 + ‖v'‖ ^ 2) ≤
    PhyslibQuantumMechanics.Bell.bellS
      (fun φ₁ φ₂ =>
        PhyslibQuantumMechanics.Bell.corr
          (PhyslibColdAtoms.Scattering.branchProb (UA φ₁) (UB φ₂)
            (PhyslibColdAtoms.Scattering.fourPair u v v' w)))
      a₀ a₁ b₀ b₁
```

Hypotheses:

- `hA : ∀ (φ : ℝ), (UA φ).Complete`
- `hB : ∀ (φ : ℝ), (UB φ).Complete`
- `hτ : 0 < τ`
- `bA : ∀ (φ : ℝ), |(UA φ).bias₀| ≤ βA ∧ |(UA φ).bias₁| ≤ βA`
- `bB : ∀ (φ : ℝ), |(UB φ).bias₀| ≤ βB ∧ |(UB φ).bias₁| ≤ βB`

## D. A mirror with two strengths

### `PhyslibColdAtoms.Scattering.pathPulses`

**What an atom goes through whose two paths see different strengths.** The mirror pulse has the shape `S₀'` for the atom that comes with the first
momentum and `S₁'` for the one with the second. After the flight the two moved parts meet at one place, where the splitting pulse has the shape `S`. The missed
parts are at two other places, where it has the shapes `S₀` and `S₁`.

```lean
def PhyslibColdAtoms.Scattering.pathPulses (S S₀ S₁ S₀' S₁' : PhyslibQuantumMechanics.Bragg.PulseShape)
  (χ Δ : ℝ) (d₀ d₁ : ℂ) (φ : ℝ) : PhyslibColdAtoms.Scattering.Branches
```

Definition:

```lean
noncomputable def pathPulses (S S₀ S₁ S₀' S₁' : PulseShape) (χ Δ : ℝ) (d₀ d₁ : ℂ) (φ : ℝ) : Branches :=
  ![wholePulse S Δ φ * !![0, d₀ * wholePulse S₁' Δ χ 0 1; d₁ * wholePulse S₀' Δ χ 1 0, 0], wholePulse S₀ Δ φ * !![d₀ * wholePulse S₀' Δ χ 0 0, 0; 0, 0],
    wholePulse S₁ Δ φ * !![0, 0; 0, d₁ * wholePulse S₁' Δ χ 1 1]]
```

### `PhyslibColdAtoms.Scattering.pathPulses_complete`

**No atom gets lost.**

```lean
theorem PhyslibColdAtoms.Scattering.pathPulses_complete (S S₀ S₁ : PhyslibQuantumMechanics.Bragg.PulseShape)
  {S₀' S₁' : PhyslibQuantumMechanics.Bragg.PulseShape} (χ Δ : ℝ) {d₀ d₁ : ℂ} (h₀ : ‖d₀‖ = 1)
  (h₁ : ‖d₁‖ = 1) (φ : ℝ) :
  (PhyslibColdAtoms.Scattering.pathPulses S S₀ S₁ S₀' S₁' χ Δ d₀ d₁ φ).Complete
```

Hypotheses:

- `h₀ : ‖d₀‖ = 1`
- `h₁ : ‖d₁‖ = 1`

### `PhyslibColdAtoms.Scattering.pathPulses_facts`

**What the measurement of such an atom does.** Its biases are at most those of the splitting pulses, and its turn differs from the one behind a perfect
mirror by at most `a²`. Here `a` bounds the amplitude that each path misses, with half the difference of the two mirror pulses added.

```lean
theorem PhyslibColdAtoms.Scattering.pathPulses_facts (S S₀ S₁ : PhyslibQuantumMechanics.Bragg.PulseShape)
  {S₀' S₁' : PhyslibQuantumMechanics.Bragg.PulseShape} (χ Δ : ℝ) {d₀ d₁ : ℂ} (h₀ : ‖d₀‖ = 1)
  (h₁ : ‖d₁‖ = 1) (φ : ℝ) (s₀ : S₀'.IsSymmetric) (s₁ : S₁'.IsSymmetric)
  (hd : S₀'.duration = S₁'.duration) {a β : ℝ}
  (m₀ : PhyslibColdAtoms.Scattering.mirrorMiss S₀' Δ + S₀'.mismatch S₁' / 2 ≤ a)
  (m₁ : PhyslibColdAtoms.Scattering.mirrorMiss S₁' Δ + S₀'.mismatch S₁' / 2 ≤ a)
  (hβ : PhyslibColdAtoms.Scattering.splitBias S Δ ≤ β)
  (hβ₀ : PhyslibColdAtoms.Scattering.splitBias S₀ Δ ≤ β)
  (hβ₁ : PhyslibColdAtoms.Scattering.splitBias S₁ Δ ≤ β) :
  (|(PhyslibColdAtoms.Scattering.pathPulses S S₀ S₁ S₀' S₁' χ Δ d₀ d₁ φ).bias₀| ≤ β ∧
      |(PhyslibColdAtoms.Scattering.pathPulses S S₀ S₁ S₀' S₁' χ Δ d₀ d₁ φ).bias₁| ≤ β) ∧
    ‖(PhyslibColdAtoms.Scattering.pathPulses S S₀ S₁ S₀' S₁' χ Δ d₀ d₁ φ).turn -
          Complex.I * PhyslibQuantumMechanics.Bragg.ph φ * (starRingEnd ℂ) (S.turn Δ) *
            ((starRingEnd ℂ) d₁ * d₀ * PhyslibQuantumMechanics.Bragg.ph (-(2 * χ)))‖ ≤
      a ^ 2
```

Hypotheses:

- `h₀ : ‖d₀‖ = 1`
- `h₁ : ‖d₁‖ = 1`
- `s₀ : S₀'.IsSymmetric`
- `s₁ : S₁'.IsSymmetric`
- `hd : S₀'.duration = S₁'.duration`
- `m₀ : PhyslibColdAtoms.Scattering.mirrorMiss S₀' Δ + S₀'.mismatch S₁' / 2 ≤ a`
- `m₁ : PhyslibColdAtoms.Scattering.mirrorMiss S₁' Δ + S₀'.mismatch S₁' / 2 ≤ a`
- `hβ : PhyslibColdAtoms.Scattering.splitBias S Δ ≤ β`
- `hβ₀ : PhyslibColdAtoms.Scattering.splitBias S₀ Δ ≤ β`
- `hβ₁ : PhyslibColdAtoms.Scattering.splitBias S₁ Δ ≤ β`
