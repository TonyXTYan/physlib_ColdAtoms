# Weakly interacting atoms are in one state

Module `PhyslibColdAtoms.Condensate.Condensation`, source [`PhyslibColdAtoms/Condensate/Condensation.lean`](../../../PhyslibColdAtoms/Condensate/Condensation.lean).

## Overview

`MeanField` says that the lowest energy of `N` bosons with the interaction `w/(N - 1)` is, to leading
order, that of a condensate. This file says something about the atoms themselves: in every state of
`N` atoms with nearly the lowest energy, nearly all atoms are in one and the same state `φ`.

The share of the atoms in `φ` is `⟨φ|γ|φ⟩`, with `γ` the one-atom density matrix of the `N`-atom wave
function, normalised to `tr γ = 1`. In terms of the wave function it is `∫ |⟨φ, Ψ(·, Y)⟩|² dY`, with `Y`
the positions of the other atoms (`share`).

The interaction `w` is of positive type here. Attraction is not covered.

## What is needed about one atom

Each atom moves in the mean field of the others, with the energy `⟨ψ|T + V + w * |φ|²|ψ⟩`
(`fieldEnergy`). If every state orthogonal to `φ` costs at least `Δ > 0` more than `φ` (`HasGap`), then
atoms outside `φ` cost energy that the `N` atoms do not have.

* `one_sub_share_le` bounds the share outside `φ` by `(τ + η + w(0)/(2(N - 1)))/Δ`. Here `τ`
  bounds excess energy per atom and `η` is the error in the gap. This gives a bounded number
  outside if `Δ` stays bounded below by a positive constant and `τ + η = O(1/N)`.

A gap for one atom without interaction gives an approximate gap:

* `exists_hasGap` : if the first excited level of `T + V` is at least `q > w(0)` above the lowest and
  `w ≥ 0`, then there are states `φ` with a gap `(q - w(0))/2`, up to any given `η > 0`. That the
  Hartree energy has a minimiser is not needed: `φ` is a state close enough to the infimum.
* `exists_condensate` : so for every `ε > 0` there is one state `φ`, the same for all `N`, that holds a
  share of at least `1 - ε` of the atoms once `N` is large and the energy close to the lowest.
  Here `φ` can depend on `ε`. This result alone gives neither a bounded depleted number nor an
  exact product state.

`TrapGap` proves the gap of `T + V` for a harmonic trap.

## A. Overlaps

### `PhyslibColdAtoms.ManyAtoms.overlap`

The amplitude `⟨φ, ψ⟩`.

```lean
def PhyslibColdAtoms.ManyAtoms.overlap {d : ℕ} (φ ψ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ) : ℂ
```

Definition:

```lean
noncomputable def overlap (φ ψ : Pos d → ℂ) : ℂ := ∫ x, (starRingEnd ℂ) (φ x) * ψ x
```

### `PhyslibColdAtoms.ManyAtoms.IsWave.memLp`

```lean
theorem PhyslibColdAtoms.ManyAtoms.IsWave.memLp {d : ℕ} {V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  {f : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ} (h : PhyslibColdAtoms.ManyAtoms.IsWave V f) :
  MeasureTheory.MemLp f 2 MeasureTheory.volume
```

Hypotheses:

- `h : PhyslibColdAtoms.ManyAtoms.IsWave V f`

### `PhyslibColdAtoms.ManyAtoms.IsWave.memLp_conj`

```lean
theorem PhyslibColdAtoms.ManyAtoms.IsWave.memLp_conj {d : ℕ} {V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  {f : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ} (h : PhyslibColdAtoms.ManyAtoms.IsWave V f) :
  MeasureTheory.MemLp (fun x => (starRingEnd ℂ) (f x)) 2 MeasureTheory.volume
```

Hypotheses:

- `h : PhyslibColdAtoms.ManyAtoms.IsWave V f`

### `PhyslibColdAtoms.ManyAtoms.integrable_overlap`

```lean
theorem PhyslibColdAtoms.ManyAtoms.integrable_overlap {d : ℕ} {V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  {φ f : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ} (hφ : PhyslibColdAtoms.ManyAtoms.IsWave V φ)
  (hf : PhyslibColdAtoms.ManyAtoms.IsWave V f) :
  MeasureTheory.Integrable (fun x => (starRingEnd ℂ) (φ x) * f x) MeasureTheory.volume
```

Hypotheses:

- `hφ : PhyslibColdAtoms.ManyAtoms.IsWave V φ`
- `hf : PhyslibColdAtoms.ManyAtoms.IsWave V f`

### `PhyslibColdAtoms.ManyAtoms.norm_overlap_sq_le`

```lean
theorem PhyslibColdAtoms.ManyAtoms.norm_overlap_sq_le {d : ℕ} {V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  {φ f : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ} (hφ : PhyslibColdAtoms.ManyAtoms.IsWave V φ)
  (hf : PhyslibColdAtoms.ManyAtoms.IsWave V f) :
  ‖PhyslibColdAtoms.ManyAtoms.overlap φ f‖ ^ 2 ≤
    (∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖φ x‖ ^ 2) *
      ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖f x‖ ^ 2
```

Hypotheses:

- `hφ : PhyslibColdAtoms.ManyAtoms.IsWave V φ`
- `hf : PhyslibColdAtoms.ManyAtoms.IsWave V f`

### `PhyslibColdAtoms.ManyAtoms.overlap_const_mul`

```lean
theorem PhyslibColdAtoms.ManyAtoms.overlap_const_mul {d : ℕ} (φ f : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ)
  (c : ℂ) :
  (PhyslibColdAtoms.ManyAtoms.overlap φ fun x => c * f x) =
    c * PhyslibColdAtoms.ManyAtoms.overlap φ f
```

### `PhyslibColdAtoms.ManyAtoms.overlap_add`

```lean
theorem PhyslibColdAtoms.ManyAtoms.overlap_add {d : ℕ} {V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  {φ f g : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ} (hφ : PhyslibColdAtoms.ManyAtoms.IsWave V φ)
  (hf : PhyslibColdAtoms.ManyAtoms.IsWave V f) (hg : PhyslibColdAtoms.ManyAtoms.IsWave V g)
  (a b : ℂ) :
  (PhyslibColdAtoms.ManyAtoms.overlap φ fun x => a * f x + b * g x) =
    a * PhyslibColdAtoms.ManyAtoms.overlap φ f + b * PhyslibColdAtoms.ManyAtoms.overlap φ g
```

Hypotheses:

- `hφ : PhyslibColdAtoms.ManyAtoms.IsWave V φ`
- `hf : PhyslibColdAtoms.ManyAtoms.IsWave V f`
- `hg : PhyslibColdAtoms.ManyAtoms.IsWave V g`

### `PhyslibColdAtoms.ManyAtoms.overlap_conj`

```lean
theorem PhyslibColdAtoms.ManyAtoms.overlap_conj {d : ℕ} (φ f : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ) :
  (starRingEnd ℂ) (PhyslibColdAtoms.ManyAtoms.overlap φ f) = PhyslibColdAtoms.ManyAtoms.overlap f φ
```

### `PhyslibColdAtoms.ManyAtoms.overlap_self`

```lean
theorem PhyslibColdAtoms.ManyAtoms.overlap_self {d : ℕ} (φ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ) :
  PhyslibColdAtoms.ManyAtoms.overlap φ φ = ↑(∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖φ x‖ ^ 2)
```

## B. Superpositions of two waves

### `PhyslibColdAtoms.ManyAtoms.partialD_comb`

```lean
theorem PhyslibColdAtoms.ManyAtoms.partialD_comb {d : ℕ} {f g : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ}
  (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (a b : ℂ) (i : Fin d)
  (x : PhyslibColdAtoms.ManyAtoms.Pos d) :
  PhyslibColdAtoms.ManyAtoms.partialD i (fun x => a * f x + b * g x) x =
    a * PhyslibColdAtoms.ManyAtoms.partialD i f x + b * PhyslibColdAtoms.ManyAtoms.partialD i g x
```

Hypotheses:

- `hf : Differentiable ℝ f`
- `hg : Differentiable ℝ g`

### `PhyslibColdAtoms.ManyAtoms.norm_comb_sq_le`

```lean
theorem PhyslibColdAtoms.ManyAtoms.norm_comb_sq_le (a b s t : ℂ) :
  ‖a * s + b * t‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 * ‖s‖ ^ 2 + 2 * ‖b‖ ^ 2 * ‖t‖ ^ 2
```

### `PhyslibColdAtoms.ManyAtoms.IsWave.comb`

Superpositions of waves are waves.

```lean
theorem PhyslibColdAtoms.ManyAtoms.IsWave.comb {d : ℕ} {V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  {f g : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ} (hf : PhyslibColdAtoms.ManyAtoms.IsWave V f)
  (hg : PhyslibColdAtoms.ManyAtoms.IsWave V g) (a b : ℂ) :
  PhyslibColdAtoms.ManyAtoms.IsWave V fun x => a * f x + b * g x
```

Hypotheses:

- `hf : PhyslibColdAtoms.ManyAtoms.IsWave V f`
- `hg : PhyslibColdAtoms.ManyAtoms.IsWave V g`

### `PhyslibColdAtoms.ManyAtoms.norm_unitary`

```lean
theorem PhyslibColdAtoms.ManyAtoms.norm_unitary (a b s t : ℂ) :
  ‖a * s + b * t‖ ^ 2 + ‖-(starRingEnd ℂ) b * s + (starRingEnd ℂ) a * t‖ ^ 2 =
    (‖a‖ ^ 2 + ‖b‖ ^ 2) * (‖s‖ ^ 2 + ‖t‖ ^ 2)
```

### `PhyslibColdAtoms.ManyAtoms.integral_norm_unitary`

`|f|²` summed over a pair of waves does not change if the pair is rotated.

```lean
theorem PhyslibColdAtoms.ManyAtoms.integral_norm_unitary {d : ℕ} {V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  {f g : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ} (hf : PhyslibColdAtoms.ManyAtoms.IsWave V f)
  (hg : PhyslibColdAtoms.ManyAtoms.IsWave V g) (a b : ℂ) :
  (∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖a * f x + b * g x‖ ^ 2) +
      ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d),
        ‖-(starRingEnd ℂ) b * f x + (starRingEnd ℂ) a * g x‖ ^ 2 =
    (‖a‖ ^ 2 + ‖b‖ ^ 2) *
      ((∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖f x‖ ^ 2) +
        ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖g x‖ ^ 2)
```

Hypotheses:

- `hf : PhyslibColdAtoms.ManyAtoms.IsWave V f`
- `hg : PhyslibColdAtoms.ManyAtoms.IsWave V g`

## C. One atom in the mean field

### `PhyslibColdAtoms.ManyAtoms.fieldEnergy`

Energy of `ψ` in the field `w * |φ|²` of a condensate in the state `φ`.

```lean
def PhyslibColdAtoms.ManyAtoms.fieldEnergy {d : ℕ} (m : ℝ) (V w : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ)
  (φ ψ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ) : ℝ
```

Definition:

```lean
noncomputable def fieldEnergy (m : ℝ) (V w : Pos d → ℝ) (φ ψ : Pos d → ℂ) : ℝ :=
  oneBody m V ψ + pairing w φ ψ
```

### `PhyslibColdAtoms.ManyAtoms.HasGap`

In the field of `φ`, every state costs at least `Δ` for each part of it outside `φ`, up to `η`.

```lean
def PhyslibColdAtoms.ManyAtoms.HasGap {d : ℕ} (m : ℝ) (V w : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ)
  (φ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ) (Δ η : ℝ) : Prop
```

Definition:

```lean
def HasGap (m : ℝ) (V w : Pos d → ℝ) (φ : Pos d → ℂ) (Δ η : ℝ) : Prop :=
  ∀ ψ, IsOneState V w ψ →
    fieldEnergy m V w φ φ + Δ * (1 - ‖overlap φ ψ‖ ^ 2) - η ≤ fieldEnergy m V w φ ψ
```

### `PhyslibColdAtoms.ManyAtoms.fieldEnergy_const_mul`

```lean
theorem PhyslibColdAtoms.ManyAtoms.fieldEnergy_const_mul {d : ℕ}
  {V w : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ} {φ f : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ} {m : ℝ}
  (hf : Differentiable ℝ f) (c : ℂ) :
  (PhyslibColdAtoms.ManyAtoms.fieldEnergy m V w φ fun x => c * f x) =
    ‖c‖ ^ 2 * PhyslibColdAtoms.ManyAtoms.fieldEnergy m V w φ f
```

Hypotheses:

- `hf : Differentiable ℝ f`

### `PhyslibColdAtoms.ManyAtoms.fieldEnergy_unitary`

The field energy summed over a pair of waves does not change if the pair is rotated.

```lean
theorem PhyslibColdAtoms.ManyAtoms.fieldEnergy_unitary {d : ℕ} {V w : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  {φ f g : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ} {m : ℝ} (hwm : Measurable w) {C : ℝ}
  (hC : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), |w x| ≤ C)
  (hφ : PhyslibColdAtoms.ManyAtoms.IsWave V φ) (hf : PhyslibColdAtoms.ManyAtoms.IsWave V f)
  (hg : PhyslibColdAtoms.ManyAtoms.IsWave V g) (a b : ℂ) :
  ((PhyslibColdAtoms.ManyAtoms.fieldEnergy m V w φ fun x => a * f x + b * g x) +
      PhyslibColdAtoms.ManyAtoms.fieldEnergy m V w φ fun x =>
        -(starRingEnd ℂ) b * f x + (starRingEnd ℂ) a * g x) =
    (‖a‖ ^ 2 + ‖b‖ ^ 2) *
      (PhyslibColdAtoms.ManyAtoms.fieldEnergy m V w φ f +
        PhyslibColdAtoms.ManyAtoms.fieldEnergy m V w φ g)
```

Hypotheses:

- `hwm : Measurable w`
- `hC : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), |w x| ≤ C`
- `hφ : PhyslibColdAtoms.ManyAtoms.IsWave V φ`
- `hf : PhyslibColdAtoms.ManyAtoms.IsWave V f`
- `hg : PhyslibColdAtoms.ManyAtoms.IsWave V g`

### `PhyslibColdAtoms.ManyAtoms.pairing_nonneg`

```lean
theorem PhyslibColdAtoms.ManyAtoms.pairing_nonneg {d : ℕ} {w : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  (hw0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), 0 ≤ w x)
  (φ f : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ) : 0 ≤ PhyslibColdAtoms.ManyAtoms.pairing w φ f
```

Hypotheses:

- `hw0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), 0 ≤ w x`

### `PhyslibColdAtoms.ManyAtoms.HasGap.wave`

The gap for a wave with any number of atoms.

```lean
theorem PhyslibColdAtoms.ManyAtoms.HasGap.wave {d : ℕ} {V w : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  {φ f : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ} {m : ℝ} (hwm : Measurable w) {C : ℝ}
  (hC : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), |w x| ≤ C) (hm : 0 < m)
  (hV : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), 0 ≤ V x) {Δ η : ℝ}
  (hφ : PhyslibColdAtoms.ManyAtoms.IsWave V φ) (h : PhyslibColdAtoms.ManyAtoms.HasGap m V w φ Δ η)
  (hf : PhyslibColdAtoms.ManyAtoms.IsWave V f) :
  ((PhyslibColdAtoms.ManyAtoms.fieldEnergy m V w φ φ + Δ - η) *
        ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖f x‖ ^ 2) -
      Δ * ‖PhyslibColdAtoms.ManyAtoms.overlap φ f‖ ^ 2 ≤
    PhyslibColdAtoms.ManyAtoms.fieldEnergy m V w φ f
```

Hypotheses:

- `hwm : Measurable w`
- `hC : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), |w x| ≤ C`
- `hm : 0 < m`
- `hV : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), 0 ≤ V x`
- `hφ : PhyslibColdAtoms.ManyAtoms.IsWave V φ`
- `h : PhyslibColdAtoms.ManyAtoms.HasGap m V w φ Δ η`
- `hf : PhyslibColdAtoms.ManyAtoms.IsWave V f`

## D. The share of the atoms in one state

### `PhyslibColdAtoms.ManyAtoms.share`

The share of the atoms that are in the state `φ`: `⟨φ|γ|φ⟩` for the one-atom density matrix
`γ(x, x') = ∫ Φ(x, Y) Φ*(x', Y) dY`. Since `Φ` is symmetric it does not matter which atom is singled
out.

```lean
def PhyslibColdAtoms.ManyAtoms.share {d n : ℕ} (φ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ)
  (Φ : (Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos d) → ℂ) : ℝ
```

Definition:

```lean
noncomputable def share (φ : Pos d → ℂ) (Φ : (Fin (n + 1) → Pos d) → ℂ) : ℝ :=
  ∫ Y, ‖overlap φ (slice Φ Y)‖ ^ 2
```

### `PhyslibColdAtoms.ManyAtoms.share_product`

All atoms of a product state are in that state.

```lean
theorem PhyslibColdAtoms.ManyAtoms.share_product {d n : ℕ} {φ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ}
  (h1 : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖φ x‖ ^ 2 = 1) :
  PhyslibColdAtoms.ManyAtoms.share φ (PhyslibColdAtoms.ManyAtoms.product (n + 1) φ) = 1
```

Hypotheses:

- `h1 : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖φ x‖ ^ 2 = 1`

### `PhyslibColdAtoms.ManyAtoms.integrable_share`

```lean
theorem PhyslibColdAtoms.ManyAtoms.integrable_share {d n : ℕ} {V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  {φ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ}
  {Φ : (Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos d) → ℂ}
  (hφ : PhyslibColdAtoms.ManyAtoms.IsWave V φ)
  (h1 : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖φ x‖ ^ 2 = 1)
  (h : PhyslibColdAtoms.ManyAtoms.IsGas V Φ) :
  MeasureTheory.Integrable
    (fun Y => ‖PhyslibColdAtoms.ManyAtoms.overlap φ (PhyslibColdAtoms.ManyAtoms.slice Φ Y)‖ ^ 2)
    MeasureTheory.volume
```

Hypotheses:

- `hφ : PhyslibColdAtoms.ManyAtoms.IsWave V φ`
- `h1 : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖φ x‖ ^ 2 = 1`
- `h : PhyslibColdAtoms.ManyAtoms.IsGas V Φ`

### `PhyslibColdAtoms.ManyAtoms.share_nonneg`

```lean
theorem PhyslibColdAtoms.ManyAtoms.share_nonneg {d n : ℕ} (φ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ)
  (Φ : (Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos d) → ℂ) :
  0 ≤ PhyslibColdAtoms.ManyAtoms.share φ Φ
```

### `PhyslibColdAtoms.ManyAtoms.share_le_one`

```lean
theorem PhyslibColdAtoms.ManyAtoms.share_le_one {d n : ℕ} {V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  {φ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ}
  {Φ : (Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos d) → ℂ}
  (hφ : PhyslibColdAtoms.ManyAtoms.IsWave V φ)
  (h1 : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖φ x‖ ^ 2 = 1)
  (h : PhyslibColdAtoms.ManyAtoms.IsGas V Φ)
  (h2 : ∫ (X : Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos d), ‖Φ X‖ ^ 2 = 1) :
  PhyslibColdAtoms.ManyAtoms.share φ Φ ≤ 1
```

Hypotheses:

- `hφ : PhyslibColdAtoms.ManyAtoms.IsWave V φ`
- `h1 : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖φ x‖ ^ 2 = 1`
- `h : PhyslibColdAtoms.ManyAtoms.IsGas V Φ`
- `h2 : ∫ (X : Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos d), ‖Φ X‖ ^ 2 = 1`

### `PhyslibColdAtoms.ManyAtoms.energy_ge_share`

**Atoms outside `φ` cost energy.** The energy per atom of `N = n + 1` atoms is at least that of the
condensate in `φ`, plus `Δ` for each atom outside, up to `η + w(0)/(2(N - 1))`.

```lean
theorem PhyslibColdAtoms.ManyAtoms.energy_ge_share {d n : ℕ} {V w : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  {φ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ}
  {Φ : (Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos d) → ℂ}
  (hw : PhyslibColdAtoms.ManyAtoms.IsPositiveType w) (hwm : Measurable w) {m : ℝ} (hm : 0 < m)
  (hV : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), 0 ≤ V x)
  (hφ : PhyslibColdAtoms.ManyAtoms.IsOneState V w φ) {Δ η : ℝ}
  (hg : PhyslibColdAtoms.ManyAtoms.HasGap m V w φ Δ η) (h : PhyslibColdAtoms.ManyAtoms.IsGas V Φ)
  (h1 : ∫ (X : Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos d), ‖Φ X‖ ^ 2 = 1) {j : Fin (n + 1)}
  (hj : 0 ≠ j) :
  PhyslibColdAtoms.ManyAtoms.oneBody m V φ + 1 / 2 * PhyslibColdAtoms.ManyAtoms.pairEnergy w φ +
          Δ * (1 - PhyslibColdAtoms.ManyAtoms.share φ Φ) -
        η -
      w 0 / (2 * ↑n) ≤
    PhyslibColdAtoms.ManyAtoms.oneBodyAt m V 0 Φ +
      1 / 2 * ∫ (X : Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos d), w (X 0 - X j) * ‖Φ X‖ ^ 2
```

Hypotheses:

- `hw : PhyslibColdAtoms.ManyAtoms.IsPositiveType w`
- `hwm : Measurable w`
- `hm : 0 < m`
- `hV : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), 0 ≤ V x`
- `hφ : PhyslibColdAtoms.ManyAtoms.IsOneState V w φ`
- `hg : PhyslibColdAtoms.ManyAtoms.HasGap m V w φ Δ η`
- `h : PhyslibColdAtoms.ManyAtoms.IsGas V Φ`
- `h1 : ∫ (X : Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos d), ‖Φ X‖ ^ 2 = 1`
- `hj : 0 ≠ j`

### `PhyslibColdAtoms.ManyAtoms.one_sub_share_le`

**Nearly all atoms are in `φ`**, for every state of `N = n + 1` atoms with an energy per atom at
most `τ` above the lowest: the share outside is at most `(τ + η + w(0)/(2(N - 1)))/Δ`.

```lean
theorem PhyslibColdAtoms.ManyAtoms.one_sub_share_le {d n : ℕ} {V w : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  {φ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ}
  {Φ : (Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos d) → ℂ}
  (hw : PhyslibColdAtoms.ManyAtoms.IsPositiveType w) (hwm : Measurable w) {m : ℝ} (hm : 0 < m)
  (hV : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), 0 ≤ V x)
  (hφ : PhyslibColdAtoms.ManyAtoms.IsOneState V w φ) {Δ η : ℝ} (hΔ : 0 < Δ)
  (hg : PhyslibColdAtoms.ManyAtoms.HasGap m V w φ Δ η) (hn : 0 < n)
  (h : PhyslibColdAtoms.ManyAtoms.IsState V (fun x => w x / (↑(n + 1) - 1)) Φ) {τ : ℝ}
  (hE :
    PhyslibColdAtoms.ManyAtoms.manyEnergy m V (fun x => w x / (↑(n + 1) - 1)) Φ / ↑(n + 1) ≤
      (PhyslibColdAtoms.ManyAtoms.groundEnergy (n + 1) m V fun x => w x / (↑(n + 1) - 1)) /
          ↑(n + 1) +
        τ) :
  1 - PhyslibColdAtoms.ManyAtoms.share φ Φ ≤ (τ + η + w 0 / (2 * ↑n)) / Δ
```

Hypotheses:

- `hw : PhyslibColdAtoms.ManyAtoms.IsPositiveType w`
- `hwm : Measurable w`
- `hm : 0 < m`
- `hV : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), 0 ≤ V x`
- `hφ : PhyslibColdAtoms.ManyAtoms.IsOneState V w φ`
- `hΔ : 0 < Δ`
- `hg : PhyslibColdAtoms.ManyAtoms.HasGap m V w φ Δ η`
- `hn : 0 < n`
- `h : PhyslibColdAtoms.ManyAtoms.IsState V (fun x => w x / (↑(n + 1) - 1)) Φ`
- `hE : PhyslibColdAtoms.ManyAtoms.manyEnergy m V (fun x => w x / (↑(n + 1) - 1)) Φ / ↑(n + 1) ≤ (PhyslibColdAtoms.ManyAtoms.groundEnergy (n + 1) m V fun x => w x / (↑(n + 1) - 1)) / ↑(n + 1) + τ`

## E. The gap from the levels of one atom

### `PhyslibColdAtoms.ManyAtoms.exists_field_minimiser`

**A state close to the lowest Hartree energy is close to the ground state of its own field.**

```lean
theorem PhyslibColdAtoms.ManyAtoms.exists_field_minimiser {d : ℕ}
  {V w : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ} (hw : PhyslibColdAtoms.ManyAtoms.IsPositiveType w)
  (hwm : Measurable w) {m : ℝ} (hm : 0 < m) (hV : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), 0 ≤ V x)
  (hne : ∃ ψ, PhyslibColdAtoms.ManyAtoms.IsOneState V w ψ) {η : ℝ} (hη : 0 < η) :
  ∃ φ,
    PhyslibColdAtoms.ManyAtoms.IsOneState V w φ ∧
      ∀ (ψ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ),
        PhyslibColdAtoms.ManyAtoms.IsOneState V w ψ →
          PhyslibColdAtoms.ManyAtoms.fieldEnergy m V w φ φ ≤
            PhyslibColdAtoms.ManyAtoms.fieldEnergy m V w φ ψ + η
```

Hypotheses:

- `hw : PhyslibColdAtoms.ManyAtoms.IsPositiveType w`
- `hwm : Measurable w`
- `hm : 0 < m`
- `hV : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), 0 ≤ V x`
- `hne : ∃ ψ, PhyslibColdAtoms.ManyAtoms.IsOneState V w ψ`
- `hη : 0 < η`

### `PhyslibColdAtoms.ManyAtoms.exists_hasGap`

**A gap for one atom gives a gap in the mean field.** Let `g` be the ground state of `T + V`, with
every other level at least `q` higher. Then there are states `φ` with a gap `(q - w(0))/2`, up to any
`η > 0`. This says something if `q > w(0)`.

```lean
theorem PhyslibColdAtoms.ManyAtoms.exists_hasGap {d : ℕ} {V w : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  (hw : PhyslibColdAtoms.ManyAtoms.IsPositiveType w) (hwm : Measurable w) {m : ℝ} (hm : 0 < m)
  (hV : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), 0 ≤ V x)
  (hw0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), 0 ≤ w x)
  {g : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ} (hg : PhyslibColdAtoms.ManyAtoms.IsOneState V w g)
  {q : ℝ}
  (hgap :
    ∀ (f : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ),
      PhyslibColdAtoms.ManyAtoms.IsWave V f →
        (PhyslibColdAtoms.ManyAtoms.oneBody m V g *
              ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖f x‖ ^ 2) +
            q *
              ((∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖f x‖ ^ 2) -
                ‖PhyslibColdAtoms.ManyAtoms.overlap g f‖ ^ 2) ≤
          PhyslibColdAtoms.ManyAtoms.oneBody m V f)
  {η : ℝ} (hη : 0 < η) :
  ∃ φ,
    PhyslibColdAtoms.ManyAtoms.IsOneState V w φ ∧
      PhyslibColdAtoms.ManyAtoms.HasGap m V w φ ((q - w 0) / 2) η
```

Hypotheses:

- `hw : PhyslibColdAtoms.ManyAtoms.IsPositiveType w`
- `hwm : Measurable w`
- `hm : 0 < m`
- `hV : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), 0 ≤ V x`
- `hw0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), 0 ≤ w x`
- `hg : PhyslibColdAtoms.ManyAtoms.IsOneState V w g`
- `hgap : ∀ (f : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ), PhyslibColdAtoms.ManyAtoms.IsWave V f → (PhyslibColdAtoms.ManyAtoms.oneBody m V g * ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖f x‖ ^ 2) + q * ((∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖f x‖ ^ 2) - ‖PhyslibColdAtoms.ManyAtoms.overlap g f‖ ^ 2) ≤ PhyslibColdAtoms.ManyAtoms.oneBody m V f`
- `hη : 0 < η`

### `PhyslibColdAtoms.ManyAtoms.exists_condensate`

**Nearly all atoms are in one state.** For every `ε > 0` there is a state `φ`, the same for all
numbers of atoms, such that `φ` holds a share of at least `1 - ε` of the atoms, in every state of
sufficiently many atoms whose energy per atom is sufficiently close to the lowest.

```lean
theorem PhyslibColdAtoms.ManyAtoms.exists_condensate {d : ℕ} {V w : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  (hw : PhyslibColdAtoms.ManyAtoms.IsPositiveType w) (hwm : Measurable w) {m : ℝ} (hm : 0 < m)
  (hV : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), 0 ≤ V x)
  (hw0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), 0 ≤ w x)
  {g : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ} (hg : PhyslibColdAtoms.ManyAtoms.IsOneState V w g)
  {q : ℝ} (hq : w 0 < q)
  (hgap :
    ∀ (f : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ),
      PhyslibColdAtoms.ManyAtoms.IsWave V f →
        (PhyslibColdAtoms.ManyAtoms.oneBody m V g *
              ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖f x‖ ^ 2) +
            q *
              ((∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖f x‖ ^ 2) -
                ‖PhyslibColdAtoms.ManyAtoms.overlap g f‖ ^ 2) ≤
          PhyslibColdAtoms.ManyAtoms.oneBody m V f)
  {ε : ℝ} (hε : 0 < ε) :
  ∃ φ,
    PhyslibColdAtoms.ManyAtoms.IsOneState V w φ ∧
      ∃ τ > 0,
        ∃ N₀,
          ∀ n ≥ N₀,
            ∀ (Φ : (Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos d) → ℂ),
              PhyslibColdAtoms.ManyAtoms.IsState V (fun x => w x / (↑(n + 1) - 1)) Φ →
                PhyslibColdAtoms.ManyAtoms.manyEnergy m V (fun x => w x / (↑(n + 1) - 1)) Φ /
                      ↑(n + 1) ≤
                    (PhyslibColdAtoms.ManyAtoms.groundEnergy (n + 1) m V fun x =>
                          w x / (↑(n + 1) - 1)) /
                        ↑(n + 1) +
                      τ →
                  1 - ε ≤ PhyslibColdAtoms.ManyAtoms.share φ Φ
```

Hypotheses:

- `hw : PhyslibColdAtoms.ManyAtoms.IsPositiveType w`
- `hwm : Measurable w`
- `hm : 0 < m`
- `hV : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), 0 ≤ V x`
- `hw0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), 0 ≤ w x`
- `hg : PhyslibColdAtoms.ManyAtoms.IsOneState V w g`
- `hq : w 0 < q`
- `hgap : ∀ (f : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ), PhyslibColdAtoms.ManyAtoms.IsWave V f → (PhyslibColdAtoms.ManyAtoms.oneBody m V g * ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖f x‖ ^ 2) + q * ((∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖f x‖ ^ 2) - ‖PhyslibColdAtoms.ManyAtoms.overlap g f‖ ^ 2) ≤ PhyslibColdAtoms.ManyAtoms.oneBody m V f`
- `hε : 0 < ε`
