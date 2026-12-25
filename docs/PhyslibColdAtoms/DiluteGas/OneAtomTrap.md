# How far one atom is from the condensate state

Module `PhyslibColdAtoms.DiluteGas.OneAtomTrap`, source [`PhyslibColdAtoms/DiluteGas/OneAtomTrap.lean`](../../../PhyslibColdAtoms/DiluteGas/OneAtomTrap.lean).

## Overview

`φ` is a positive normalised state and `g` the wave of one atom. The part of `g` that is not in the state `φ` is
`∫|g|² - |∫φg|²`. This file bounds it by the size of `g` and `φ` outside of a large cube, and by the slope of `g/φ` in
the cube, weighted with `φ²`. The slope has to be small only outside of a hole of small volume.

## Key results

* `missing_le` : the missing part is at most the distance from any multiple of `φ`.
* `one_atom_le` : **the bound for one atom.**
* `one_atom_stretched_le` : the same in a trap of any size `L`, with the state `φ(x/L)`.

## A. Near a given state

### `PhyslibColdAtoms.DiluteGas.integrable_norm_sq`

```lean
theorem PhyslibColdAtoms.DiluteGas.integrable_norm_sq {g : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℂ}
  (hg : Continuous g) (hc : HasCompactSupport g) :
  MeasureTheory.Integrable (fun x => ‖g x‖ ^ 2) MeasureTheory.volume
```

Hypotheses:

- `hg : Continuous g`
- `hc : HasCompactSupport g`

### `PhyslibColdAtoms.DiluteGas.distance_eq`

The distance of a wave from a multiple of the state `φ`.

```lean
theorem PhyslibColdAtoms.DiluteGas.distance_eq {φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hφ : Continuous φ) (hn2 : MeasureTheory.Integrable (fun x => φ x ^ 2) MeasureTheory.volume)
  (hn : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x ^ 2 = 1)
  {g : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℂ} (hg : Continuous g) (hc : HasCompactSupport g)
  (c : ℂ) :
  ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), ‖g x - φ x • c‖ ^ 2 =
    (∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), ‖g x‖ ^ 2) -
        2 * inner ℝ (∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x • g x) c +
      ‖c‖ ^ 2
```

Hypotheses:

- `hφ : Continuous φ`
- `hn2 : MeasureTheory.Integrable (fun x => φ x ^ 2) MeasureTheory.volume`
- `hn : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x ^ 2 = 1`
- `hg : Continuous g`
- `hc : HasCompactSupport g`

### `PhyslibColdAtoms.DiluteGas.missing_le`

What is missing of a wave from the state `φ` is at most its distance from any multiple of `φ`.

```lean
theorem PhyslibColdAtoms.DiluteGas.missing_le {φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} (hφ : Continuous φ)
  (hn2 : MeasureTheory.Integrable (fun x => φ x ^ 2) MeasureTheory.volume)
  (hn : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x ^ 2 = 1)
  {g : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℂ} (hg : Continuous g) (hc : HasCompactSupport g)
  (c : ℂ) :
  (∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), ‖g x‖ ^ 2) -
      ‖∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x • g x‖ ^ 2 ≤
    ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), ‖g x - φ x • c‖ ^ 2
```

Hypotheses:

- `hφ : Continuous φ`
- `hn2 : MeasureTheory.Integrable (fun x => φ x ^ 2) MeasureTheory.volume`
- `hn : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x ^ 2 = 1`
- `hg : Continuous g`
- `hc : HasCompactSupport g`

### `PhyslibColdAtoms.DiluteGas.part_le`

The part of a wave in the state `φ` is at most the whole wave.

```lean
theorem PhyslibColdAtoms.DiluteGas.part_le {φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} (hφ : Continuous φ)
  (hn2 : MeasureTheory.Integrable (fun x => φ x ^ 2) MeasureTheory.volume)
  (hn : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x ^ 2 = 1)
  {g : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℂ} (hg : Continuous g) (hc : HasCompactSupport g) :
  ‖∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x • g x‖ ^ 2 ≤
    ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), ‖g x‖ ^ 2
```

Hypotheses:

- `hφ : Continuous φ`
- `hn2 : MeasureTheory.Integrable (fun x => φ x ^ 2) MeasureTheory.volume`
- `hn : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x ^ 2 = 1`
- `hg : Continuous g`
- `hc : HasCompactSupport g`

### `PhyslibColdAtoms.DiluteGas.distance_le`

The distance of a wave `g` from `cφ`, from its size outside of a set `K` and its distance inside.

```lean
theorem PhyslibColdAtoms.DiluteGas.distance_le {φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hφ : Continuous φ) (hn2 : MeasureTheory.Integrable (fun x => φ x ^ 2) MeasureTheory.volume)
  (hn : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x ^ 2 = 1)
  {K : Set (PhyslibColdAtoms.ManyAtoms.Pos 3)} (hKm : MeasurableSet K) {τ J : ℝ}
  (hτ : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in Kᶜ, φ x ^ 2 ≤ τ) (hτ2 : τ ≤ 1 / 2)
  {g : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℂ} (hg : Continuous g) (hc : HasCompactSupport g) {c : ℂ}
  (d1 : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in K, ‖g x - φ x • c‖ ^ 2 ≤ J) :
  ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), ‖g x - φ x • c‖ ^ 2 ≤
    ((2 * ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in Kᶜ, ‖g x‖ ^ 2) +
        8 * τ * ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), ‖g x‖ ^ 2) +
      5 * J
```

Hypotheses:

- `hφ : Continuous φ`
- `hn2 : MeasureTheory.Integrable (fun x => φ x ^ 2) MeasureTheory.volume`
- `hn : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x ^ 2 = 1`
- `hKm : MeasurableSet K`
- `hτ : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in Kᶜ, φ x ^ 2 ≤ τ`
- `hτ2 : τ ≤ 1 / 2`
- `hg : Continuous g`
- `hc : HasCompactSupport g`
- `d1 : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in K, ‖g x - φ x • c‖ ^ 2 ≤ J`

### `PhyslibColdAtoms.DiluteGas.hole_in_trap`

A wave `f` in the cube, with the weight `φ²`.

```lean
theorem PhyslibColdAtoms.DiluteGas.hole_in_trap {φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hφ : Continuous φ) {h v B b : ℝ} (hh : 0 < h) {M : ℕ} (hM : 0 < M)
  {s₀ : PhyslibColdAtoms.ManyAtoms.Pos 3} (hb : 0 < b) (hB0 : 0 ≤ B)
  (hbK :
    ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3),
      x + s₀ ∈ PhyslibColdAtoms.DiluteGas.cube (↑M * h) → b ≤ φ x ^ 2)
  {s : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} (hs : Measurable s)
  (h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ s x)
  (h1 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), s x ≤ 1)
  (hv :
    ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in
        {x | x + s₀ ∈ PhyslibColdAtoms.DiluteGas.cube (↑M * h)}, s x ≤
      v)
  {f : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℂ} (hfd : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
  ∃ c,
    B *
        ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in
          {x | x + s₀ ∈ PhyslibColdAtoms.DiluteGas.cube (↑M * h)}, ‖f x - c‖ ^ 2 ≤
      B / b *
        ((6 * (↑M * h) ^ 5 / h ^ 3 *
            ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3),
              (1 - s x) * (φ x ^ 2 * PhyslibColdAtoms.ManyAtoms.gradSq f x)) +
          (6 * (↑M * h) ^ 2 / h ^ 3 * v + h ^ 2 / 2) *
            ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3),
              φ x ^ 2 * PhyslibColdAtoms.ManyAtoms.gradSq f x)
```

Hypotheses:

- `hφ : Continuous φ`
- `hh : 0 < h`
- `hM : 0 < M`
- `hb : 0 < b`
- `hB0 : 0 ≤ B`
- `hbK : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), x + s₀ ∈ PhyslibColdAtoms.DiluteGas.cube (↑M * h) → b ≤ φ x ^ 2`
- `hs : Measurable s`
- `h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ s x`
- `h1 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), s x ≤ 1`
- `hv : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in {x | x + s₀ ∈ PhyslibColdAtoms.DiluteGas.cube (↑M * h)}, s x ≤ v`
- `hfd : ContDiff ℝ 1 f`
- `hfc : HasCompactSupport f`

### `PhyslibColdAtoms.DiluteGas.one_atom_le`

**One atom in a trap.** What is missing of its wave `g` from the state `φ` is small if the wave and `φ` are
small outside of a cube, and if in the cube the slope of `g/φ` is small outside of a hole `s` of small volume.

```lean
theorem PhyslibColdAtoms.DiluteGas.one_atom_le {φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hφ : ContDiff ℝ 1 φ) (hpos : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 < φ x)
  (hn2 : MeasureTheory.Integrable (fun x => φ x ^ 2) MeasureTheory.volume)
  (hn : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x ^ 2 = 1) {h v B b τ : ℝ} (hh : 0 < h) {M : ℕ}
  (hM : 0 < M) {s₀ : PhyslibColdAtoms.ManyAtoms.Pos 3} (hb : 0 < b)
  (hB : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x ^ 2 ≤ B)
  (hbK :
    ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3),
      x + s₀ ∈ PhyslibColdAtoms.DiluteGas.cube (↑M * h) → b ≤ φ x ^ 2)
  (hτ :
    ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in
        {x | x + s₀ ∉ PhyslibColdAtoms.DiluteGas.cube (↑M * h)}, φ x ^ 2 ≤
      τ)
  (hτ2 : τ ≤ 1 / 2) {s : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} (hs : Measurable s)
  (h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ s x)
  (h1 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), s x ≤ 1)
  (hv :
    ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in
        {x | x + s₀ ∈ PhyslibColdAtoms.DiluteGas.cube (↑M * h)}, s x ≤
      v)
  {g : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℂ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
  (∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), ‖g x‖ ^ 2) -
      ‖∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x • g x‖ ^ 2 ≤
    ((2 *
          ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in
            {x | x + s₀ ∉ PhyslibColdAtoms.DiluteGas.cube (↑M * h)}, ‖g x‖ ^ 2) +
        8 * τ * ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), ‖g x‖ ^ 2) +
      5 * (B / b) *
        ((6 * (↑M * h) ^ 5 / h ^ 3 *
            ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3),
              (1 - s x) *
                (φ x ^ 2 * PhyslibColdAtoms.ManyAtoms.gradSq (fun y => (φ y)⁻¹ • g y) x)) +
          (6 * (↑M * h) ^ 2 / h ^ 3 * v + h ^ 2 / 2) *
            ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3),
              φ x ^ 2 * PhyslibColdAtoms.ManyAtoms.gradSq (fun y => (φ y)⁻¹ • g y) x)
```

Hypotheses:

- `hφ : ContDiff ℝ 1 φ`
- `hpos : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 < φ x`
- `hn2 : MeasureTheory.Integrable (fun x => φ x ^ 2) MeasureTheory.volume`
- `hn : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x ^ 2 = 1`
- `hh : 0 < h`
- `hM : 0 < M`
- `hb : 0 < b`
- `hB : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x ^ 2 ≤ B`
- `hbK : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), x + s₀ ∈ PhyslibColdAtoms.DiluteGas.cube (↑M * h) → b ≤ φ x ^ 2`
- `hτ : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in {x | x + s₀ ∉ PhyslibColdAtoms.DiluteGas.cube (↑M * h)}, φ x ^ 2 ≤ τ`
- `hτ2 : τ ≤ 1 / 2`
- `hs : Measurable s`
- `h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ s x`
- `h1 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), s x ≤ 1`
- `hv : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in {x | x + s₀ ∈ PhyslibColdAtoms.DiluteGas.cube (↑M * h)}, s x ≤ v`
- `hg : ContDiff ℝ 1 g`
- `hc : HasCompactSupport g`

## B. A trap of any size

### `PhyslibColdAtoms.DiluteGas.gradSq_comp_scale`

```lean
theorem PhyslibColdAtoms.DiluteGas.gradSq_comp_scale {f : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℂ}
  (hf : Differentiable ℝ f) (L : ℝ) (x : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.ManyAtoms.gradSq (fun y => f (L • y)) x =
    L ^ 2 * PhyslibColdAtoms.ManyAtoms.gradSq f (L • x)
```

Hypotheses:

- `hf : Differentiable ℝ f`

### `PhyslibColdAtoms.DiluteGas.setIntegral_stretch`

```lean
theorem PhyslibColdAtoms.DiluteGas.setIntegral_stretch {L : ℝ} (hL : 0 < L)
  {P : Set (PhyslibColdAtoms.ManyAtoms.Pos 3)} (hP : MeasurableSet P)
  (G : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ) :
  ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in {x | L⁻¹ • x ∈ P}, G (L⁻¹ • x) =
    L ^ 3 * ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in P, G x
```

Hypotheses:

- `hL : 0 < L`
- `hP : MeasurableSet P`

### `PhyslibColdAtoms.DiluteGas.one_atom_stretched_le`

**One atom in a trap of the size `L`**, with the state `φ(x/L)`.

```lean
theorem PhyslibColdAtoms.DiluteGas.one_atom_stretched_le {φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hφ : ContDiff ℝ 1 φ) (hpos : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 < φ x)
  (hn2 : MeasureTheory.Integrable (fun x => φ x ^ 2) MeasureTheory.volume)
  (hn : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x ^ 2 = 1) {h v B b τ : ℝ} (hh : 0 < h) {M : ℕ}
  (hM : 0 < M) {s₀ : PhyslibColdAtoms.ManyAtoms.Pos 3} (hb : 0 < b)
  (hB : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x ^ 2 ≤ B)
  (hbK :
    ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3),
      x + s₀ ∈ PhyslibColdAtoms.DiluteGas.cube (↑M * h) → b ≤ φ x ^ 2)
  (hτ :
    ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in
        {x | x + s₀ ∉ PhyslibColdAtoms.DiluteGas.cube (↑M * h)}, φ x ^ 2 ≤
      τ)
  (hτ2 : τ ≤ 1 / 2) {L : ℝ} (hL : 0 < L) {s : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hs : Measurable s) (h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ s x)
  (h1 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), s x ≤ 1)
  (hv :
    ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in
        {x | L⁻¹ • x + s₀ ∈ PhyslibColdAtoms.DiluteGas.cube (↑M * h)}, s x ≤
      L ^ 3 * v)
  {g : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℂ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
  (∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), ‖g x‖ ^ 2) -
      (L ^ 3)⁻¹ * ‖∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ (L⁻¹ • x) • g x‖ ^ 2 ≤
    ((2 *
          ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in
            {x | L⁻¹ • x + s₀ ∉ PhyslibColdAtoms.DiluteGas.cube (↑M * h)}, ‖g x‖ ^ 2) +
        8 * τ * ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), ‖g x‖ ^ 2) +
      5 * (B / b) *
        (L ^ 2 *
          ((6 * (↑M * h) ^ 5 / h ^ 3 *
              ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3),
                (1 - s x) *
                  (φ (L⁻¹ • x) ^ 2 *
                    PhyslibColdAtoms.ManyAtoms.gradSq (fun y => (φ (L⁻¹ • y))⁻¹ • g y) x)) +
            (6 * (↑M * h) ^ 2 / h ^ 3 * v + h ^ 2 / 2) *
              ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3),
                φ (L⁻¹ • x) ^ 2 *
                  PhyslibColdAtoms.ManyAtoms.gradSq (fun y => (φ (L⁻¹ • y))⁻¹ • g y) x))
```

Hypotheses:

- `hφ : ContDiff ℝ 1 φ`
- `hpos : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 < φ x`
- `hn2 : MeasureTheory.Integrable (fun x => φ x ^ 2) MeasureTheory.volume`
- `hn : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x ^ 2 = 1`
- `hh : 0 < h`
- `hM : 0 < M`
- `hb : 0 < b`
- `hB : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x ^ 2 ≤ B`
- `hbK : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), x + s₀ ∈ PhyslibColdAtoms.DiluteGas.cube (↑M * h) → b ≤ φ x ^ 2`
- `hτ : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in {x | x + s₀ ∉ PhyslibColdAtoms.DiluteGas.cube (↑M * h)}, φ x ^ 2 ≤ τ`
- `hτ2 : τ ≤ 1 / 2`
- `hL : 0 < L`
- `hs : Measurable s`
- `h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ s x`
- `h1 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), s x ≤ 1`
- `hv : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in {x | L⁻¹ • x + s₀ ∈ PhyslibColdAtoms.DiluteGas.cube (↑M * h)}, s x ≤ L ^ 3 * v`
- `hg : ContDiff ℝ 1 g`
- `hc : HasCompactSupport g`
