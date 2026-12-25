# The number of atoms in a state

Module `PhyslibColdAtoms.DiluteGas.Occupation`, source [`PhyslibColdAtoms/DiluteGas/Occupation.lean`](../../../PhyslibColdAtoms/DiluteGas/Occupation.lean).

## Overview

For a wave `Ψ` of `n + 1` atoms, the mean number of atoms in the state `φ` is `⟨φ|γ|φ⟩`, where `γ` is the density matrix
of one atom. This file defines it and bounds the number of atoms outside of the condensate by three parts: the atoms
far out in the trap, the kinetic energy relative to the condensate of the atoms that are farther than `R` from all others,
and a small multiple of all of that kinetic energy.

## Idea

Fix all atoms but one. The wave of that atom is bounded by `one_atom_stretched_le`, with the balls of radius `R` about
the others as the hole. Then integrate over the others and add up.

## Key results

* `occupation` : the mean number of atoms in a state.
* `integral_insert` : an integral over all atoms, one of them first.
* `outside_le` : **the number of atoms outside of the condensate.**

## A. The number of atoms in a state

### `PhyslibColdAtoms.DiluteGas.occupation`

**The mean number of atoms in the state `φ`** when `n + 1` atoms have the wave `Ψ`:
`⟨φ|γ|φ⟩ = ∑ᵢ ∫ |∫ φ̄(x) Ψ(…, x, …) dx|²`, with `x` in place `i` and the integral over all other atoms outside.
Here `γ` is the density matrix of one atom, with the trace `n + 1`.

```lean
def PhyslibColdAtoms.DiluteGas.occupation {n : ℕ} (φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℂ)
  (Ψ : (Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ) : ℝ
```

Definition:

```lean
noncomputable def occupation (φ : Pos 3 → ℂ) (Ψ : (Fin (n + 1) → Pos 3) → ℂ) : ℝ :=
  ∑ i : Fin (n + 1), ∫ Y : Fin n → Pos 3, ‖∫ x, starRingEnd ℂ (φ x) * Ψ (i.insertNth x Y)‖ ^ 2
```

### `PhyslibColdAtoms.DiluteGas.largeState`

The state `φ` in a trap that is larger by the factor `L`: `L^(-3/2) φ(x/L)`.

```lean
def PhyslibColdAtoms.DiluteGas.largeState (φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ) (L : ℝ)
  (x : PhyslibColdAtoms.ManyAtoms.Pos 3) : ℝ
```

Definition:

```lean
noncomputable def largeState (φ : Pos 3 → ℝ) (L : ℝ) (x : Pos 3) : ℝ := (√(L ^ 3))⁻¹ * φ (L⁻¹ • x)
```

### `PhyslibColdAtoms.DiluteGas.largeState_sq`

```lean
theorem PhyslibColdAtoms.DiluteGas.largeState_sq {L : ℝ} (hL : 0 < L)
  (φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ) (x : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.DiluteGas.largeState φ L x ^ 2 = (L ^ 3)⁻¹ * φ (L⁻¹ • x) ^ 2
```

Hypotheses:

- `hL : 0 < L`

### `PhyslibColdAtoms.DiluteGas.integral_largeState`

```lean
theorem PhyslibColdAtoms.DiluteGas.integral_largeState {L : ℝ} (hL : 0 < L)
  {φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hn : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x ^ 2 = 1) :
  ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), PhyslibColdAtoms.DiluteGas.largeState φ L x ^ 2 = 1
```

Hypotheses:

- `hL : 0 < L`
- `hn : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x ^ 2 = 1`

### `PhyslibColdAtoms.DiluteGas.integral_insert`

An integral over all atoms, with atom `i` first.

```lean
theorem PhyslibColdAtoms.DiluteGas.integral_insert {n : ℕ} (i : Fin (n + 1))
  {G : (Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℝ}
  (hG : MeasureTheory.Integrable G MeasureTheory.volume) :
  MeasureTheory.Integrable (fun Y => ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), G (i.insertNth x Y))
      MeasureTheory.volume ∧
    ∫ (Y : Fin n → PhyslibColdAtoms.ManyAtoms.Pos 3) (x : PhyslibColdAtoms.ManyAtoms.Pos 3),
        G (i.insertNth x Y) =
      ∫ (X : Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos 3), G X
```

Hypotheses:

- `hG : MeasureTheory.Integrable G MeasureTheory.volume`

## B. The weight of the other atoms

### `PhyslibColdAtoms.DiluteGas.contDiff_insert`

```lean
theorem PhyslibColdAtoms.DiluteGas.contDiff_insert {n : ℕ} (i : Fin (n + 1))
  (Y : Fin n → PhyslibColdAtoms.ManyAtoms.Pos 3) : ContDiff ℝ 1 fun y => i.insertNth y Y
```

### `PhyslibColdAtoms.DiluteGas.allIn_insert`

```lean
theorem PhyslibColdAtoms.DiluteGas.allIn_insert {n : ℕ} (Φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ)
  (i : Fin (n + 1)) (x : PhyslibColdAtoms.ManyAtoms.Pos 3)
  (Y : Fin n → PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.DiluteGas.allIn Φ (i.insertNth x Y) = Φ x * ∏ j, Φ (Y j)
```

### `PhyslibColdAtoms.DiluteGas.gradSq_real_smul`

```lean
theorem PhyslibColdAtoms.DiluteGas.gradSq_real_smul {f : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℂ}
  {x : PhyslibColdAtoms.ManyAtoms.Pos 3} (hf : DifferentiableAt ℝ f x) (r : ℝ) :
  PhyslibColdAtoms.ManyAtoms.gradSq (fun y => r • f y) x =
    r ^ 2 * PhyslibColdAtoms.ManyAtoms.gradSq f x
```

Hypotheses:

- `hf : DifferentiableAt ℝ f x`

### `PhyslibColdAtoms.DiluteGas.allIn_mul_gradAt_insert`

The kinetic energy of atom `i` relative to the condensate does not see the weight of the others.

```lean
theorem PhyslibColdAtoms.DiluteGas.allIn_mul_gradAt_insert {n : ℕ}
  {Φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} (hΦ : ContDiff ℝ 1 Φ)
  (h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 < Φ x)
  {Ψ : (Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ} (hΨ : ContDiff ℝ 1 Ψ) (i : Fin (n + 1))
  (x : PhyslibColdAtoms.ManyAtoms.Pos 3) (Y : Fin n → PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.DiluteGas.allIn Φ (i.insertNth x Y) ^ 2 *
      PhyslibColdAtoms.DiluteGas.gradAt i (PhyslibColdAtoms.DiluteGas.quot Φ Ψ) (i.insertNth x Y) =
    Φ x ^ 2 * PhyslibColdAtoms.ManyAtoms.gradSq (fun y => (Φ y)⁻¹ • Ψ (i.insertNth y Y)) x
```

Hypotheses:

- `hΦ : ContDiff ℝ 1 Φ`
- `h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 < Φ x`
- `hΨ : ContDiff ℝ 1 Ψ`

## C. The volume of small balls

### `PhyslibColdAtoms.DiluteGas.integral_ball_le`

```lean
theorem PhyslibColdAtoms.DiluteGas.integral_ball_le {R : ℝ} (hR : 0 ≤ R)
  (y : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  MeasureTheory.Integrable ({x | PhyslibColdAtoms.DiluteGas.eucl (x - y) < R}.indicator fun x => 1)
      MeasureTheory.volume ∧
    ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3),
        {x | PhyslibColdAtoms.DiluteGas.eucl (x - y) < R}.indicator (fun x => 1) x ≤
      (2 * R) ^ 3
```

Hypotheses:

- `hR : 0 ≤ R`

### `PhyslibColdAtoms.DiluteGas.integral_share_le`

The balls about the other atoms have a volume of at most `n (2R)³`.

```lean
theorem PhyslibColdAtoms.DiluteGas.integral_share_le {n : ℕ} {R : ℝ} (hR : 0 ≤ R) (J : Finset (Fin (n + 1)))
  (X : Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos 3)
  (P : Set (PhyslibColdAtoms.ManyAtoms.Pos 3)) :
  ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in P, PhyslibColdAtoms.DiluteGas.share 1 R J X x ≤
    ↑J.card * (2 * R) ^ 3
```

Hypotheses:

- `hR : 0 ≤ R`

## D. Atoms outside of the state

### `PhyslibColdAtoms.DiluteGas.share_congr`

```lean
theorem PhyslibColdAtoms.DiluteGas.share_congr.{u_1} (d R : ℝ) {ι : Type u_1} {J : Finset ι}
  {y z : ι → PhyslibColdAtoms.ManyAtoms.Pos 3} (h : ∀ j ∈ J, y j = z j)
  (x : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.DiluteGas.share d R J y x = PhyslibColdAtoms.DiluteGas.share d R J z x
```

Hypotheses:

- `h : ∀ j ∈ J, y j = z j`

### `PhyslibColdAtoms.DiluteGas.measurable_share`

```lean
theorem PhyslibColdAtoms.DiluteGas.measurable_share.{u_1} (d R : ℝ) {ι : Type u_1} (J : Finset ι)
  (y : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) : Measurable (PhyslibColdAtoms.DiluteGas.share d R J y)
```

### `PhyslibColdAtoms.DiluteGas.compactSupport_insert`

```lean
theorem PhyslibColdAtoms.DiluteGas.compactSupport_insert {n : ℕ}
  {Ψ : (Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ} (hc : HasCompactSupport Ψ)
  (i : Fin (n + 1)) (Y : Fin n → PhyslibColdAtoms.ManyAtoms.Pos 3) :
  HasCompactSupport fun x => Ψ (i.insertNth x Y)
```

Hypotheses:

- `hc : HasCompactSupport Ψ`

### `PhyslibColdAtoms.DiluteGas.integrable_part`

The number of atoms in a state, for one place `i`, as an integrable function of the other atoms.

```lean
theorem PhyslibColdAtoms.DiluteGas.integrable_part {n : ℕ} {χ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hχ : Continuous χ) (hn2 : MeasureTheory.Integrable (fun x => χ x ^ 2) MeasureTheory.volume)
  (hn : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), χ x ^ 2 = 1)
  {Ψ : (Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ} (hΨ : ContDiff ℝ 1 Ψ)
  (hc : HasCompactSupport Ψ) (i : Fin (n + 1)) :
  MeasureTheory.Integrable
    (fun Y => ‖∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), χ x • Ψ (i.insertNth x Y)‖ ^ 2)
    MeasureTheory.volume
```

Hypotheses:

- `hχ : Continuous χ`
- `hn2 : MeasureTheory.Integrable (fun x => χ x ^ 2) MeasureTheory.volume`
- `hn : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), χ x ^ 2 = 1`
- `hΨ : ContDiff ℝ 1 Ψ`
- `hc : HasCompactSupport Ψ`

### `PhyslibColdAtoms.DiluteGas.integral_comb`

```lean
theorem PhyslibColdAtoms.DiluteGas.integral_comb.{u_1} {α : Type u_1} [MeasurableSpace α]
  {μ : MeasureTheory.Measure α} {f₁ f₂ f₃ f₄ : α → ℝ} (h1 : MeasureTheory.Integrable f₁ μ)
  (h2 : MeasureTheory.Integrable f₂ μ) (h3 : MeasureTheory.Integrable f₃ μ)
  (h4 : MeasureTheory.Integrable f₄ μ) (a c l p q : ℝ) :
  MeasureTheory.Integrable (fun y => 2 * f₂ y + a * f₁ y + c * (l * (p * f₃ y + q * f₄ y))) μ ∧
    ∫ (y : α), 2 * f₂ y + a * f₁ y + c * (l * (p * f₃ y + q * f₄ y)) ∂μ =
      2 * ∫ (y : α), f₂ y ∂μ + a * ∫ (y : α), f₁ y ∂μ +
        c * (l * (p * ∫ (y : α), f₃ y ∂μ + q * ∫ (y : α), f₄ y ∂μ))
```

Hypotheses:

- `h1 : MeasureTheory.Integrable f₁ μ`
- `h2 : MeasureTheory.Integrable f₂ μ`
- `h3 : MeasureTheory.Integrable f₃ μ`
- `h4 : MeasureTheory.Integrable f₄ μ`

### `PhyslibColdAtoms.DiluteGas.place_le`

**The atoms outside of the condensate**, for the atom in place `i`.

```lean
theorem PhyslibColdAtoms.DiluteGas.place_le {n : ℕ} {φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hφ : ContDiff ℝ 2 φ) (hpos : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 < φ x)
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
  (hτ2 : τ ≤ 1 / 2) {L R : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (hRv : ↑n * (2 * R) ^ 3 ≤ L ^ 3 * v)
  {Ψ : (Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ} (hΨ : ContDiff ℝ 1 Ψ)
  (hc : HasCompactSupport Ψ) (i : Fin (n + 1))
  {G : (Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℝ}
  (hG :
    G = fun X =>
      PhyslibColdAtoms.DiluteGas.allIn (fun x => φ (L⁻¹ • x)) X ^ 2 *
        PhyslibColdAtoms.DiluteGas.gradAt i
          (PhyslibColdAtoms.DiluteGas.quot (fun x => φ (L⁻¹ • x)) Ψ) X) :
  (∫ (X : Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos 3), ‖Ψ X‖ ^ 2) -
      ∫ (Y : Fin n → PhyslibColdAtoms.ManyAtoms.Pos 3),
        ‖∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3),
              PhyslibColdAtoms.DiluteGas.largeState φ L x • Ψ (i.insertNth x Y)‖ ^
          2 ≤
    ((2 *
          ∫ (X : Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos 3),
            {X | L⁻¹ • X i + s₀ ∉ PhyslibColdAtoms.DiluteGas.cube (↑M * h)}.indicator
              (fun X => ‖Ψ X‖ ^ 2) X) +
        8 * τ * ∫ (X : Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos 3), ‖Ψ X‖ ^ 2) +
      5 * (B / b) *
        (L ^ 2 *
          ((6 * (↑M * h) ^ 5 / h ^ 3 *
              ∫ (X : Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos 3),
                (1 - PhyslibColdAtoms.DiluteGas.share 1 R (Finset.univ.erase i) X (X i)) * G X) +
            (6 * (↑M * h) ^ 2 / h ^ 3 * v + h ^ 2 / 2) *
              ∫ (X : Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos 3), G X))
```

Hypotheses:

- `hφ : ContDiff ℝ 2 φ`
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
- `hR : 0 ≤ R`
- `hRv : ↑n * (2 * R) ^ 3 ≤ L ^ 3 * v`
- `hΨ : ContDiff ℝ 1 Ψ`
- `hc : HasCompactSupport Ψ`
- `hG : G = fun X => PhyslibColdAtoms.DiluteGas.allIn (fun x => φ (L⁻¹ • x)) X ^ 2 * PhyslibColdAtoms.DiluteGas.gradAt i (PhyslibColdAtoms.DiluteGas.quot (fun x => φ (L⁻¹ • x)) Ψ) X`

### `PhyslibColdAtoms.DiluteGas.outside_le`

**The atoms outside of the condensate**: all atoms.

```lean
theorem PhyslibColdAtoms.DiluteGas.outside_le {n : ℕ} {φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hφ : ContDiff ℝ 2 φ) (hpos : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 < φ x)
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
  (hτ2 : τ ≤ 1 / 2) {L R : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (hRv : ↑n * (2 * R) ^ 3 ≤ L ^ 3 * v)
  {Ψ : (Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ} (hΨ : ContDiff ℝ 1 Ψ)
  (hc : HasCompactSupport Ψ) :
  ((↑n + 1) * ∫ (X : Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos 3), ‖Ψ X‖ ^ 2) -
      PhyslibColdAtoms.DiluteGas.occupation
        (fun x => ↑(PhyslibColdAtoms.DiluteGas.largeState φ L x)) Ψ ≤
    (2 *
          ∑ i,
            ∫ (X : Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos 3),
              {X | L⁻¹ • X i + s₀ ∉ PhyslibColdAtoms.DiluteGas.cube (↑M * h)}.indicator
                (fun X => ‖Ψ X‖ ^ 2) X) +
        8 * τ * ((↑n + 1) * ∫ (X : Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos 3), ‖Ψ X‖ ^ 2) +
      5 * (B / b) *
        (L ^ 2 *
          ((6 * (↑M * h) ^ 5 / h ^ 3 *
              ∫ (X : Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos 3),
                PhyslibColdAtoms.DiluteGas.allIn (fun x => φ (L⁻¹ • x)) X ^ 2 *
                  PhyslibColdAtoms.DiluteGas.farDensity R
                    (PhyslibColdAtoms.DiluteGas.quot (fun x => φ (L⁻¹ • x)) Ψ) X) +
            (6 * (↑M * h) ^ 2 / h ^ 3 * v + h ^ 2 / 2) *
              ∫ (X : Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos 3),
                PhyslibColdAtoms.DiluteGas.allIn (fun x => φ (L⁻¹ • x)) X ^ 2 *
                  ∑ i,
                    PhyslibColdAtoms.DiluteGas.gradAt i
                      (PhyslibColdAtoms.DiluteGas.quot (fun x => φ (L⁻¹ • x)) Ψ) X))
```

Hypotheses:

- `hφ : ContDiff ℝ 2 φ`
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
- `hR : 0 ≤ R`
- `hRv : ↑n * (2 * R) ^ 3 ≤ L ^ 3 * v`
- `hΨ : ContDiff ℝ 1 Ψ`
- `hc : HasCompactSupport Ψ`
