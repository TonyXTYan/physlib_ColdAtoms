# The pair Hamiltonian of a condensate, from the many-atom Hamiltonian

Module `PhyslibColdAtoms.Condensate.PairHamiltonian`, source [`PhyslibColdAtoms/Condensate/PairHamiltonian.lean`](../../../PhyslibColdAtoms/Condensate/PairHamiltonian.lean).

## Overview

Atoms in a box of volume `Ω` that touch with strength `g` have the Hamiltonian

  `H = ∑ₖ εₖ aₖ†aₖ + (g/2Ω) ∑_{k₁+k₂=k₃+k₄} a₁†a₂†a₃a₄`,

here for finitely many momenta. Bogoliubov replaces the operator `a₀` of the condensate by the number
`√(nΩ)` and drops what is of third and fourth order in the others. This file splits that recipe into
an exact step and an approximation, and bounds the approximation.

* **Exact.** Write `a₀ = c₀ + √(nΩ)` and `aₖ = cₖ` otherwise. The `c`'s are again bosonic operators,
  and nothing has been neglected. Measured from the chemical potential `μ = gn`, the terms of first
  order cancel, and `H - μN = -gn²Ω/2 + H₂ + g √(n/Ω) H₃ + (g/2Ω) H₄`, with `H₂`, `H₃`, `H₄` of
  second, third and fourth order in the `c`'s and free of `Ω`.
* **Approximation.** Keep `H₂`. On a fixed state the error is at most
  `g √(n/Ω) ‖H₃v‖ + (g/2Ω) ‖H₄v‖`, so it vanishes as `Ω → ∞` at fixed density.

`H₂` is a sum over pairs `k, -k` of the Hamiltonian that `Bogoliubov.diagonalise` starts from, plus
the condensate mode by itself.

## Key results

* `contact_element` : the interaction strength `g/2Ω` and the conservation of momentum, from the overlap
  of four plane waves.
* `displace` : shifting one mode by a number keeps the commutation relations.
* `hamiltonian_displace` : the exact expansion above.
* `error_le`, `tendsto_error` : the bound on the dropped terms, and its limit.
* `quadratic_eq` : `H₂` is the condensate mode plus one pair Hamiltonian for each `±k`.
* `quadratic_diagonal` : so `H₂` is a sum of independent oscillators of energy `√(ε(ε + 2gn))`.

## What is assumed

Finitely many momenta, a contact interaction, and the many-atom Hamiltonian in the form above. "A
fixed state" means fixed relative to the `c`'s: their vacuum is the coherent state `a₀v = √(nΩ)v`
(`displace_vacuum`), and the states covered are finitely many excitations on top of it. The bound
depends on the state and on the set of momenta. That the true ground state is of this kind is not
proved.

## A. Shifting the condensate mode by a number

### `PhyslibColdAtoms.PairHamiltonian.shift`

The number `x` in place `z`, zero in the other modes.

```lean
def PhyslibColdAtoms.PairHamiltonian.shift.{u_1} {V : Type u_1} [AddCommGroup V] [Module ℂ V] {d : ℕ}
  (z : Fin d) (x : ℝ) (i : Fin d) : Module.End ℂ V
```

Definition:

```lean
noncomputable def shift (z : Fin d) (x : ℝ) (i : Fin d) : Module.End ℂ V :=
  if i = z then x • (1 : Module.End ℂ V) else 0
```

### `PhyslibColdAtoms.PairHamiltonian.shift_comm`

```lean
theorem PhyslibColdAtoms.PairHamiltonian.shift_comm.{u_1} {V : Type u_1} [AddCommGroup V] [Module ℂ V]
  {d : ℕ} (z : Fin d) (x : ℝ) (i : Fin d) (y : Module.End ℂ V) :
  PhyslibColdAtoms.PairHamiltonian.shift z x i * y =
    y * PhyslibColdAtoms.PairHamiltonian.shift z x i
```

### `PhyslibColdAtoms.PairHamiltonian.a_mul_ac`

The commutation relations with products written out.

```lean
theorem PhyslibColdAtoms.PairHamiltonian.a_mul_ac.{u_1} {V : Type u_1} [AddCommGroup V] [Module ℂ V] {d : ℕ}
  (L : LadderSystem ℂ V d) (i j : Fin d) : L.a i * L.ac j - L.ac j * L.a i = if i = j then 1 else 0
```

### `PhyslibColdAtoms.PairHamiltonian.a_mul_a`

```lean
theorem PhyslibColdAtoms.PairHamiltonian.a_mul_a.{u_1} {V : Type u_1} [AddCommGroup V] [Module ℂ V] {d : ℕ}
  (L : LadderSystem ℂ V d) (i j : Fin d) : L.a i * L.a j = L.a j * L.a i
```

### `PhyslibColdAtoms.PairHamiltonian.ac_mul_ac`

```lean
theorem PhyslibColdAtoms.PairHamiltonian.ac_mul_ac.{u_1} {V : Type u_1} [AddCommGroup V] [Module ℂ V]
  {d : ℕ} (L : LadderSystem ℂ V d) (i j : Fin d) : L.ac i * L.ac j = L.ac j * L.ac i
```

### `PhyslibColdAtoms.PairHamiltonian.displace`

`a_z = c_z + x`, all other modes unchanged. The commutation relations stay the same, so this is
an exact change of variables.

```lean
def PhyslibColdAtoms.PairHamiltonian.displace.{u_1} {V : Type u_1} [AddCommGroup V] [Module ℂ V] {d : ℕ}
  (L : LadderSystem ℂ V d) (z : Fin d) (x : ℝ) : LadderSystem ℂ V d
```

Definition:

```lean
noncomputable def displace (z : Fin d) (x : ℝ) : LadderSystem ℂ V d where
  a i := L.a i + shift z x i
  ac i := L.ac i + shift z x i
  comm_a_ac i j := by
    rw [← L.comm_a_ac i j, Ring.lie_def, Ring.lie_def]
    simp only [add_mul, mul_add]
    rw [shift_comm z x i (L.ac j), shift_comm z x j (L.a i), shift_comm z x i (shift z x j)]
    abel
  comm_a_a i j := by
    rw [← L.comm_a_a i j, Ring.lie_def, Ring.lie_def]
    simp only [add_mul, mul_add]
    rw [shift_comm z x i (L.a j), shift_comm z x j (L.a i), shift_comm z x i (shift z x j)]
    abel
  comm_ac_ac i j := by
    rw [← L.comm_ac_ac i j, Ring.lie_def, Ring.lie_def]
    simp only [add_mul, mul_add]
    rw [shift_comm z x i (L.ac j), shift_comm z x j (L.ac i), shift_comm z x i (shift z x j)]
    abel
```

### `PhyslibColdAtoms.PairHamiltonian.displace_a`

```lean
theorem PhyslibColdAtoms.PairHamiltonian.displace_a.{u_1} {V : Type u_1} [AddCommGroup V] [Module ℂ V]
  {d : ℕ} (L : LadderSystem ℂ V d) (z : Fin d) (x : ℝ) :
  (PhyslibColdAtoms.PairHamiltonian.displace L z x).a =
    L.a + PhyslibColdAtoms.PairHamiltonian.shift z x
```

### `PhyslibColdAtoms.PairHamiltonian.displace_ac`

```lean
theorem PhyslibColdAtoms.PairHamiltonian.displace_ac.{u_1} {V : Type u_1} [AddCommGroup V] [Module ℂ V]
  {d : ℕ} (L : LadderSystem ℂ V d) (z : Fin d) (x : ℝ) :
  (PhyslibColdAtoms.PairHamiltonian.displace L z x).ac =
    L.ac + PhyslibColdAtoms.PairHamiltonian.shift z x
```

### `PhyslibColdAtoms.PairHamiltonian.displace_vacuum`

The vacuum of the `c`'s is the coherent state of the condensate mode: `a_z v = x v`, and no atoms
elsewhere.

```lean
theorem PhyslibColdAtoms.PairHamiltonian.displace_vacuum.{u_1} {V : Type u_1} [AddCommGroup V] [Module ℂ V]
  {d : ℕ} (L : LadderSystem ℂ V d) (z : Fin d) (x : ℝ) {v : V} (hv : ∀ (i : Fin d), (L.a i) v = 0)
  (i : Fin d) :
  ((PhyslibColdAtoms.PairHamiltonian.displace L z x).a i) v = if i = z then x • v else 0
```

Hypotheses:

- `hv : ∀ (i : Fin d), (L.a i) v = 0`

## B. The many-atom Hamiltonian

### `PhyslibColdAtoms.PairHamiltonian.instMeasureSpaceUnitAddCircle_physlibColdAtoms`

The measure on `ℝ / ℤ` with total volume 1, as in `Mathlib.Analysis.Fourier.AddCircleMulti`.

```lean
def PhyslibColdAtoms.PairHamiltonian.instMeasureSpaceUnitAddCircle_physlibColdAtoms :
  MeasureTheory.MeasureSpace UnitAddCircle
```

Definition:

```lean
noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
```

### `PhyslibColdAtoms.PairHamiltonian.planeWave`

The plane wave `Ω^{-1/2} e^{2πi k·x}` in a periodic box of volume `Ω`, with positions `x` in units
of the sides of the box.

```lean
def PhyslibColdAtoms.PairHamiltonian.planeWave.{u_2} {ι : Type u_2} [Fintype ι] (Ω : ℝ) (k : ι → ℤ)
  (x : UnitAddTorus ι) : ℂ
```

Definition:

```lean
noncomputable def planeWave (Ω : ℝ) (k : ι → ℤ) (x : UnitAddTorus ι) : ℂ := (√Ω : ℂ)⁻¹ * mFourier k x
```

### `PhyslibColdAtoms.PairHamiltonian.contact_element`

**Where `(g/2Ω) δ` comes from.** The contact interaction between plane waves,
`∫ φ₁*φ₂*φ₃φ₄ = δ/Ω` over the box: momentum is conserved, and every allowed collision has the same
strength. The factor `Ω` in front turns the integral over the unit box into one over the box.

```lean
theorem PhyslibColdAtoms.PairHamiltonian.contact_element.{u_2} {ι : Type u_2} [Fintype ι] [DecidableEq ι]
  {Ω : ℝ} (hΩ : 0 < Ω) (k₁ k₂ k₃ k₄ : ι → ℤ) :
  ↑Ω *
      ∫ (x : UnitAddTorus ι),
        (starRingEnd ℂ) (PhyslibColdAtoms.PairHamiltonian.planeWave Ω k₁ x) *
            (starRingEnd ℂ) (PhyslibColdAtoms.PairHamiltonian.planeWave Ω k₂ x) *
          (PhyslibColdAtoms.PairHamiltonian.planeWave Ω k₃ x *
            PhyslibColdAtoms.PairHamiltonian.planeWave Ω k₄ x) =
    if k₁ + k₂ = k₃ + k₄ then (↑Ω)⁻¹ else 0
```

Hypotheses:

- `hΩ : 0 < Ω`

### `PhyslibColdAtoms.PairHamiltonian.Momenta`

Finitely many momenta in an additive group `G`, among them zero, and with each its opposite.

```lean
structure PhyslibColdAtoms.PairHamiltonian.Momenta.{u_2} (G : Type u_2) [AddCommGroup G] (d : ℕ) : Type u_2
```

Definition:

```lean
structure Momenta (G : Type*) [AddCommGroup G] (d : ℕ) where
  /-- Momentum of mode `i`. -/
  p : Fin d → G
  injective : Function.Injective p
  /-- The mode at rest. -/
  zero : Fin d
  p_zero : p zero = 0
  /-- The mode with the opposite momentum. -/
  neg : Fin d → Fin d
  p_neg : ∀ i, p (neg i) = -p i
```

### `PhyslibColdAtoms.PairHamiltonian.Momenta.neg_neg`

```lean
theorem PhyslibColdAtoms.PairHamiltonian.Momenta.neg_neg.{u_2} {d : ℕ} {G : Type u_2} [AddCommGroup G]
  {P : PhyslibColdAtoms.PairHamiltonian.Momenta G d} (i : Fin d) : P.neg (P.neg i) = i
```

### `PhyslibColdAtoms.PairHamiltonian.Momenta.neg_zero`

```lean
theorem PhyslibColdAtoms.PairHamiltonian.Momenta.neg_zero.{u_2} {d : ℕ} {G : Type u_2} [AddCommGroup G]
  {P : PhyslibColdAtoms.PairHamiltonian.Momenta G d} : P.neg P.zero = P.zero
```

### `PhyslibColdAtoms.PairHamiltonian.Momenta.add_eq_zero_iff`

```lean
theorem PhyslibColdAtoms.PairHamiltonian.Momenta.add_eq_zero_iff.{u_2} {d : ℕ} {G : Type u_2}
  [AddCommGroup G] {P : PhyslibColdAtoms.PairHamiltonian.Momenta G d} (i j : Fin d) :
  P.p i + P.p j = 0 ↔ j = P.neg i
```

### `PhyslibColdAtoms.PairHamiltonian.four`

`∑ f₁(k₁) f₂(k₂) f₃(k₃) f₄(k₄)` over `k₁ + k₂ = k₃ + k₄`.

```lean
def PhyslibColdAtoms.PairHamiltonian.four.{u_1, u_2} {V : Type u_1} [AddCommGroup V] [Module ℂ V]
  {d : ℕ} {G : Type u_2} [AddCommGroup G] [DecidableEq G]
  (P : PhyslibColdAtoms.PairHamiltonian.Momenta G d) (f₁ f₂ f₃ f₄ : Fin d → Module.End ℂ V) :
  Module.End ℂ V
```

Definition:

```lean
noncomputable def four (f₁ f₂ f₃ f₄ : Fin d → Module.End ℂ V) : Module.End ℂ V :=
  ∑ i, ∑ j, ∑ k, ∑ l, if P.p i + P.p j = P.p k + P.p l then f₁ i * f₂ j * (f₃ k * f₄ l) else 0
```

### `PhyslibColdAtoms.PairHamiltonian.split`

`∑ f₁(k₁) f₂(k₂) f₃(k₃)` over `k₁ = k₂ + k₃`: one atom splits in two, or two merge.

```lean
def PhyslibColdAtoms.PairHamiltonian.split.{u_1, u_2} {V : Type u_1} [AddCommGroup V] [Module ℂ V]
  {d : ℕ} {G : Type u_2} [AddCommGroup G] [DecidableEq G]
  (P : PhyslibColdAtoms.PairHamiltonian.Momenta G d) (f₁ f₂ f₃ : Fin d → Module.End ℂ V) :
  Module.End ℂ V
```

Definition:

```lean
noncomputable def split (f₁ f₂ f₃ : Fin d → Module.End ℂ V) : Module.End ℂ V :=
  ∑ i, ∑ j, ∑ k, if P.p i = P.p j + P.p k then f₁ i * (f₂ j * f₃ k) else 0
```

### `PhyslibColdAtoms.PairHamiltonian.merge`

`∑ f₁(k₁) f₂(k₂) f₃(k₃)` over `k₁ + k₂ = k₃`.

```lean
def PhyslibColdAtoms.PairHamiltonian.merge.{u_1, u_2} {V : Type u_1} [AddCommGroup V] [Module ℂ V]
  {d : ℕ} {G : Type u_2} [AddCommGroup G] [DecidableEq G]
  (P : PhyslibColdAtoms.PairHamiltonian.Momenta G d) (f₁ f₂ f₃ : Fin d → Module.End ℂ V) :
  Module.End ℂ V
```

Definition:

```lean
noncomputable def merge (f₁ f₂ f₃ : Fin d → Module.End ℂ V) : Module.End ℂ V :=
  ∑ i, ∑ j, ∑ k, if P.p i + P.p j = P.p k then f₁ i * f₂ j * f₃ k else 0
```

### `PhyslibColdAtoms.PairHamiltonian.hamiltonian`

`H - μN`, with kinetic energies `ε`, contact strength `g` and volume `Ω`.

```lean
def PhyslibColdAtoms.PairHamiltonian.hamiltonian.{u_1, u_2} {V : Type u_1} [AddCommGroup V] [Module ℂ V]
  {d : ℕ} {G : Type u_2} [AddCommGroup G] [DecidableEq G]
  (P : PhyslibColdAtoms.PairHamiltonian.Momenta G d) (L : LadderSystem ℂ V d) (ε : Fin d → ℝ)
  (g Ω μ : ℝ) : Module.End ℂ V
```

Definition:

```lean
noncomputable def hamiltonian (ε : Fin d → ℝ) (g Ω μ : ℝ) : Module.End ℂ V :=
  ∑ i, (ε i - μ) • (L.ac i * L.a i) + (g / (2 * Ω)) • four P L.ac L.ac L.a L.a
```

### `PhyslibColdAtoms.PairHamiltonian.quadratic`

The terms of second order, `∑ₖ (εₖ + G) cₖ†cₖ + (G/2)(cₖc₋ₖ + cₖ†c₋ₖ†)`, with `G = gn`.

```lean
def PhyslibColdAtoms.PairHamiltonian.quadratic.{u_1, u_2} {V : Type u_1} [AddCommGroup V] [Module ℂ V]
  {d : ℕ} {G : Type u_2} [AddCommGroup G] (P : PhyslibColdAtoms.PairHamiltonian.Momenta G d)
  (L : LadderSystem ℂ V d) (ε : Fin d → ℝ) (G' : ℝ) : Module.End ℂ V
```

Definition:

```lean
noncomputable def quadratic (ε : Fin d → ℝ) (G' : ℝ) : Module.End ℂ V :=
  ∑ i, ((ε i + G') • (L.ac i * L.a i) +
    (G' / 2) • (L.a i * L.a (P.neg i) + L.ac i * L.ac (P.neg i)))
```

### `PhyslibColdAtoms.PairHamiltonian.cubic`

The terms of third order: an atom from the condensate joins, or one falls back into it.

```lean
def PhyslibColdAtoms.PairHamiltonian.cubic.{u_1, u_2} {V : Type u_1} [AddCommGroup V] [Module ℂ V]
  {d : ℕ} {G : Type u_2} [AddCommGroup G] [DecidableEq G]
  (P : PhyslibColdAtoms.PairHamiltonian.Momenta G d) (L : LadderSystem ℂ V d) : Module.End ℂ V
```

Definition:

```lean
noncomputable def cubic : Module.End ℂ V := split P L.ac L.a L.a + merge P L.ac L.ac L.a
```

### Bookkeeping: every term with a shift in it

### `PhyslibColdAtoms.PairHamiltonian.four_add₁`

```lean
theorem PhyslibColdAtoms.PairHamiltonian.four_add₁.{u_1, u_2} {V : Type u_1} [AddCommGroup V] [Module ℂ V]
  {d : ℕ} {G : Type u_2} [AddCommGroup G] [DecidableEq G]
  {P : PhyslibColdAtoms.PairHamiltonian.Momenta G d} (f₁ f₂ f₃ f₄ f₁' : Fin d → Module.End ℂ V) :
  PhyslibColdAtoms.PairHamiltonian.four P (f₁ + f₁') f₂ f₃ f₄ =
    PhyslibColdAtoms.PairHamiltonian.four P f₁ f₂ f₃ f₄ +
      PhyslibColdAtoms.PairHamiltonian.four P f₁' f₂ f₃ f₄
```

### `PhyslibColdAtoms.PairHamiltonian.four_add₂`

```lean
theorem PhyslibColdAtoms.PairHamiltonian.four_add₂.{u_1, u_2} {V : Type u_1} [AddCommGroup V] [Module ℂ V]
  {d : ℕ} {G : Type u_2} [AddCommGroup G] [DecidableEq G]
  {P : PhyslibColdAtoms.PairHamiltonian.Momenta G d} (f₁ f₂ f₃ f₄ f₁' : Fin d → Module.End ℂ V) :
  PhyslibColdAtoms.PairHamiltonian.four P f₁ (f₂ + f₁') f₃ f₄ =
    PhyslibColdAtoms.PairHamiltonian.four P f₁ f₂ f₃ f₄ +
      PhyslibColdAtoms.PairHamiltonian.four P f₁ f₁' f₃ f₄
```

### `PhyslibColdAtoms.PairHamiltonian.four_add₃`

```lean
theorem PhyslibColdAtoms.PairHamiltonian.four_add₃.{u_1, u_2} {V : Type u_1} [AddCommGroup V] [Module ℂ V]
  {d : ℕ} {G : Type u_2} [AddCommGroup G] [DecidableEq G]
  {P : PhyslibColdAtoms.PairHamiltonian.Momenta G d} (f₁ f₂ f₃ f₄ f₁' : Fin d → Module.End ℂ V) :
  PhyslibColdAtoms.PairHamiltonian.four P f₁ f₂ (f₃ + f₁') f₄ =
    PhyslibColdAtoms.PairHamiltonian.four P f₁ f₂ f₃ f₄ +
      PhyslibColdAtoms.PairHamiltonian.four P f₁ f₂ f₁' f₄
```

### `PhyslibColdAtoms.PairHamiltonian.four_add₄`

```lean
theorem PhyslibColdAtoms.PairHamiltonian.four_add₄.{u_1, u_2} {V : Type u_1} [AddCommGroup V] [Module ℂ V]
  {d : ℕ} {G : Type u_2} [AddCommGroup G] [DecidableEq G]
  {P : PhyslibColdAtoms.PairHamiltonian.Momenta G d} (f₁ f₂ f₃ f₄ f₁' : Fin d → Module.End ℂ V) :
  PhyslibColdAtoms.PairHamiltonian.four P f₁ f₂ f₃ (f₄ + f₁') =
    PhyslibColdAtoms.PairHamiltonian.four P f₁ f₂ f₃ f₄ +
      PhyslibColdAtoms.PairHamiltonian.four P f₁ f₂ f₃ f₁'
```

### `PhyslibColdAtoms.PairHamiltonian.four_add`

```lean
theorem PhyslibColdAtoms.PairHamiltonian.four_add.{u_1, u_2} {V : Type u_1} [AddCommGroup V] [Module ℂ V]
  {d : ℕ} {G : Type u_2} [AddCommGroup G] [DecidableEq G]
  {P : PhyslibColdAtoms.PairHamiltonian.Momenta G d} (A B S : Fin d → Module.End ℂ V) :
  PhyslibColdAtoms.PairHamiltonian.four P (A + S) (A + S) (B + S) (B + S) =
    PhyslibColdAtoms.PairHamiltonian.four P A A B B +
              PhyslibColdAtoms.PairHamiltonian.four P A A B S +
            PhyslibColdAtoms.PairHamiltonian.four P A A S B +
          PhyslibColdAtoms.PairHamiltonian.four P A A S S +
        (PhyslibColdAtoms.PairHamiltonian.four P A S B B +
              PhyslibColdAtoms.PairHamiltonian.four P A S B S +
            PhyslibColdAtoms.PairHamiltonian.four P A S S B +
          PhyslibColdAtoms.PairHamiltonian.four P A S S S) +
      (PhyslibColdAtoms.PairHamiltonian.four P S A B B +
              PhyslibColdAtoms.PairHamiltonian.four P S A B S +
            PhyslibColdAtoms.PairHamiltonian.four P S A S B +
          PhyslibColdAtoms.PairHamiltonian.four P S A S S +
        (PhyslibColdAtoms.PairHamiltonian.four P S S B B +
              PhyslibColdAtoms.PairHamiltonian.four P S S B S +
            PhyslibColdAtoms.PairHamiltonian.four P S S S B +
          PhyslibColdAtoms.PairHamiltonian.four P S S S S))
```

### `PhyslibColdAtoms.PairHamiltonian.sum_shift`

A sum over modes with a shift in it has one term.

```lean
theorem PhyslibColdAtoms.PairHamiltonian.sum_shift.{u_1} {V : Type u_1} [AddCommGroup V] [Module ℂ V]
  {d : ℕ} (x : ℝ) (F : Fin d → Module.End ℂ V → Module.End ℂ V) (h0 : ∀ (i : Fin d), F i 0 = 0)
  (z : Fin d) : ∑ i, F i (PhyslibColdAtoms.PairHamiltonian.shift z x i) = F z (x • 1)
```

Hypotheses:

- `h0 : ∀ (i : Fin d), F i 0 = 0`

### `PhyslibColdAtoms.PairHamiltonian.four_shift₁`

```lean
theorem PhyslibColdAtoms.PairHamiltonian.four_shift₁.{u_1, u_2} {V : Type u_1} [AddCommGroup V] [Module ℂ V]
  {d : ℕ} {G : Type u_2} [AddCommGroup G] [DecidableEq G]
  {P : PhyslibColdAtoms.PairHamiltonian.Momenta G d} (f₂ f₃ f₄ : Fin d → Module.End ℂ V) (x : ℝ) :
  PhyslibColdAtoms.PairHamiltonian.four P (PhyslibColdAtoms.PairHamiltonian.shift P.zero x) f₂ f₃
      f₄ =
    x • PhyslibColdAtoms.PairHamiltonian.split P f₂ f₃ f₄
```

### `PhyslibColdAtoms.PairHamiltonian.four_shift₂`

```lean
theorem PhyslibColdAtoms.PairHamiltonian.four_shift₂.{u_1, u_2} {V : Type u_1} [AddCommGroup V] [Module ℂ V]
  {d : ℕ} {G : Type u_2} [AddCommGroup G] [DecidableEq G]
  {P : PhyslibColdAtoms.PairHamiltonian.Momenta G d} (f₁ f₃ f₄ : Fin d → Module.End ℂ V) (x : ℝ) :
  PhyslibColdAtoms.PairHamiltonian.four P f₁ (PhyslibColdAtoms.PairHamiltonian.shift P.zero x) f₃
      f₄ =
    x • PhyslibColdAtoms.PairHamiltonian.split P f₁ f₃ f₄
```

### `PhyslibColdAtoms.PairHamiltonian.four_shift₃`

```lean
theorem PhyslibColdAtoms.PairHamiltonian.four_shift₃.{u_1, u_2} {V : Type u_1} [AddCommGroup V] [Module ℂ V]
  {d : ℕ} {G : Type u_2} [AddCommGroup G] [DecidableEq G]
  {P : PhyslibColdAtoms.PairHamiltonian.Momenta G d} (f₁ f₂ f₄ : Fin d → Module.End ℂ V) (x : ℝ) :
  PhyslibColdAtoms.PairHamiltonian.four P f₁ f₂ (PhyslibColdAtoms.PairHamiltonian.shift P.zero x)
      f₄ =
    x • PhyslibColdAtoms.PairHamiltonian.merge P f₁ f₂ f₄
```

### `PhyslibColdAtoms.PairHamiltonian.four_shift₄`

```lean
theorem PhyslibColdAtoms.PairHamiltonian.four_shift₄.{u_1, u_2} {V : Type u_1} [AddCommGroup V] [Module ℂ V]
  {d : ℕ} {G : Type u_2} [AddCommGroup G] [DecidableEq G]
  {P : PhyslibColdAtoms.PairHamiltonian.Momenta G d} (f₁ f₂ f₃ : Fin d → Module.End ℂ V) (x : ℝ) :
  PhyslibColdAtoms.PairHamiltonian.four P f₁ f₂ f₃
      (PhyslibColdAtoms.PairHamiltonian.shift P.zero x) =
    x • PhyslibColdAtoms.PairHamiltonian.merge P f₁ f₂ f₃
```

### `PhyslibColdAtoms.PairHamiltonian.split_shift₁`

```lean
theorem PhyslibColdAtoms.PairHamiltonian.split_shift₁.{u_1, u_2} {V : Type u_1} [AddCommGroup V]
  [Module ℂ V] {d : ℕ} {G : Type u_2} [AddCommGroup G] [DecidableEq G]
  {P : PhyslibColdAtoms.PairHamiltonian.Momenta G d} (f₂ f₃ : Fin d → Module.End ℂ V) (x : ℝ) :
  PhyslibColdAtoms.PairHamiltonian.split P (PhyslibColdAtoms.PairHamiltonian.shift P.zero x) f₂ f₃ =
    x • ∑ i, f₂ i * f₃ (P.neg i)
```

### `PhyslibColdAtoms.PairHamiltonian.split_shift₂`

```lean
theorem PhyslibColdAtoms.PairHamiltonian.split_shift₂.{u_1, u_2} {V : Type u_1} [AddCommGroup V]
  [Module ℂ V] {d : ℕ} {G : Type u_2} [AddCommGroup G] [DecidableEq G]
  {P : PhyslibColdAtoms.PairHamiltonian.Momenta G d} (f₁ f₃ : Fin d → Module.End ℂ V) (x : ℝ) :
  PhyslibColdAtoms.PairHamiltonian.split P f₁ (PhyslibColdAtoms.PairHamiltonian.shift P.zero x) f₃ =
    x • ∑ i, f₁ i * f₃ i
```

### `PhyslibColdAtoms.PairHamiltonian.split_shift₃`

```lean
theorem PhyslibColdAtoms.PairHamiltonian.split_shift₃.{u_1, u_2} {V : Type u_1} [AddCommGroup V]
  [Module ℂ V] {d : ℕ} {G : Type u_2} [AddCommGroup G] [DecidableEq G]
  {P : PhyslibColdAtoms.PairHamiltonian.Momenta G d} (f₁ f₂ : Fin d → Module.End ℂ V) (x : ℝ) :
  PhyslibColdAtoms.PairHamiltonian.split P f₁ f₂ (PhyslibColdAtoms.PairHamiltonian.shift P.zero x) =
    x • ∑ i, f₁ i * f₂ i
```

### `PhyslibColdAtoms.PairHamiltonian.merge_shift₁`

```lean
theorem PhyslibColdAtoms.PairHamiltonian.merge_shift₁.{u_1, u_2} {V : Type u_1} [AddCommGroup V]
  [Module ℂ V] {d : ℕ} {G : Type u_2} [AddCommGroup G] [DecidableEq G]
  {P : PhyslibColdAtoms.PairHamiltonian.Momenta G d} (f₂ f₃ : Fin d → Module.End ℂ V) (x : ℝ) :
  PhyslibColdAtoms.PairHamiltonian.merge P (PhyslibColdAtoms.PairHamiltonian.shift P.zero x) f₂ f₃ =
    x • ∑ i, f₂ i * f₃ i
```

### `PhyslibColdAtoms.PairHamiltonian.merge_shift₂`

```lean
theorem PhyslibColdAtoms.PairHamiltonian.merge_shift₂.{u_1, u_2} {V : Type u_1} [AddCommGroup V]
  [Module ℂ V] {d : ℕ} {G : Type u_2} [AddCommGroup G] [DecidableEq G]
  {P : PhyslibColdAtoms.PairHamiltonian.Momenta G d} (f₁ f₃ : Fin d → Module.End ℂ V) (x : ℝ) :
  PhyslibColdAtoms.PairHamiltonian.merge P f₁ (PhyslibColdAtoms.PairHamiltonian.shift P.zero x) f₃ =
    x • ∑ i, f₁ i * f₃ i
```

### `PhyslibColdAtoms.PairHamiltonian.merge_shift₃`

```lean
theorem PhyslibColdAtoms.PairHamiltonian.merge_shift₃.{u_1, u_2} {V : Type u_1} [AddCommGroup V]
  [Module ℂ V] {d : ℕ} {G : Type u_2} [AddCommGroup G] [DecidableEq G]
  {P : PhyslibColdAtoms.PairHamiltonian.Momenta G d} (f₁ f₂ : Fin d → Module.End ℂ V) (x : ℝ) :
  PhyslibColdAtoms.PairHamiltonian.merge P f₁ f₂ (PhyslibColdAtoms.PairHamiltonian.shift P.zero x) =
    x • ∑ i, f₁ i * f₂ (P.neg i)
```

### `PhyslibColdAtoms.PairHamiltonian.sum_mul_shift`

```lean
theorem PhyslibColdAtoms.PairHamiltonian.sum_mul_shift.{u_1, u_2} {V : Type u_1} [AddCommGroup V]
  [Module ℂ V] {d : ℕ} {G : Type u_2} [AddCommGroup G]
  {P : PhyslibColdAtoms.PairHamiltonian.Momenta G d} (f₁ : Fin d → Module.End ℂ V) (x : ℝ) :
  ∑ i, f₁ i * PhyslibColdAtoms.PairHamiltonian.shift P.zero x i = x • f₁ P.zero
```

### `PhyslibColdAtoms.PairHamiltonian.sum_shift_mul`

```lean
theorem PhyslibColdAtoms.PairHamiltonian.sum_shift_mul.{u_1, u_2} {V : Type u_1} [AddCommGroup V]
  [Module ℂ V] {d : ℕ} {G : Type u_2} [AddCommGroup G]
  {P : PhyslibColdAtoms.PairHamiltonian.Momenta G d} (f₁ : Fin d → Module.End ℂ V) (x : ℝ) :
  ∑ i, PhyslibColdAtoms.PairHamiltonian.shift P.zero x i * f₁ i = x • f₁ P.zero
```

### `PhyslibColdAtoms.PairHamiltonian.shift_self`

```lean
theorem PhyslibColdAtoms.PairHamiltonian.shift_self.{u_1, u_2} {V : Type u_1} [AddCommGroup V] [Module ℂ V]
  {d : ℕ} {G : Type u_2} [AddCommGroup G] {P : PhyslibColdAtoms.PairHamiltonian.Momenta G d}
  (x : ℝ) : PhyslibColdAtoms.PairHamiltonian.shift P.zero x P.zero = x • 1
```

## C. The exact expansion

### `PhyslibColdAtoms.PairHamiltonian.four_displace`

The interaction, sorted by powers of the shift.

```lean
theorem PhyslibColdAtoms.PairHamiltonian.four_displace.{u_1, u_2} {V : Type u_1} [AddCommGroup V]
  [Module ℂ V] {d : ℕ} {G : Type u_2} [AddCommGroup G] [DecidableEq G]
  (P : PhyslibColdAtoms.PairHamiltonian.Momenta G d) (L : LadderSystem ℂ V d) (x : ℝ) :
  PhyslibColdAtoms.PairHamiltonian.four P (PhyslibColdAtoms.PairHamiltonian.displace L P.zero x).ac
      (PhyslibColdAtoms.PairHamiltonian.displace L P.zero x).ac
      (PhyslibColdAtoms.PairHamiltonian.displace L P.zero x).a
      (PhyslibColdAtoms.PairHamiltonian.displace L P.zero x).a =
    x ^ 4 • 1 + (2 * x ^ 3) • (L.a P.zero + L.ac P.zero) +
          x ^ 2 • ∑ i, (4 • (L.ac i * L.a i) + (L.a i * L.a (P.neg i) + L.ac i * L.ac (P.neg i))) +
        (2 * x) • PhyslibColdAtoms.PairHamiltonian.cubic P L +
      PhyslibColdAtoms.PairHamiltonian.four P L.ac L.ac L.a L.a
```

### `PhyslibColdAtoms.PairHamiltonian.hamiltonian_displace`

**The exact Hamiltonian about a condensate.** With `a₀ = c₀ + √(nΩ)` and `μ = gn`, for every
volume and with nothing dropped,
`H - μN = -gn²Ω/2 + H₂ + g √(n/Ω) H₃ + (g/2Ω) H₄`. The choice `μ = gn` is what removes the terms of
first order.

```lean
theorem PhyslibColdAtoms.PairHamiltonian.hamiltonian_displace.{u_1, u_2} {V : Type u_1} [AddCommGroup V]
  [Module ℂ V] {d : ℕ} {G : Type u_2} [AddCommGroup G] [DecidableEq G]
  (P : PhyslibColdAtoms.PairHamiltonian.Momenta G d) (L : LadderSystem ℂ V d) {ε : Fin d → ℝ}
  (hε : ε P.zero = 0) (g : ℝ) {n Ω : ℝ} (hn : 0 ≤ n) (hΩ : 0 < Ω) :
  PhyslibColdAtoms.PairHamiltonian.hamiltonian P
      (PhyslibColdAtoms.PairHamiltonian.displace L P.zero √(n * Ω)) ε g Ω (g * n) =
    -(g * n ^ 2 * Ω / 2) • 1 + PhyslibColdAtoms.PairHamiltonian.quadratic P L ε (g * n) +
        (g * √(n / Ω)) • PhyslibColdAtoms.PairHamiltonian.cubic P L +
      (g / (2 * Ω)) • PhyslibColdAtoms.PairHamiltonian.four P L.ac L.ac L.a L.a
```

Hypotheses:

- `hε : ε P.zero = 0`
- `hn : 0 ≤ n`
- `hΩ : 0 < Ω`

## D. What Bogoliubov drops

### `PhyslibColdAtoms.PairHamiltonian.error`

The full Hamiltonian minus the constant and the terms of second order.

```lean
def PhyslibColdAtoms.PairHamiltonian.error.{u_1, u_2} {V : Type u_1} [AddCommGroup V] [Module ℂ V]
  {d : ℕ} {G : Type u_2} [AddCommGroup G] [DecidableEq G]
  (P : PhyslibColdAtoms.PairHamiltonian.Momenta G d) (L : LadderSystem ℂ V d) (ε : Fin d → ℝ)
  (g n Ω : ℝ) : Module.End ℂ V
```

Definition:

```lean
noncomputable def error (ε : Fin d → ℝ) (g n Ω : ℝ) : Module.End ℂ V :=
  hamiltonian P (displace L P.zero √(n * Ω)) ε g Ω (g * n) -
    ((-(g * n ^ 2 * Ω / 2)) • (1 : Module.End ℂ V) + quadratic P L ε (g * n))
```

### `PhyslibColdAtoms.PairHamiltonian.error_le`

**Error of the pair Hamiltonian** on a state `v`, in any norm (or seminorm) `q`: at most
`|g| √(n/Ω) q(H₃v) + (|g|/2Ω) q(H₄v)`.

```lean
theorem PhyslibColdAtoms.PairHamiltonian.error_le.{u_1, u_2} {V : Type u_1} [AddCommGroup V] [Module ℂ V]
  {d : ℕ} {G : Type u_2} [AddCommGroup G] [DecidableEq G]
  (P : PhyslibColdAtoms.PairHamiltonian.Momenta G d) (L : LadderSystem ℂ V d) (q : Seminorm ℝ V)
  {ε : Fin d → ℝ} (hε : ε P.zero = 0) (g : ℝ) {n Ω : ℝ} (hn : 0 ≤ n) (hΩ : 0 < Ω) (v : V) :
  q ((PhyslibColdAtoms.PairHamiltonian.error P L ε g n Ω) v) ≤
    |g| * √(n / Ω) * q ((PhyslibColdAtoms.PairHamiltonian.cubic P L) v) +
      |g| / (2 * Ω) * q ((PhyslibColdAtoms.PairHamiltonian.four P L.ac L.ac L.a L.a) v)
```

Hypotheses:

- `hε : ε P.zero = 0`
- `hn : 0 ≤ n`
- `hΩ : 0 < Ω`

### `PhyslibColdAtoms.PairHamiltonian.tendsto_error`

**The pair Hamiltonian is exact for a large condensate**: at fixed density the error on any fixed
state goes to zero as the volume grows.

```lean
theorem PhyslibColdAtoms.PairHamiltonian.tendsto_error.{u_1, u_2} {V : Type u_1} [AddCommGroup V]
  [Module ℂ V] {d : ℕ} {G : Type u_2} [AddCommGroup G] [DecidableEq G]
  (P : PhyslibColdAtoms.PairHamiltonian.Momenta G d) (L : LadderSystem ℂ V d) (q : Seminorm ℝ V)
  {ε : Fin d → ℝ} (hε : ε P.zero = 0) (g : ℝ) {n : ℝ} (hn : 0 ≤ n) (v : V) :
  Filter.Tendsto (fun Ω => q ((PhyslibColdAtoms.PairHamiltonian.error P L ε g n Ω) v)) Filter.atTop
    (nhds 0)
```

Hypotheses:

- `hε : ε P.zero = 0`
- `hn : 0 ≤ n`

## E. Pairs

### `PhyslibColdAtoms.PairHamiltonian.pair`

The Hamiltonian of the pair of modes `i`, `-i`, as in `Bogoliubov.diagonalise`.

```lean
def PhyslibColdAtoms.PairHamiltonian.pair.{u_1, u_2} {V : Type u_1} [AddCommGroup V] [Module ℂ V]
  {d : ℕ} {G : Type u_2} [AddCommGroup G] (P : PhyslibColdAtoms.PairHamiltonian.Momenta G d)
  (L : LadderSystem ℂ V d) (ε : Fin d → ℝ) (G' : ℝ) (i : Fin d) : Module.End ℂ V
```

Definition:

```lean
noncomputable def pair (ε : Fin d → ℝ) (G' : ℝ) (i : Fin d) : Module.End ℂ V :=
  (ε i + G') • (L.ac i * L.a i + L.ac (P.neg i) * L.a (P.neg i)) +
    G' • (L.a i * L.a (P.neg i) + L.ac i * L.ac (P.neg i))
```

### `PhyslibColdAtoms.PairHamiltonian.IsHalf`

`s` holds one momentum of each pair `±k ≠ 0`.

```lean
def PhyslibColdAtoms.PairHamiltonian.IsHalf.{u_2} {d : ℕ} {G : Type u_2} [AddCommGroup G]
  (P : PhyslibColdAtoms.PairHamiltonian.Momenta G d) (s : Finset (Fin d)) : Prop
```

Definition:

```lean
def IsHalf (s : Finset (Fin d)) : Prop :=
  P.zero ∉ s ∧ ∀ i, i ≠ P.zero → (i ∈ s ↔ P.neg i ∉ s)
```

### `PhyslibColdAtoms.PairHamiltonian.isHalf_pos`

When momenta can be ordered, the positive ones are such a half.

```lean
theorem PhyslibColdAtoms.PairHamiltonian.isHalf_pos.{u_2} {d : ℕ} {G : Type u_2} [AddCommGroup G]
  (P : PhyslibColdAtoms.PairHamiltonian.Momenta G d) [LinearOrder G] [IsOrderedAddMonoid G] :
  PhyslibColdAtoms.PairHamiltonian.IsHalf P {i | 0 < P.p i}
```

Hypotheses:

- `[IsOrderedAddMonoid G]`

### `PhyslibColdAtoms.PairHamiltonian.quadratic_eq`

`H₂` is the condensate mode alone, `(gn/2)((c₀ + c₀†)² - 1)`, plus one pair Hamiltonian for each
`±k`. The first part has no `cₖ` with `k ≠ 0`: it is the drift of the condensate's phase, which costs
no energy at rest.

```lean
theorem PhyslibColdAtoms.PairHamiltonian.quadratic_eq.{u_1, u_2} {V : Type u_1} [AddCommGroup V]
  [Module ℂ V] {d : ℕ} {G : Type u_2} [AddCommGroup G]
  (P : PhyslibColdAtoms.PairHamiltonian.Momenta G d) (L : LadderSystem ℂ V d) {ε : Fin d → ℝ}
  (hε : ε P.zero = 0) (hε' : ∀ (i : Fin d), ε (P.neg i) = ε i) (G' : ℝ) {s : Finset (Fin d)}
  (hs : PhyslibColdAtoms.PairHamiltonian.IsHalf P s) :
  PhyslibColdAtoms.PairHamiltonian.quadratic P L ε G' =
    (G' / 2) • ((L.a P.zero + L.ac P.zero) * (L.a P.zero + L.ac P.zero) - 1) +
      ∑ i ∈ s, PhyslibColdAtoms.PairHamiltonian.pair P L ε G' i
```

Hypotheses:

- `hε : ε P.zero = 0`
- `hε' : ∀ (i : Fin d), ε (P.neg i) = ε i`
- `hs : PhyslibColdAtoms.PairHamiltonian.IsHalf P s`

### `PhyslibColdAtoms.PairHamiltonian.quadratic_diagonal`

**Bogoliubov spectrum from the many-atom Hamiltonian.** For free atoms of mass `m` with wave
numbers `k i`, the part `H₂` of `hamiltonian_displace` is the condensate mode plus independent
oscillators: each pair `±k` contributes `E(α†α + β†β) + E - ε - gn`, with `E = √(ε(ε + 2gn))` and
`α = u cₖ + v c₋ₖ†`, `β = u c₋ₖ + v cₖ†`.

```lean
theorem PhyslibColdAtoms.PairHamiltonian.quadratic_diagonal.{u_1, u_2} {V : Type u_1} [AddCommGroup V]
  [Module ℂ V] {d : ℕ} {G : Type u_2} [AddCommGroup G]
  (P : PhyslibColdAtoms.PairHamiltonian.Momenta G d) (L : LadderSystem ℂ V d) {m G' : ℝ}
  (hm : 0 < m) (hG : 0 ≤ G') {k : Fin d → ℝ} (hk : ∀ (i : Fin d), k i = 0 ↔ i = P.zero)
  (hk' : ∀ (i : Fin d), k (P.neg i) = k i) {s : Finset (Fin d)}
  (hs : PhyslibColdAtoms.PairHamiltonian.IsHalf P s) :
  have u := fun i => PhyslibColdAtoms.Bogoliubov.uAmp m G' (k i);
  have v := fun i => PhyslibColdAtoms.Bogoliubov.vAmp m G' (k i);
  have α := fun i => u i • L.a i + v i • L.ac (P.neg i);
  have α' := fun i => u i • L.ac i + v i • L.a (P.neg i);
  have β := fun i => u i • L.a (P.neg i) + v i • L.ac i;
  have β' := fun i => u i • L.ac (P.neg i) + v i • L.a i;
  PhyslibColdAtoms.PairHamiltonian.quadratic P L
      (fun i => PhyslibColdAtoms.Bogoliubov.kinetic m (k i)) G' =
    (G' / 2) • ((L.a P.zero + L.ac P.zero) * (L.a P.zero + L.ac P.zero) - 1) +
      ∑ i ∈ s,
        (PhyslibColdAtoms.Bogoliubov.energy m G' (k i) • (α' i * α i + β' i * β i) +
          (PhyslibColdAtoms.Bogoliubov.energy m G' (k i) -
              (PhyslibColdAtoms.Bogoliubov.kinetic m (k i) + G')) •
            1)
```

Hypotheses:

- `hm : 0 < m`
- `hG : 0 ≤ G'`
- `hk : ∀ (i : Fin d), k i = 0 ↔ i = P.zero`
- `hk' : ∀ (i : Fin d), k (P.neg i) = k i`
- `hs : PhyslibColdAtoms.PairHamiltonian.IsHalf P s`
