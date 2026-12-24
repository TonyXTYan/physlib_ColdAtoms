# Quantum depletion: atoms outside the condensate at zero temperature

Module `PhyslibColdAtoms.Condensate.Depletion`, source [`PhyslibColdAtoms/Condensate/Depletion.lean`](../../../PhyslibColdAtoms/Condensate/Depletion.lean).

## Overview

The pair Hamiltonian `H₂` of `PairHamiltonian` is a sum of oscillators for the quasiparticle operators
`α = u cₖ + v c₋ₖ†`, `β = u c₋ₖ + v cₖ†`. In a state space with an inner product, where `cₖ†` is the
adjoint of `cₖ`, its energy in a state `φ` is

  `⟨H₂⟩ = ⟨condensate mode⟩ + ∑ (E(‖αφ‖² + ‖βφ‖²) + (E - ε - gn)‖φ‖²)`.

So a state has the lowest energy of every pair `±k` exactly when all quasiparticle operators
annihilate it. In such a state `cₖφ = -v β†φ`, which is not zero: the mean number of atoms with
momentum `k ≠ 0` is `v² = ((ε + gn)/E - 1)/2`.

## Key results

* `pair_energy`, `pair_energy_ge`, `pair_energy_eq_iff` : the energy of one pair, its lowest value, and
  that only the states without quasiparticles have it.
* `quadratic_energy_ge` : the lower bound for all of `H₂`.
* `norm_sq_a`, `meanNumber_eq` : **the mean number of atoms in mode `k ≠ 0` is `v²`**, derived.
* `meanNumber_condensate` : the condensate mode holds `nΩ` atoms if it is in its coherent state.

## What is assumed

The Hamiltonian is cut off at second order (`PairHamiltonian` bounds the error on a fixed state), and `n`
is the density of the condensate, not of all atoms. "Lowest energy" is meant for each pair `±k`: the part
of `H₂` for the condensate mode is only bounded below, and nothing here depends on the state of that mode.
That states without quasiparticles exist is proved in `PairedState`.

## A. One pair of modes

### `PhyslibColdAtoms.Depletion.Adjoint`

`x'` is the adjoint of `x`.

```lean
def PhyslibColdAtoms.Depletion.Adjoint.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] (x x' : Module.End ℂ V) : Prop
```

Definition:

```lean
def Adjoint (x x' : Module.End ℂ V) : Prop := ∀ φ ψ : V, ⟪x' φ, ψ⟫_ℂ = ⟪φ, x ψ⟫_ℂ
```

### `PhyslibColdAtoms.Depletion.Adjoint.symm`

```lean
theorem PhyslibColdAtoms.Depletion.Adjoint.symm.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] {x x' : Module.End ℂ V} (h : PhyslibColdAtoms.Depletion.Adjoint x x') :
  PhyslibColdAtoms.Depletion.Adjoint x' x
```

Hypotheses:

- `h : PhyslibColdAtoms.Depletion.Adjoint x x'`

### `PhyslibColdAtoms.Depletion.Adjoint.add`

```lean
theorem PhyslibColdAtoms.Depletion.Adjoint.add.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] {x x' y y' : Module.End ℂ V}
  (hx : PhyslibColdAtoms.Depletion.Adjoint x x') (hy : PhyslibColdAtoms.Depletion.Adjoint y y') :
  PhyslibColdAtoms.Depletion.Adjoint (x + y) (x' + y')
```

Hypotheses:

- `hx : PhyslibColdAtoms.Depletion.Adjoint x x'`
- `hy : PhyslibColdAtoms.Depletion.Adjoint y y'`

### `PhyslibColdAtoms.Depletion.Adjoint.smul`

```lean
theorem PhyslibColdAtoms.Depletion.Adjoint.smul.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] {x x' : Module.End ℂ V} (h : PhyslibColdAtoms.Depletion.Adjoint x x')
  (r : ℝ) : PhyslibColdAtoms.Depletion.Adjoint (r • x) (r • x')
```

Hypotheses:

- `h : PhyslibColdAtoms.Depletion.Adjoint x x'`

### `PhyslibColdAtoms.Depletion.Adjoint.inner_mul`

`⟨x†x⟩ = ‖xφ‖²`.

```lean
theorem PhyslibColdAtoms.Depletion.Adjoint.inner_mul.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] {x x' : Module.End ℂ V} (h : PhyslibColdAtoms.Depletion.Adjoint x x')
  (φ : V) : inner ℂ φ ((x' * x) φ) = ↑‖x φ‖ ^ 2
```

Hypotheses:

- `h : PhyslibColdAtoms.Depletion.Adjoint x x'`

### `PhyslibColdAtoms.Depletion.Adjoint.norm_sq`

`‖x†φ‖² = ‖φ‖² + ‖xφ‖²` for a bosonic operator.

```lean
theorem PhyslibColdAtoms.Depletion.Adjoint.norm_sq.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] {x x' : Module.End ℂ V} (h : PhyslibColdAtoms.Depletion.Adjoint x x')
  (hc : x * x' - x' * x = 1) (φ : V) : ‖x' φ‖ ^ 2 = ‖φ‖ ^ 2 + ‖x φ‖ ^ 2
```

Hypotheses:

- `h : PhyslibColdAtoms.Depletion.Adjoint x x'`
- `hc : x * x' - x' * x = 1`

### `PhyslibColdAtoms.Depletion.Adjoint.re_inner_mul`

`⟨x†x⟩` as a real number.

```lean
theorem PhyslibColdAtoms.Depletion.Adjoint.re_inner_mul.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] {x x' : Module.End ℂ V} (h : PhyslibColdAtoms.Depletion.Adjoint x x')
  (φ : V) : (inner ℂ φ ((x' * x) φ)).re = ‖x φ‖ ^ 2
```

Hypotheses:

- `h : PhyslibColdAtoms.Depletion.Adjoint x x'`

### `PhyslibColdAtoms.Depletion.re_inner_self`

```lean
theorem PhyslibColdAtoms.Depletion.re_inner_self.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] (φ : V) : (inner ℂ φ φ).re = ‖φ‖ ^ 2
```

### `PhyslibColdAtoms.Depletion.norm_sq_a`

**Occupation of a pair without quasiparticles.** If `u a + v b†` and `u b + v a†` annihilate `φ`,
then `aφ = -v (u b† + v a)φ`, so `⟨a†a⟩ = v²`.

```lean
theorem PhyslibColdAtoms.Depletion.norm_sq_a.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] {a a' b b' : Module.End ℂ V} {m G k : ℝ}
  (haa : PhyslibColdAtoms.Depletion.Adjoint a a') (hbb : PhyslibColdAtoms.Depletion.Adjoint b b')
  (ha : a * a' - a' * a = 1) (hb : b * b' - b' * b = 1) (hab : a * b = b * a)
  (hab' : a * b' = b' * a) (ha'b : a' * b = b * a') (ha'b' : a' * b' = b' * a') (hm : 0 < m)
  (hG : 0 ≤ G) (hk : k ≠ 0) {φ : V}
  (hα :
    (PhyslibColdAtoms.Bogoliubov.uAmp m G k • a + PhyslibColdAtoms.Bogoliubov.vAmp m G k • b') φ =
      0)
  (hβ :
    (PhyslibColdAtoms.Bogoliubov.uAmp m G k • b + PhyslibColdAtoms.Bogoliubov.vAmp m G k • a') φ =
      0) :
  ‖a φ‖ ^ 2 = PhyslibColdAtoms.Bogoliubov.vAmp m G k ^ 2 * ‖φ‖ ^ 2
```

Hypotheses:

- `haa : PhyslibColdAtoms.Depletion.Adjoint a a'`
- `hbb : PhyslibColdAtoms.Depletion.Adjoint b b'`
- `ha : a * a' - a' * a = 1`
- `hb : b * b' - b' * b = 1`
- `hab : a * b = b * a`
- `hab' : a * b' = b' * a`
- `ha'b : a' * b = b * a'`
- `ha'b' : a' * b' = b' * a'`
- `hm : 0 < m`
- `hG : 0 ≤ G`
- `hk : k ≠ 0`
- `hα : (PhyslibColdAtoms.Bogoliubov.uAmp m G k • a + PhyslibColdAtoms.Bogoliubov.vAmp m G k • b') φ = 0`
- `hβ : (PhyslibColdAtoms.Bogoliubov.uAmp m G k • b + PhyslibColdAtoms.Bogoliubov.vAmp m G k • a') φ = 0`

### `PhyslibColdAtoms.Depletion.pair_energy`

**Energy of one pair of modes**: `E(‖αφ‖² + ‖βφ‖²) + (E - ε - gn)‖φ‖²`.

```lean
theorem PhyslibColdAtoms.Depletion.pair_energy.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] {a a' b b' : Module.End ℂ V} {m G k : ℝ}
  (haa : PhyslibColdAtoms.Depletion.Adjoint a a') (hbb : PhyslibColdAtoms.Depletion.Adjoint b b')
  (ha : a * a' - a' * a = 1) (hb : b * b' - b' * b = 1) (hab : a * b = b * a)
  (hab' : a * b' = b' * a) (ha'b : a' * b = b * a') (ha'b' : a' * b' = b' * a') (hm : 0 < m)
  (hG : 0 ≤ G) (hk : k ≠ 0) (φ : V) :
  (inner ℂ φ
        (((PhyslibColdAtoms.Bogoliubov.kinetic m k + G) • (a' * a + b' * b) + G • (a * b + a' * b'))
          φ)).re =
    PhyslibColdAtoms.Bogoliubov.energy m G k *
        (‖(PhyslibColdAtoms.Bogoliubov.uAmp m G k • a + PhyslibColdAtoms.Bogoliubov.vAmp m G k • b')
                φ‖ ^
            2 +
          ‖(PhyslibColdAtoms.Bogoliubov.uAmp m G k • b +
                  PhyslibColdAtoms.Bogoliubov.vAmp m G k • a')
                φ‖ ^
            2) +
      (PhyslibColdAtoms.Bogoliubov.energy m G k - (PhyslibColdAtoms.Bogoliubov.kinetic m k + G)) *
        ‖φ‖ ^ 2
```

Hypotheses:

- `haa : PhyslibColdAtoms.Depletion.Adjoint a a'`
- `hbb : PhyslibColdAtoms.Depletion.Adjoint b b'`
- `ha : a * a' - a' * a = 1`
- `hb : b * b' - b' * b = 1`
- `hab : a * b = b * a`
- `hab' : a * b' = b' * a`
- `ha'b : a' * b = b * a'`
- `ha'b' : a' * b' = b' * a'`
- `hm : 0 < m`
- `hG : 0 ≤ G`
- `hk : k ≠ 0`

## B. All momenta

### `PhyslibColdAtoms.Depletion.IsStar`

Creation is the adjoint of annihilation in every mode.

```lean
def PhyslibColdAtoms.Depletion.IsStar.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] {d : ℕ} (L : LadderSystem ℂ V d) : Prop
```

Definition:

```lean
def IsStar : Prop := ∀ i, Adjoint (L.a i) (L.ac i)
```

### `PhyslibColdAtoms.Depletion.meanNumber`

Mean number of atoms in mode `i`, `⟨φ, a†a φ⟩/⟨φ, φ⟩`.

```lean
def PhyslibColdAtoms.Depletion.meanNumber.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] {d : ℕ} (L : LadderSystem ℂ V d) (φ : V) (i : Fin d) : ℝ
```

Definition:

```lean
noncomputable def meanNumber (φ : V) (i : Fin d) : ℝ :=
  (⟪φ, (L.ac i * L.a i) φ⟫_ℂ).re / ‖φ‖ ^ 2
```

### `PhyslibColdAtoms.Depletion.meanNumber_eq_norm`

```lean
theorem PhyslibColdAtoms.Depletion.meanNumber_eq_norm.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] {d : ℕ} {L : LadderSystem ℂ V d}
  (hL : PhyslibColdAtoms.Depletion.IsStar L) (φ : V) (i : Fin d) :
  PhyslibColdAtoms.Depletion.meanNumber L φ i = ‖(L.a i) φ‖ ^ 2 / ‖φ‖ ^ 2
```

Hypotheses:

- `hL : PhyslibColdAtoms.Depletion.IsStar L`

### `PhyslibColdAtoms.Depletion.quasi`

The quasiparticle operator of mode `i`, `u cᵢ + v c₋ᵢ†`. For the pair `i`, `-i` these are the `α`
and `β` of `quadratic_diagonal`.

```lean
def PhyslibColdAtoms.Depletion.quasi.{u_1, u_2} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] {d : ℕ} (L : LadderSystem ℂ V d) {G : Type u_2} [AddCommGroup G]
  (P : PhyslibColdAtoms.PairHamiltonian.Momenta G d) (m G' : ℝ) (k : Fin d → ℝ) (i : Fin d) :
  Module.End ℂ V
```

Definition:

```lean
noncomputable def quasi (m G' : ℝ) (k : Fin d → ℝ) (i : Fin d) : Module.End ℂ V :=
  uAmp m G' (k i) • L.a i + vAmp m G' (k i) • L.ac (P.neg i)
```

### `PhyslibColdAtoms.Depletion.NoQuasi`

A state without quasiparticles: every `u cᵢ + v c₋ᵢ†` with `i ≠ 0` annihilates it.

```lean
def PhyslibColdAtoms.Depletion.NoQuasi.{u_1, u_2} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] {d : ℕ} (L : LadderSystem ℂ V d) {G : Type u_2} [AddCommGroup G]
  (P : PhyslibColdAtoms.PairHamiltonian.Momenta G d) (m G' : ℝ) (k : Fin d → ℝ) (φ : V) : Prop
```

Definition:

```lean
def NoQuasi (m G' : ℝ) (k : Fin d → ℝ) (φ : V) : Prop :=
  ∀ i, i ≠ P.zero → quasi L P m G' k i φ = 0
```

### `PhyslibColdAtoms.Depletion.neg_ne_zero`

```lean
theorem PhyslibColdAtoms.Depletion.neg_ne_zero.{u_2} {d : ℕ} {G : Type u_2} [AddCommGroup G]
  {P : PhyslibColdAtoms.PairHamiltonian.Momenta G d} {i : Fin d} (hi : i ≠ P.zero) :
  P.neg i ≠ P.zero
```

Hypotheses:

- `hi : i ≠ P.zero`

### `PhyslibColdAtoms.Depletion.IsWaveNumber`

Wave numbers: zero only for the condensate mode, and the same for `k` and `-k`. The kinetic energy
needs no more than that.

```lean
structure PhyslibColdAtoms.Depletion.IsWaveNumber.{u_2} {d : ℕ} {G : Type u_2} [AddCommGroup G]
  (P : PhyslibColdAtoms.PairHamiltonian.Momenta G d) (k : Fin d → ℝ) : Prop
```

Definition:

```lean
structure IsWaveNumber (P : Momenta G d) (k : Fin d → ℝ) : Prop where
  eq_zero_iff : ∀ i, k i = 0 ↔ i = P.zero
  neg : ∀ i, k (P.neg i) = k i
```

### `PhyslibColdAtoms.Depletion.pair_comm`

The commutators of a mode with the opposite one.

```lean
theorem PhyslibColdAtoms.Depletion.pair_comm.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] {d : ℕ} (L : LadderSystem ℂ V d) {i j : Fin d} (hij : i ≠ j) :
  L.a i * L.ac i - L.ac i * L.a i = 1 ∧
    L.a j * L.ac j - L.ac j * L.a j = 1 ∧
      L.a i * L.a j = L.a j * L.a i ∧
        L.a i * L.ac j = L.ac j * L.a i ∧
          L.ac i * L.a j = L.a j * L.ac i ∧ L.ac i * L.ac j = L.ac j * L.ac i
```

Hypotheses:

- `hij : i ≠ j`

### `PhyslibColdAtoms.Depletion.meanNumber_eq`

**Mean number of atoms with momentum `k ≠ 0`** in a state without quasiparticles:
`v² = ((ε + gn)/E - 1)/2`. It is stated for the atoms themselves, `aᵢ = cᵢ` for `i ≠ 0`, so the
condensate `x = √(nΩ)` is present and makes no difference. The modes must pair up: no `k ≠ 0` is its
own opposite.

```lean
theorem PhyslibColdAtoms.Depletion.meanNumber_eq.{u_1, u_2} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] {d : ℕ} {L : LadderSystem ℂ V d} {G : Type u_2} [AddCommGroup G]
  {P : PhyslibColdAtoms.PairHamiltonian.Momenta G d} {m G' : ℝ} {k : Fin d → ℝ} {φ : V}
  (hL : PhyslibColdAtoms.Depletion.IsStar L) (hm : 0 < m) (hG : 0 ≤ G')
  (hk : PhyslibColdAtoms.Depletion.IsWaveNumber P k)
  (hφ : PhyslibColdAtoms.Depletion.NoQuasi L P m G' k φ) (h0 : φ ≠ 0) (x : ℝ) {i : Fin d}
  (hi : i ≠ P.zero) (hi' : P.neg i ≠ i) :
  PhyslibColdAtoms.Depletion.meanNumber (PhyslibColdAtoms.PairHamiltonian.displace L P.zero x) φ i =
    PhyslibColdAtoms.Bogoliubov.vAmp m G' (k i) ^ 2
```

Hypotheses:

- `hL : PhyslibColdAtoms.Depletion.IsStar L`
- `hm : 0 < m`
- `hG : 0 ≤ G'`
- `hk : PhyslibColdAtoms.Depletion.IsWaveNumber P k`
- `hφ : PhyslibColdAtoms.Depletion.NoQuasi L P m G' k φ`
- `h0 : φ ≠ 0`
- `hi : i ≠ P.zero`
- `hi' : P.neg i ≠ i`

### `PhyslibColdAtoms.Depletion.meanNumber_condensate`

If the condensate mode is in its coherent state, it holds `nΩ` atoms.

```lean
theorem PhyslibColdAtoms.Depletion.meanNumber_condensate.{u_1, u_2} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] {d : ℕ} {L : LadderSystem ℂ V d} {G : Type u_2} [AddCommGroup G]
  {P : PhyslibColdAtoms.PairHamiltonian.Momenta G d} {φ : V}
  (hL : PhyslibColdAtoms.Depletion.IsStar L) (hφ : (L.a P.zero) φ = 0) (h0 : φ ≠ 0) {n Ω : ℝ}
  (hn : 0 ≤ n * Ω) :
  PhyslibColdAtoms.Depletion.meanNumber
      (PhyslibColdAtoms.PairHamiltonian.displace L P.zero √(n * Ω)) φ P.zero =
    n * Ω
```

Hypotheses:

- `hL : PhyslibColdAtoms.Depletion.IsStar L`
- `hφ : (L.a P.zero) φ = 0`
- `h0 : φ ≠ 0`
- `hn : 0 ≤ n * Ω`

### `PhyslibColdAtoms.Depletion.pair_energy_eq`

The mean energy of the pair `±k`.

```lean
theorem PhyslibColdAtoms.Depletion.pair_energy_eq.{u_1, u_2} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] {d : ℕ} {L : LadderSystem ℂ V d} {G : Type u_2} [AddCommGroup G]
  {P : PhyslibColdAtoms.PairHamiltonian.Momenta G d} {m G' : ℝ} {k : Fin d → ℝ}
  (hL : PhyslibColdAtoms.Depletion.IsStar L) (hm : 0 < m) (hG : 0 ≤ G')
  (hk : PhyslibColdAtoms.Depletion.IsWaveNumber P k) {i : Fin d} (hi : i ≠ P.zero)
  (hi' : P.neg i ≠ i) (φ : V) :
  (inner ℂ φ
        ((PhyslibColdAtoms.PairHamiltonian.pair P L
            (fun i => PhyslibColdAtoms.Bogoliubov.kinetic m (k i)) G' i)
          φ)).re =
    PhyslibColdAtoms.Bogoliubov.energy m G' (k i) *
        (‖(PhyslibColdAtoms.Depletion.quasi L P m G' k i) φ‖ ^ 2 +
          ‖(PhyslibColdAtoms.Depletion.quasi L P m G' k (P.neg i)) φ‖ ^ 2) +
      (PhyslibColdAtoms.Bogoliubov.energy m G' (k i) -
          (PhyslibColdAtoms.Bogoliubov.kinetic m (k i) + G')) *
        ‖φ‖ ^ 2
```

Hypotheses:

- `hL : PhyslibColdAtoms.Depletion.IsStar L`
- `hm : 0 < m`
- `hG : 0 ≤ G'`
- `hk : PhyslibColdAtoms.Depletion.IsWaveNumber P k`
- `hi : i ≠ P.zero`
- `hi' : P.neg i ≠ i`

### `PhyslibColdAtoms.Depletion.pair_energy_ge`

**Lowest energy of a pair**: `E - ε - gn`, which is negative.

```lean
theorem PhyslibColdAtoms.Depletion.pair_energy_ge.{u_1, u_2} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] {d : ℕ} {L : LadderSystem ℂ V d} {G : Type u_2} [AddCommGroup G]
  {P : PhyslibColdAtoms.PairHamiltonian.Momenta G d} {m G' : ℝ} {k : Fin d → ℝ}
  (hL : PhyslibColdAtoms.Depletion.IsStar L) (hm : 0 < m) (hG : 0 ≤ G')
  (hk : PhyslibColdAtoms.Depletion.IsWaveNumber P k) {i : Fin d} (hi : i ≠ P.zero)
  (hi' : P.neg i ≠ i) (φ : V) :
  (PhyslibColdAtoms.Bogoliubov.energy m G' (k i) -
        (PhyslibColdAtoms.Bogoliubov.kinetic m (k i) + G')) *
      ‖φ‖ ^ 2 ≤
    (inner ℂ φ
        ((PhyslibColdAtoms.PairHamiltonian.pair P L
            (fun i => PhyslibColdAtoms.Bogoliubov.kinetic m (k i)) G' i)
          φ)).re
```

Hypotheses:

- `hL : PhyslibColdAtoms.Depletion.IsStar L`
- `hm : 0 < m`
- `hG : 0 ≤ G'`
- `hk : PhyslibColdAtoms.Depletion.IsWaveNumber P k`
- `hi : i ≠ P.zero`
- `hi' : P.neg i ≠ i`

### `PhyslibColdAtoms.Depletion.pair_energy_eq_iff`

**The states of lowest energy are those without quasiparticles**: `φ` has the lowest energy of
every pair `±k` if and only if `NoQuasi`.

```lean
theorem PhyslibColdAtoms.Depletion.pair_energy_eq_iff.{u_1, u_2} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] {d : ℕ} {L : LadderSystem ℂ V d} {G : Type u_2} [AddCommGroup G]
  {P : PhyslibColdAtoms.PairHamiltonian.Momenta G d} {m G' : ℝ} {k : Fin d → ℝ}
  (hL : PhyslibColdAtoms.Depletion.IsStar L) (hm : 0 < m) (hG : 0 ≤ G')
  (hk : PhyslibColdAtoms.Depletion.IsWaveNumber P k) (hP : ∀ (i : Fin d), i ≠ P.zero → P.neg i ≠ i)
  (φ : V) :
  (∀ (i : Fin d),
      i ≠ P.zero →
        (inner ℂ φ
              ((PhyslibColdAtoms.PairHamiltonian.pair P L
                  (fun i => PhyslibColdAtoms.Bogoliubov.kinetic m (k i)) G' i)
                φ)).re =
          (PhyslibColdAtoms.Bogoliubov.energy m G' (k i) -
              (PhyslibColdAtoms.Bogoliubov.kinetic m (k i) + G')) *
            ‖φ‖ ^ 2) ↔
    PhyslibColdAtoms.Depletion.NoQuasi L P m G' k φ
```

Hypotheses:

- `hL : PhyslibColdAtoms.Depletion.IsStar L`
- `hm : 0 < m`
- `hG : 0 ≤ G'`
- `hk : PhyslibColdAtoms.Depletion.IsWaveNumber P k`
- `hP : ∀ (i : Fin d), i ≠ P.zero → P.neg i ≠ i`

### `PhyslibColdAtoms.Depletion.quadratic_energy_ge`

**Lower bound for `H₂`**: the condensate mode costs at least `-gn/2`, each pair `E - ε - gn`.

```lean
theorem PhyslibColdAtoms.Depletion.quadratic_energy_ge.{u_1, u_2} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] {d : ℕ} {L : LadderSystem ℂ V d} {G : Type u_2} [AddCommGroup G]
  {P : PhyslibColdAtoms.PairHamiltonian.Momenta G d} {m G' : ℝ} {k : Fin d → ℝ} [DecidableEq G]
  (hL : PhyslibColdAtoms.Depletion.IsStar L) (hm : 0 < m) (hG : 0 ≤ G')
  (hk : PhyslibColdAtoms.Depletion.IsWaveNumber P k) {s : Finset (Fin d)}
  (hs : PhyslibColdAtoms.PairHamiltonian.IsHalf P s) (φ : V) :
  (-(G' / 2) +
        ∑ i ∈ s,
          (PhyslibColdAtoms.Bogoliubov.energy m G' (k i) -
            (PhyslibColdAtoms.Bogoliubov.kinetic m (k i) + G'))) *
      ‖φ‖ ^ 2 ≤
    (inner ℂ φ
        ((PhyslibColdAtoms.PairHamiltonian.quadratic P L
            (fun i => PhyslibColdAtoms.Bogoliubov.kinetic m (k i)) G')
          φ)).re
```

Hypotheses:

- `hL : PhyslibColdAtoms.Depletion.IsStar L`
- `hm : 0 < m`
- `hG : 0 ≤ G'`
- `hk : PhyslibColdAtoms.Depletion.IsWaveNumber P k`
- `hs : PhyslibColdAtoms.PairHamiltonian.IsHalf P s`
