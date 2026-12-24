# Pair collisions of numbered atoms that depend on who is already there

Module `PhyslibColdAtoms.Simulation.PairCollisions`, source [`PhyslibColdAtoms/Simulation/PairCollisions.lean`](../../../PhyslibColdAtoms/Simulation/PairCollisions.lean).

## Overview

A particle simulation numbers its atoms and gives each a place in phase space, here a cell
`t : T`. Two atoms collide and arrive in new cells. For bosons the arrival in a cell that already
holds `n` atoms is `1 + n` times as likely. This file finds the equilibrium of all such rules at
once: atoms arrive in a cell that holds `n` others with a factor `r n`, any function of `n`.

A collision takes atoms `i`, `j` from cells `t₁, t₂` to `t₃, t₄` with the rate
`k t₁ t₂ t₃ t₄ · r(n₃) r(n₄)`, where `n₃`, `n₄` count the **other** atoms, and `k` is the same for
the reverse collision. If `t₃ = t₄` the second atom also counts the first.

## Key results

* `weight` : `∏ₜ r(0) r(1) ⋯ r(nₜ - 1) · ∏ⱼ x(tⱼ)`, for a configuration of the numbered atoms.
* `weight_mul_pairRate` : **detailed balance**, exact for every number of atoms, if
  `x t₁ · x t₂ = x t₃ · x t₄` whenever `k ≠ 0`. With `x t = e^{-(E t - μ)/k_BT}` this is
  conservation of energy (`weight_mul_pairRate_boltzmann`).
* `sum_weight_bose` : for `r n = 1 + n` the occupation numbers `n` have the weight
  `N! ∏ₜ x(t)^{nₜ}`, the Bose gas; for `r n = 1` it is `N! ∏ₜ x(t)^{nₜ}/nₜ!`, numbered atoms without
  statistics (`sum_weight_classical`).

Cells are discrete here: a rule that looks for partners in cells of finite size is modelled as it
stands, and nothing is said about the limit of small cells.

### `PhyslibColdAtoms.Simulation.others`

Atoms of the configuration `a` in the cell `t`, leaving out those in `s`.

```lean
def PhyslibColdAtoms.Simulation.others.{u_1, u_2} {A : Type u_1} {T : Type u_2} [Fintype A]
  [DecidableEq A] [DecidableEq T] (a : A → T) (s : Finset A) (t : T) : ℕ
```

Definition:

```lean
def others (a : A → T) (s : Finset A) (t : T) : ℕ := #{m ∈ sᶜ | a m = t}
```

### `PhyslibColdAtoms.Simulation.occ`

Atoms in the cell `t`.

```lean
def PhyslibColdAtoms.Simulation.occ.{u_1, u_2} {A : Type u_1} {T : Type u_2} [Fintype A] [DecidableEq T]
  (a : A → T) (t : T) : ℕ
```

Definition:

```lean
def occ (a : A → T) (t : T) : ℕ := #{m | a m = t}
```

### `PhyslibColdAtoms.Simulation.arrivals`

`r 0 · r 1 ⋯ r (n - 1)`: the factors met by `n` atoms that arrive one after the other.

```lean
def PhyslibColdAtoms.Simulation.arrivals (r : ℕ → ℝ) (n : ℕ) : ℝ
```

Definition:

```lean
def arrivals (r : ℕ → ℝ) (n : ℕ) : ℝ := ∏ l ∈ range n, r l
```

### `PhyslibColdAtoms.Simulation.arrivals_succ`

```lean
theorem PhyslibColdAtoms.Simulation.arrivals_succ (r : ℕ → ℝ) (n : ℕ) :
  PhyslibColdAtoms.Simulation.arrivals r (n + 1) = PhyslibColdAtoms.Simulation.arrivals r n * r n
```

### `PhyslibColdAtoms.Simulation.pairFactor`

Factor of two atoms that arrive in `t₁` and `t₂`, where `n` atoms are already.

```lean
def PhyslibColdAtoms.Simulation.pairFactor.{u_2} {T : Type u_2} [DecidableEq T] (r : ℕ → ℝ) (n : T → ℕ)
  (t₁ t₂ : T) : ℝ
```

Definition:

```lean
def pairFactor (r : ℕ → ℝ) (n : T → ℕ) (t₁ t₂ : T) : ℝ :=
  r (n t₁) * r (n t₂ + if t₁ = t₂ then 1 else 0)
```

### `PhyslibColdAtoms.Simulation.occ_eq`

Occupation numbers with the atoms `i ≠ j` put in last.

```lean
theorem PhyslibColdAtoms.Simulation.occ_eq.{u_1, u_2} {A : Type u_1} {T : Type u_2} [Fintype A]
  [DecidableEq T] [DecidableEq A] (a : A → T) {i j : A} (hij : i ≠ j) (t : T) :
  PhyslibColdAtoms.Simulation.occ a t =
    (PhyslibColdAtoms.Simulation.others a {i, j} t + if a i = t then 1 else 0) +
      if a j = t then 1 else 0
```

Hypotheses:

- `hij : i ≠ j`

### `PhyslibColdAtoms.Simulation.others_congr`

```lean
theorem PhyslibColdAtoms.Simulation.others_congr.{u_1, u_2} {A : Type u_1} {T : Type u_2} [Fintype A]
  [DecidableEq A] [DecidableEq T] {a a' : A → T} {s : Finset A} (h : ∀ m ∉ s, a' m = a m) (t : T) :
  PhyslibColdAtoms.Simulation.others a' s t = PhyslibColdAtoms.Simulation.others a s t
```

Hypotheses:

- `h : ∀ m ∉ s, a' m = a m`

### `PhyslibColdAtoms.Simulation.weight`

Weight of a configuration of the numbered atoms.

```lean
def PhyslibColdAtoms.Simulation.weight.{u_1, u_2} {A : Type u_1} {T : Type u_2} [Fintype A]
  [DecidableEq T] [Fintype T] (r : ℕ → ℝ) (x : T → ℝ) (a : A → T) : ℝ
```

Definition:

```lean
def weight (r : ℕ → ℝ) (x : T → ℝ) (a : A → T) : ℝ :=
  (∏ t, arrivals r (occ a t)) * ∏ m, x (a m)
```

### `PhyslibColdAtoms.Simulation.weight_eq`

The weight with the last two atoms split off.

```lean
theorem PhyslibColdAtoms.Simulation.weight_eq.{u_1, u_2} {A : Type u_1} {T : Type u_2} [Fintype A]
  [DecidableEq A] [DecidableEq T] [Fintype T] (r : ℕ → ℝ) (x : T → ℝ) (a : A → T) {i j : A}
  (hij : i ≠ j) :
  PhyslibColdAtoms.Simulation.weight r x a =
    ((∏ t, PhyslibColdAtoms.Simulation.arrivals r (PhyslibColdAtoms.Simulation.others a {i, j} t)) *
          ∏ m ∈ {i, j}ᶜ, x (a m)) *
        (x (a i) * x (a j)) *
      PhyslibColdAtoms.Simulation.pairFactor r (PhyslibColdAtoms.Simulation.others a {i, j}) (a i)
        (a j)
```

Hypotheses:

- `hij : i ≠ j`

### `PhyslibColdAtoms.Simulation.pairRate`

Rate of the collision of atoms `i` and `j` that takes the configuration `a` to `a'`. All other
atoms stay; `k t₁ t₂ t₃ t₄` is the rate for empty cells.

```lean
def PhyslibColdAtoms.Simulation.pairRate.{u_1, u_2} {A : Type u_1} {T : Type u_2} [Fintype A]
  [DecidableEq A] [DecidableEq T] (r : ℕ → ℝ) (k : T → T → T → T → ℝ) (i j : A) (a a' : A → T) : ℝ
```

Definition:

```lean
noncomputable def pairRate (r : ℕ → ℝ) (k : T → T → T → T → ℝ) (i j : A) (a a' : A → T) : ℝ :=
  open Classical in
  if ∀ m ∉ ({i, j} : Finset A), a' m = a m then
    k (a i) (a j) (a' i) (a' j) * pairFactor r (others a {i, j}) (a' i) (a' j) else 0
```

### `PhyslibColdAtoms.Simulation.weight_mul_pairRate`

**Detailed balance of pair collisions**, for any arrival factor `r`. The rate `k` for empty
cells is the same in both directions, and `x t₁ x t₂ = x t₃ x t₄` for every collision that
happens. Collisions that a rule leaves out are allowed (`k = 0`), if it leaves out the reverse as
well.

```lean
theorem PhyslibColdAtoms.Simulation.weight_mul_pairRate.{u_1, u_2} {A : Type u_1} {T : Type u_2} [Fintype A]
  [DecidableEq A] [DecidableEq T] [Fintype T] (r : ℕ → ℝ) {x : T → ℝ} {k : T → T → T → T → ℝ}
  (hk : ∀ (t₁ t₂ t₃ t₄ : T), k t₁ t₂ t₃ t₄ = k t₃ t₄ t₁ t₂)
  (hx : ∀ (t₁ t₂ t₃ t₄ : T), k t₁ t₂ t₃ t₄ ≠ 0 → x t₁ * x t₂ = x t₃ * x t₄) {i j : A} (hij : i ≠ j)
  (a a' : A → T) :
  PhyslibColdAtoms.Simulation.weight r x a * PhyslibColdAtoms.Simulation.pairRate r k i j a a' =
    PhyslibColdAtoms.Simulation.weight r x a' * PhyslibColdAtoms.Simulation.pairRate r k i j a' a
```

Hypotheses:

- `hk : ∀ (t₁ t₂ t₃ t₄ : T), k t₁ t₂ t₃ t₄ = k t₃ t₄ t₁ t₂`
- `hx : ∀ (t₁ t₂ t₃ t₄ : T), k t₁ t₂ t₃ t₄ ≠ 0 → x t₁ * x t₂ = x t₃ * x t₄`
- `hij : i ≠ j`

### `PhyslibColdAtoms.Simulation.weight_mul_sum_pairRate`

All pairs together: the total rate from `a` to `a'` is in balance.

```lean
theorem PhyslibColdAtoms.Simulation.weight_mul_sum_pairRate.{u_1, u_2} {A : Type u_1} {T : Type u_2}
  [Fintype A] [DecidableEq A] [DecidableEq T] [Fintype T] (r : ℕ → ℝ) {x : T → ℝ}
  {k : T → T → T → T → ℝ} (hk : ∀ (t₁ t₂ t₃ t₄ : T), k t₁ t₂ t₃ t₄ = k t₃ t₄ t₁ t₂)
  (hx : ∀ (t₁ t₂ t₃ t₄ : T), k t₁ t₂ t₃ t₄ ≠ 0 → x t₁ * x t₂ = x t₃ * x t₄) (a a' : A → T) :
  PhyslibColdAtoms.Simulation.weight r x a *
      ∑ p with p.1 ≠ p.2, PhyslibColdAtoms.Simulation.pairRate r k p.1 p.2 a a' =
    PhyslibColdAtoms.Simulation.weight r x a' *
      ∑ p with p.1 ≠ p.2, PhyslibColdAtoms.Simulation.pairRate r k p.1 p.2 a' a
```

Hypotheses:

- `hk : ∀ (t₁ t₂ t₃ t₄ : T), k t₁ t₂ t₃ t₄ = k t₃ t₄ t₁ t₂`
- `hx : ∀ (t₁ t₂ t₃ t₄ : T), k t₁ t₂ t₃ t₄ ≠ 0 → x t₁ * x t₂ = x t₃ * x t₄`

### `PhyslibColdAtoms.Simulation.weight_mul_pairRate_boltzmann`

**Collisions that conserve energy** keep the weights with `x t = e^{-(E t - μ)/k_BT}`, at every
temperature and chemical potential (`β = 1/k_BT`).

```lean
theorem PhyslibColdAtoms.Simulation.weight_mul_pairRate_boltzmann.{u_1, u_2} {A : Type u_1} {T : Type u_2}
  [Fintype A] [DecidableEq A] [DecidableEq T] [Fintype T] (r : ℕ → ℝ) {E : T → ℝ} (β μ : ℝ)
  {k : T → T → T → T → ℝ} (hk : ∀ (t₁ t₂ t₃ t₄ : T), k t₁ t₂ t₃ t₄ = k t₃ t₄ t₁ t₂)
  (hE : ∀ (t₁ t₂ t₃ t₄ : T), k t₁ t₂ t₃ t₄ ≠ 0 → E t₁ + E t₂ = E t₃ + E t₄) {i j : A} (hij : i ≠ j)
  (a a' : A → T) :
  PhyslibColdAtoms.Simulation.weight r (fun t => Real.exp (-(β * (E t - μ)))) a *
      PhyslibColdAtoms.Simulation.pairRate r k i j a a' =
    PhyslibColdAtoms.Simulation.weight r (fun t => Real.exp (-(β * (E t - μ)))) a' *
      PhyslibColdAtoms.Simulation.pairRate r k i j a' a
```

Hypotheses:

- `hk : ∀ (t₁ t₂ t₃ t₄ : T), k t₁ t₂ t₃ t₄ = k t₃ t₄ t₁ t₂`
- `hE : ∀ (t₁ t₂ t₃ t₄ : T), k t₁ t₂ t₃ t₄ ≠ 0 → E t₁ + E t₂ = E t₃ + E t₄`
- `hij : i ≠ j`

## Occupation numbers

The atoms carry numbers only in the program. Summed over all ways to number them, the weights are
those of the occupation numbers.

### `PhyslibColdAtoms.Simulation.prod_atoms`

```lean
theorem PhyslibColdAtoms.Simulation.prod_atoms.{u_1, u_2} {A : Type u_1} {T : Type u_2} [Fintype A]
  [DecidableEq A] [DecidableEq T] [Fintype T] (x : T → ℝ) (a : A → T) :
  ∏ m, x (a m) = ∏ t, x t ^ PhyslibColdAtoms.Simulation.occ a t
```

### `PhyslibColdAtoms.Simulation.exists_perm`

Two numberings of the same occupation numbers differ by a relabelling of the atoms.

```lean
theorem PhyslibColdAtoms.Simulation.exists_perm.{u_1, u_2} {A : Type u_1} {T : Type u_2} [Fintype A]
  [DecidableEq A] [DecidableEq T] [Fintype T] {a b : A → T}
  (h : PhyslibColdAtoms.Simulation.occ a = PhyslibColdAtoms.Simulation.occ b) : ∃ σ, b = a ∘ ⇑σ
```

Hypotheses:

- `h : PhyslibColdAtoms.Simulation.occ a = PhyslibColdAtoms.Simulation.occ b`

### `PhyslibColdAtoms.Simulation.card_numberings`

**Number of ways to number the atoms**: `N!/∏ nₜ!`.

```lean
theorem PhyslibColdAtoms.Simulation.card_numberings.{u_1, u_2} {A : Type u_1} {T : Type u_2} [Fintype A]
  [DecidableEq A] [DecidableEq T] [Fintype T] (a : A → T) :
  {b | PhyslibColdAtoms.Simulation.occ b = PhyslibColdAtoms.Simulation.occ a}.card *
      ∏ t, (PhyslibColdAtoms.Simulation.occ a t).factorial =
    (Fintype.card A).factorial
```

### `PhyslibColdAtoms.Simulation.sum_weight`

Weight of the occupation numbers of `a`, for any arrival factor.

```lean
theorem PhyslibColdAtoms.Simulation.sum_weight.{u_1, u_2} {A : Type u_1} {T : Type u_2} [Fintype A]
  [DecidableEq A] [DecidableEq T] [Fintype T] (r : ℕ → ℝ) (x : T → ℝ) (a : A → T) :
  ∑ b with PhyslibColdAtoms.Simulation.occ b = PhyslibColdAtoms.Simulation.occ a,
      PhyslibColdAtoms.Simulation.weight r x b =
    ↑(Fintype.card A).factorial *
      ∏ t,
        x t ^ PhyslibColdAtoms.Simulation.occ a t *
          (PhyslibColdAtoms.Simulation.arrivals r (PhyslibColdAtoms.Simulation.occ a t) /
            ↑(PhyslibColdAtoms.Simulation.occ a t).factorial)
```

### `PhyslibColdAtoms.Simulation.arrivals_bose`

```lean
theorem PhyslibColdAtoms.Simulation.arrivals_bose (n : ℕ) :
  PhyslibColdAtoms.Simulation.arrivals (fun l => 1 + ↑l) n = ↑n.factorial
```

### `PhyslibColdAtoms.Simulation.sum_weight_bose`

**Bosons**: with the factor `1 + n` the occupation numbers have the weight `∏ x(t)^{nₜ}`, up to
the constant `N!`. For `x = e^{-(E-μ)/k_BT}` these are the grand canonical weights of an ideal Bose
gas, at the number of atoms of the simulation.

```lean
theorem PhyslibColdAtoms.Simulation.sum_weight_bose.{u_1, u_2} {A : Type u_1} {T : Type u_2} [Fintype A]
  [DecidableEq A] [DecidableEq T] [Fintype T] (x : T → ℝ) (a : A → T) :
  ∑ b with PhyslibColdAtoms.Simulation.occ b = PhyslibColdAtoms.Simulation.occ a,
      PhyslibColdAtoms.Simulation.weight (fun l => 1 + ↑l) x b =
    ↑(Fintype.card A).factorial * ∏ t, x t ^ PhyslibColdAtoms.Simulation.occ a t
```

### `PhyslibColdAtoms.Simulation.sum_weight_classical`

**Without the factor** the numbers of atoms in the cells are those of independent atoms.

```lean
theorem PhyslibColdAtoms.Simulation.sum_weight_classical.{u_1, u_2} {A : Type u_1} {T : Type u_2}
  [Fintype A] [DecidableEq A] [DecidableEq T] [Fintype T] (x : T → ℝ) (a : A → T) :
  ∑ b with PhyslibColdAtoms.Simulation.occ b = PhyslibColdAtoms.Simulation.occ a,
      PhyslibColdAtoms.Simulation.weight (fun x => 1) x b =
    ↑(Fintype.card A).factorial *
      ∏ t,
        x t ^ PhyslibColdAtoms.Simulation.occ a t / ↑(PhyslibColdAtoms.Simulation.occ a t).factorial
```
