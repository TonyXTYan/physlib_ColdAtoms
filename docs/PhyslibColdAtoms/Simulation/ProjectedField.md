# A classical field on finitely many modes

Module `PhyslibColdAtoms.Simulation.ProjectedField`, source [`PhyslibColdAtoms/Simulation/ProjectedField.lean`](../../../PhyslibColdAtoms/Simulation/ProjectedField.lean).

## Overview

Below an energy cutoff the strongly occupied modes of a Bose gas are simulated as a classical field
`ψ = ∑ₖ cₖ φₖ`, the **projected Gross-Pitaevskii equation**. The interaction is computed on a grid
of nodes `q` with weights `w q`. This file proves that the equation on the computer, cutoff and grid
included, conserves the number of atoms and its own energy exactly in continuous time, **however
coarse the grid is**. The reason is that the force is the exact derivative of the energy on the
same grid, and the projection drops out because `c` never leaves the modes.

It also proves when the grid makes no error at all: Gauss nodes integrate products of modes exactly
as soon as there are enough of them.

## Key results

* `number_conserved`, `energy_conserved` : for every cutoff, grid, set of weights and potential.
* `hasDerivAt_energy` : `dE/dt = 2 Re ∑ₖ conj(Fₖ) ċₖ` along any path, so `Fₖ = ∂E/∂conj(cₖ)`.
* `gauss_exact` : `n` nodes that are the zeros of an orthogonal polynomial integrate every
  polynomial of degree below `2n`.
* `gauss_exact_four`, `gauss_exact_six` : with modes of degree below `m`, `2m` nodes per axis are
  enough for four mode functions (the interaction) and `3m` for six (three-body terms).

Units with `ħ = 1`. What a finite time step does to these laws is in
`PhyslibColdAtoms.Simulation.SplitStep`.

### `PhyslibColdAtoms.Simulation.FieldModel`

The equation on the computer: energies `E` of the modes, `B q k` the value of mode `k` at node
`q`, weights `w`, a potential `V` at the nodes, and the coupling `g`.

```lean
structure PhyslibColdAtoms.Simulation.FieldModel.{u_1, u_2} (K : Type u_1) (Q : Type u_2) : Type (max u_1 u_2)
```

Definition:

```lean
structure FieldModel (K Q : Type*) where
  E : K → ℝ
  B : Q → K → ℂ
  w : Q → ℝ
  V : Q → ℝ
  g : ℝ
```

### `PhyslibColdAtoms.Simulation.FieldModel.ψ`

The field at a node.

```lean
def PhyslibColdAtoms.Simulation.FieldModel.ψ.{u_1, u_2} {K : Type u_1} {Q : Type u_2} [Fintype K]
  (F : PhyslibColdAtoms.Simulation.FieldModel K Q) (c : K → ℂ) (q : Q) : ℂ
```

Definition:

```lean
def ψ (c : K → ℂ) (q : Q) : ℂ := ∑ k, F.B q k * c k
```

### `PhyslibColdAtoms.Simulation.FieldModel.number`

Number of atoms.

```lean
def PhyslibColdAtoms.Simulation.FieldModel.number.{u_1} {K : Type u_1} [Fintype K] (c : K → ℂ) : ℝ
```

Definition:

```lean
noncomputable def number (c : K → ℂ) : ℝ := ∑ k, ‖c k‖ ^ 2
```

### `PhyslibColdAtoms.Simulation.FieldModel.energy`

Energy, as the program sums it.

```lean
def PhyslibColdAtoms.Simulation.FieldModel.energy.{u_1, u_2} {K : Type u_1} {Q : Type u_2} [Fintype K]
  [Fintype Q] (F : PhyslibColdAtoms.Simulation.FieldModel K Q) (c : K → ℂ) : ℝ
```

Definition:

```lean
noncomputable def energy (c : K → ℂ) : ℝ :=
  ∑ k, F.E k * ‖c k‖ ^ 2 +
    ∑ q, F.w q * (F.V q * ‖F.ψ c q‖ ^ 2 + F.g / 2 * (‖F.ψ c q‖ ^ 2) ^ 2)
```

### `PhyslibColdAtoms.Simulation.FieldModel.force`

Right-hand side of `i ċₖ = Fₖ`: the projection onto the modes is the sum over the nodes.

```lean
def PhyslibColdAtoms.Simulation.FieldModel.force.{u_1, u_2} {K : Type u_1} {Q : Type u_2} [Fintype K]
  [Fintype Q] (F : PhyslibColdAtoms.Simulation.FieldModel K Q) (c : K → ℂ) (k : K) : ℂ
```

Definition:

```lean
noncomputable def force (c : K → ℂ) (k : K) : ℂ :=
  F.E k * c k + ∑ q, F.w q * conj (F.B q k) * ((F.V q + F.g * ‖F.ψ c q‖ ^ 2 : ℝ) * F.ψ c q)
```

### `PhyslibColdAtoms.Simulation.FieldModel.sum_conj_mul_force`

For every vector `d`, `∑ₖ conj(dₖ) Fₖ` in terms of the fields at the nodes.

```lean
theorem PhyslibColdAtoms.Simulation.FieldModel.sum_conj_mul_force.{u_1, u_2} {K : Type u_1} {Q : Type u_2}
  [Fintype K] [Fintype Q] (F : PhyslibColdAtoms.Simulation.FieldModel K Q) (c d : K → ℂ) :
  ∑ k, (starRingEnd ℂ) (d k) * F.force c k =
    ∑ k, ↑(F.E k) * ((starRingEnd ℂ) (d k) * c k) +
      ∑ q, ↑(F.w q) * (↑(F.V q + F.g * ‖F.ψ c q‖ ^ 2) * ((starRingEnd ℂ) (F.ψ d q) * F.ψ c q))
```

### `PhyslibColdAtoms.Simulation.FieldModel.hasDerivAt_ψ`

```lean
theorem PhyslibColdAtoms.Simulation.FieldModel.hasDerivAt_ψ.{u_1, u_2} {K : Type u_1} {Q : Type u_2}
  [Fintype K] [Fintype Q] (F : PhyslibColdAtoms.Simulation.FieldModel K Q) {c : ℝ → K → ℂ}
  {c' : K → ℂ} {t : ℝ} (h : ∀ (k : K), HasDerivAt (fun s => c s k) (c' k) t) (q : Q) :
  HasDerivAt (fun s => F.ψ (c s) q) (F.ψ c' q) t
```

Hypotheses:

- `h : ∀ (k : K), HasDerivAt (fun s => c s k) (c' k) t`

### `PhyslibColdAtoms.Simulation.FieldModel.hasDerivAt_energy`

**The force is the derivative of the energy**: `dE/dt = 2 Re ∑ₖ conj(ċₖ) Fₖ`.

```lean
theorem PhyslibColdAtoms.Simulation.FieldModel.hasDerivAt_energy.{u_1, u_2} {K : Type u_1} {Q : Type u_2}
  [Fintype K] [Fintype Q] (F : PhyslibColdAtoms.Simulation.FieldModel K Q) {c : ℝ → K → ℂ}
  {c' : K → ℂ} {t : ℝ} (h : ∀ (k : K), HasDerivAt (fun s => c s k) (c' k) t) :
  HasDerivAt (fun s => F.energy (c s)) (2 * (∑ k, (starRingEnd ℂ) (c' k) * F.force (c t) k).re) t
```

Hypotheses:

- `h : ∀ (k : K), HasDerivAt (fun s => c s k) (c' k) t`

### `PhyslibColdAtoms.Simulation.FieldModel.Solves`

`c` solves the projected equation.

```lean
def PhyslibColdAtoms.Simulation.FieldModel.Solves.{u_1, u_2} {K : Type u_1} {Q : Type u_2} [Fintype K]
  [Fintype Q] (F : PhyslibColdAtoms.Simulation.FieldModel K Q) (c : ℝ → K → ℂ) : Prop
```

Definition:

```lean
def Solves (c : ℝ → K → ℂ) : Prop :=
  ∀ t k, HasDerivAt (fun s => c s k) (-I * F.force (c t) k) t
```

### `PhyslibColdAtoms.Simulation.FieldModel.number_conserved`

**The number of atoms is conserved**, for every cutoff and grid.

```lean
theorem PhyslibColdAtoms.Simulation.FieldModel.number_conserved.{u_1, u_2} {K : Type u_1} {Q : Type u_2}
  [Fintype K] [Fintype Q] {F : PhyslibColdAtoms.Simulation.FieldModel K Q} {c : ℝ → K → ℂ}
  (h : F.Solves c) (t : ℝ) :
  PhyslibColdAtoms.Simulation.FieldModel.number (c t) =
    PhyslibColdAtoms.Simulation.FieldModel.number (c 0)
```

Hypotheses:

- `h : F.Solves c`

### `PhyslibColdAtoms.Simulation.FieldModel.energy_conserved`

**So is the energy**, as the program sums it.

```lean
theorem PhyslibColdAtoms.Simulation.FieldModel.energy_conserved.{u_1, u_2} {K : Type u_1} {Q : Type u_2}
  [Fintype K] [Fintype Q] {F : PhyslibColdAtoms.Simulation.FieldModel K Q} {c : ℝ → K → ℂ}
  (h : F.Solves c) (t : ℝ) : F.energy (c t) = F.energy (c 0)
```

Hypotheses:

- `h : F.Solves c`

## When the grid makes no error

### `PhyslibColdAtoms.Simulation.gauss_exact`

**Gauss nodes.** `J` is the integral with its weight function. If the polynomial with zeros at
the `n` nodes is orthogonal to all of lower degree, the sum over the nodes is exact for every
polynomial of degree below `2n`.

```lean
theorem PhyslibColdAtoms.Simulation.gauss_exact {n : ℕ} (J : Polynomial ℝ →ₗ[ℝ] ℝ) (s : Finset ℝ)
  (hn : s.card = n) (ho : ∀ (q : Polynomial ℝ), q.degree < ↑n → J (Lagrange.nodal s id * q) = 0)
  {p : Polynomial ℝ} (hp : p.degree < ↑(2 * n)) :
  J p = ∑ x ∈ s, J (Lagrange.basis s id x) * Polynomial.eval x p
```

Hypotheses:

- `hn : s.card = n`
- `ho : ∀ (q : Polynomial ℝ), q.degree < ↑n → J (Lagrange.nodal s id * q) = 0`
- `hp : p.degree < ↑(2 * n)`

### `PhyslibColdAtoms.Simulation.gauss_exact_four`

Four mode functions of degree below `m`: `2m` nodes are enough.

```lean
theorem PhyslibColdAtoms.Simulation.gauss_exact_four (J : Polynomial ℝ →ₗ[ℝ] ℝ) (s : Finset ℝ) {m : ℕ}
  (hn : s.card = 2 * m)
  (ho : ∀ (q : Polynomial ℝ), q.degree < ↑(2 * m) → J (Lagrange.nodal s id * q) = 0)
  {p : Fin 4 → Polynomial ℝ} (hp : ∀ (i : Fin 4), (p i).natDegree < m) :
  J (∏ i, p i) = ∑ x ∈ s, J (Lagrange.basis s id x) * Polynomial.eval x (∏ i, p i)
```

Hypotheses:

- `hn : s.card = 2 * m`
- `ho : ∀ (q : Polynomial ℝ), q.degree < ↑(2 * m) → J (Lagrange.nodal s id * q) = 0`
- `hp : ∀ (i : Fin 4), (p i).natDegree < m`

### `PhyslibColdAtoms.Simulation.gauss_exact_six`

Six mode functions of degree below `m`: `3m` nodes are enough.

```lean
theorem PhyslibColdAtoms.Simulation.gauss_exact_six (J : Polynomial ℝ →ₗ[ℝ] ℝ) (s : Finset ℝ) {m : ℕ}
  (hn : s.card = 3 * m)
  (ho : ∀ (q : Polynomial ℝ), q.degree < ↑(3 * m) → J (Lagrange.nodal s id * q) = 0)
  {p : Fin 6 → Polynomial ℝ} (hp : ∀ (i : Fin 6), (p i).natDegree < m) :
  J (∏ i, p i) = ∑ x ∈ s, J (Lagrange.basis s id x) * Polynomial.eval x (∏ i, p i)
```

Hypotheses:

- `hn : s.card = 3 * m`
- `ho : ∀ (q : Polynomial ℝ), q.degree < ↑(3 * m) → J (Lagrange.nodal s id * q) = 0`
- `hp : ∀ (i : Fin 6), (p i).natDegree < m`
