# The inverse of an energy that is at least one

Module `PhyslibColdAtoms.Scattering.EnergySpace`, source [`PhyslibColdAtoms/Scattering/EnergySpace.lean`](../../../PhyslibColdAtoms/Scattering/EnergySpace.lean).

## Overview

An energy `⟪T z, z⟫ ≥ ‖z‖²` is given on nice functions `z` that come close to every vector of a Hilbert space. The
nice functions with the energy as their norm are completed, and the completion is mapped back into the space. That
map times its adjoint is a bounded self-adjoint operator `R` with `R (T z) = z`: the inverse of the energy, with the
boundary condition that the nice functions carry (Friedrichs).

## Key results

* `EnergyOn` : an energy on nice functions.
* `EnergyOn.IsLimit` : the limits of nice functions in the energy norm.
* `EnergyOn.resolvent` : the inverse `R`, on all of the space; `resolvent_T`, `isSelfAdjoint_resolvent`,
  `denseRange_resolvent`.
* `EnergyOn.eq_resolvent` : **`T X = g` on average has exactly one solution among the limits**, `X = R g`.

### `PhyslibColdAtoms.Scattering.EnergyOn`

An energy on a set of nice functions `D`, which `ι` puts into the space `H`: `T` is symmetric and at least `1`.

```lean
structure PhyslibColdAtoms.Scattering.EnergyOn.{u_1, u_2} (H : Type u_1) [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (D : Type u_2) [AddCommGroup D] [Module ℂ D] : Type (max u_1 u_2)
```

Definition:

```lean
structure EnergyOn (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (D : Type*) [AddCommGroup D] [Module ℂ D] where
  /-- A nice function as a vector. -/
  ι : D →ₗ[ℂ] H
  /-- The energy operator on nice functions. -/
  T : D →ₗ[ℂ] H
  symm : ∀ z w, ⟪T z, ι w⟫_ℂ = ⟪ι z, T w⟫_ℂ
  ge_one : ∀ z, ‖ι z‖ ^ 2 ≤ (⟪T z, ι z⟫_ℂ).re
  dense : DenseRange ι
  inj : Function.Injective ι
```

### `PhyslibColdAtoms.Scattering.EnergyOn.energy`

The energy of a nice function.

```lean
def PhyslibColdAtoms.Scattering.EnergyOn.energy.{u_1, u_2} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {D : Type u_2} [AddCommGroup D] [Module ℂ D]
  (E : PhyslibColdAtoms.Scattering.EnergyOn H D) (z : D) : ℝ
```

Definition:

```lean
def energy (z : D) : ℝ := (⟪E.T z, E.ι z⟫_ℂ).re
```

### `PhyslibColdAtoms.Scattering.EnergyOn.IsLimit`

Limits of nice functions in the energy norm.

```lean
def PhyslibColdAtoms.Scattering.EnergyOn.IsLimit.{u_1, u_2} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {D : Type u_2} [AddCommGroup D] [Module ℂ D]
  (E : PhyslibColdAtoms.Scattering.EnergyOn H D) (X : H) : Prop
```

Definition:

```lean
def IsLimit (X : H) : Prop :=
  ∃ z : ℕ → D, Tendsto (fun n => E.ι (z n)) atTop (𝓝 X) ∧
    ∀ ε, 0 < ε → ∃ N, ∀ n, N ≤ n → ∀ m, N ≤ m → E.energy (z n - z m) ≤ ε
```

### `PhyslibColdAtoms.Scattering.EnergyOn.Space`

The nice functions with the energy norm.

```lean
def PhyslibColdAtoms.Scattering.EnergyOn.Space.{u_1, u_2} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {D : Type u_2} [AddCommGroup D] [Module ℂ D] :
  PhyslibColdAtoms.Scattering.EnergyOn H D → Type u_2
```

Definition:

```lean
def Space (_ : EnergyOn H D) : Type _ := D
```

### `PhyslibColdAtoms.Scattering.EnergyOn.instAddCommGroupSpace`

```lean
instance PhyslibColdAtoms.Scattering.EnergyOn.instAddCommGroupSpace.{u_1, u_2} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Type u_2} [AddCommGroup D] [Module ℂ D]
  (E : PhyslibColdAtoms.Scattering.EnergyOn H D) : AddCommGroup E.Space
```

Definition:

```lean
instance : AddCommGroup E.Space := inferInstanceAs (AddCommGroup D)
```

### `PhyslibColdAtoms.Scattering.EnergyOn.instModuleComplexSpace`

```lean
instance PhyslibColdAtoms.Scattering.EnergyOn.instModuleComplexSpace.{u_1, u_2} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Type u_2} [AddCommGroup D] [Module ℂ D]
  (E : PhyslibColdAtoms.Scattering.EnergyOn H D) : Module ℂ E.Space
```

Definition:

```lean
instance : Module ℂ E.Space := inferInstanceAs (Module ℂ D)
```

### `PhyslibColdAtoms.Scattering.EnergyOn.toH`

`ι` and `T` on the nice functions with the energy norm.

```lean
def PhyslibColdAtoms.Scattering.EnergyOn.toH.{u_1, u_2} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {D : Type u_2} [AddCommGroup D] [Module ℂ D]
  (E : PhyslibColdAtoms.Scattering.EnergyOn H D) : E.Space →ₗ[ℂ] H
```

Definition:

```lean
def toH : E.Space →ₗ[ℂ] H := E.ι
```

### `PhyslibColdAtoms.Scattering.EnergyOn.act`

`T` on the nice functions with the energy norm.

```lean
def PhyslibColdAtoms.Scattering.EnergyOn.act.{u_1, u_2} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {D : Type u_2} [AddCommGroup D] [Module ℂ D]
  (E : PhyslibColdAtoms.Scattering.EnergyOn H D) : E.Space →ₗ[ℂ] H
```

Definition:

```lean
def act : E.Space →ₗ[ℂ] H := E.T
```

### `PhyslibColdAtoms.Scattering.EnergyOn.act_symm`

```lean
theorem PhyslibColdAtoms.Scattering.EnergyOn.act_symm.{u_1, u_2} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {D : Type u_2} [AddCommGroup D] [Module ℂ D]
  (E : PhyslibColdAtoms.Scattering.EnergyOn H D) (z w : E.Space) :
  inner ℂ (E.act z) (E.toH w) = inner ℂ (E.toH z) (E.act w)
```

### `PhyslibColdAtoms.Scattering.EnergyOn.act_ge_one`

```lean
theorem PhyslibColdAtoms.Scattering.EnergyOn.act_ge_one.{u_1, u_2} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {D : Type u_2} [AddCommGroup D] [Module ℂ D]
  (E : PhyslibColdAtoms.Scattering.EnergyOn H D) (z : E.Space) :
  ‖E.toH z‖ ^ 2 ≤ (inner ℂ (E.act z) (E.toH z)).re
```

### `PhyslibColdAtoms.Scattering.EnergyOn.toH_injective`

```lean
theorem PhyslibColdAtoms.Scattering.EnergyOn.toH_injective.{u_1, u_2} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {D : Type u_2} [AddCommGroup D] [Module ℂ D]
  (E : PhyslibColdAtoms.Scattering.EnergyOn H D) : Function.Injective ⇑E.toH
```

### `PhyslibColdAtoms.Scattering.EnergyOn.core`

The inner product from the energy.

```lean
def PhyslibColdAtoms.Scattering.EnergyOn.core.{u_1, u_2} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {D : Type u_2} [AddCommGroup D] [Module ℂ D]
  (E : PhyslibColdAtoms.Scattering.EnergyOn H D) : InnerProductSpace.Core ℂ E.Space
```

Definition:

```lean
@[reducible] noncomputable def core : InnerProductSpace.Core ℂ E.Space where
  inner z w := ⟪E.act z, E.toH w⟫_ℂ
  conj_inner_symm z w := by rw [inner_conj_symm, E.act_symm]
  re_inner_nonneg z := (sq_nonneg _).trans (E.act_ge_one z)
  add_left x y z := by rw [map_add, inner_add_left]
  smul_left x y r := by rw [map_smul, inner_smul_left]
  definite x h := by
    have h1 := E.act_ge_one x
    rw [h] at h1
    have h3 : ‖E.toH x‖ = 0 := by simpa using le_antisymm h1 (sq_nonneg _)
    exact E.toH_injective (by rw [norm_eq_zero.1 h3, map_zero])
```

### `PhyslibColdAtoms.Scattering.EnergyOn.instNormedAddCommGroupSpace`

```lean
instance PhyslibColdAtoms.Scattering.EnergyOn.instNormedAddCommGroupSpace.{u_1, u_2} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Type u_2} [AddCommGroup D] [Module ℂ D]
  (E : PhyslibColdAtoms.Scattering.EnergyOn H D) : NormedAddCommGroup E.Space
```

Definition:

```lean
noncomputable instance : NormedAddCommGroup E.Space := E.core.toNormedAddCommGroup
```

### `PhyslibColdAtoms.Scattering.EnergyOn.instInnerProductSpaceComplexSpace`

```lean
instance PhyslibColdAtoms.Scattering.EnergyOn.instInnerProductSpaceComplexSpace.{u_1, u_2} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Type u_2} [AddCommGroup D] [Module ℂ D]
  (E : PhyslibColdAtoms.Scattering.EnergyOn H D) : InnerProductSpace ℂ E.Space
```

Definition:

```lean
noncomputable instance : InnerProductSpace ℂ E.Space := InnerProductSpace.ofCore E.core.toCore
```

### `PhyslibColdAtoms.Scattering.EnergyOn.inner_def`

```lean
theorem PhyslibColdAtoms.Scattering.EnergyOn.inner_def.{u_1, u_2} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {D : Type u_2} [AddCommGroup D] [Module ℂ D]
  (E : PhyslibColdAtoms.Scattering.EnergyOn H D) (z w : E.Space) :
  inner ℂ z w = inner ℂ (E.act z) (E.toH w)
```

### `PhyslibColdAtoms.Scattering.EnergyOn.energy_eq`

```lean
theorem PhyslibColdAtoms.Scattering.EnergyOn.energy_eq.{u_1, u_2} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {D : Type u_2} [AddCommGroup D] [Module ℂ D]
  (E : PhyslibColdAtoms.Scattering.EnergyOn H D) (z : E.Space) : E.energy z = ‖z‖ ^ 2
```

### `PhyslibColdAtoms.Scattering.EnergyOn.incl`

The nice functions with the energy norm, put into `H`.

```lean
def PhyslibColdAtoms.Scattering.EnergyOn.incl.{u_1, u_2} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {D : Type u_2} [AddCommGroup D] [Module ℂ D]
  (E : PhyslibColdAtoms.Scattering.EnergyOn H D) : E.Space →L[ℂ] H
```

Definition:

```lean
noncomputable def incl : E.Space →L[ℂ] H :=
  E.toH.mkContinuous 1 fun z => by
    rw [one_mul]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [← energy_eq]; exact E.act_ge_one z
```

### `PhyslibColdAtoms.Scattering.EnergyOn.incl_apply`

```lean
theorem PhyslibColdAtoms.Scattering.EnergyOn.incl_apply.{u_1, u_2} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {D : Type u_2} [AddCommGroup D] [Module ℂ D]
  (E : PhyslibColdAtoms.Scattering.EnergyOn H D) (z : E.Space) : E.incl z = E.toH z
```

### `PhyslibColdAtoms.Scattering.EnergyOn.incl'`

The completed energy space, put into `H`.

```lean
def PhyslibColdAtoms.Scattering.EnergyOn.incl'.{u_1, u_2} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {D : Type u_2} [AddCommGroup D] [Module ℂ D]
  (E : PhyslibColdAtoms.Scattering.EnergyOn H D) [CompleteSpace H] :
  UniformSpace.Completion E.Space →L[ℂ] H
```

Definition:

```lean
noncomputable def incl' : UniformSpace.Completion E.Space →L[ℂ] H :=
  E.incl.extend (UniformSpace.Completion.toComplL : E.Space →L[ℂ] UniformSpace.Completion E.Space)
```

### `PhyslibColdAtoms.Scattering.EnergyOn.incl'_coe`

```lean
theorem PhyslibColdAtoms.Scattering.EnergyOn.incl'_coe.{u_1, u_2} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {D : Type u_2} [AddCommGroup D] [Module ℂ D]
  (E : PhyslibColdAtoms.Scattering.EnergyOn H D) [CompleteSpace H] (z : E.Space) :
  E.incl' ↑z = E.toH z
```

Hypotheses:

- `[CompleteSpace H]`

### `PhyslibColdAtoms.Scattering.EnergyOn.resolvent`

**The inverse of the energy operator**, on all of `H`.

```lean
def PhyslibColdAtoms.Scattering.EnergyOn.resolvent.{u_1, u_2} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {D : Type u_2} [AddCommGroup D] [Module ℂ D]
  (E : PhyslibColdAtoms.Scattering.EnergyOn H D) [CompleteSpace H] : H →L[ℂ] H
```

Definition:

```lean
noncomputable def resolvent : H →L[ℂ] H := E.incl' ∘L ContinuousLinearMap.adjoint E.incl'
```

### `PhyslibColdAtoms.Scattering.EnergyOn.adjoint_act`

The adjoint of the inclusion inverts `T`.

```lean
theorem PhyslibColdAtoms.Scattering.EnergyOn.adjoint_act.{u_1, u_2} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {D : Type u_2} [AddCommGroup D] [Module ℂ D]
  (E : PhyslibColdAtoms.Scattering.EnergyOn H D) [CompleteSpace H] (z : E.Space) :
  (ContinuousLinearMap.adjoint E.incl') (E.act z) = ↑z
```

Hypotheses:

- `[CompleteSpace H]`

### `PhyslibColdAtoms.Scattering.EnergyOn.resolvent_act`

```lean
theorem PhyslibColdAtoms.Scattering.EnergyOn.resolvent_act.{u_1, u_2} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {D : Type u_2} [AddCommGroup D] [Module ℂ D]
  (E : PhyslibColdAtoms.Scattering.EnergyOn H D) [CompleteSpace H] (z : E.Space) :
  E.resolvent (E.act z) = E.toH z
```

Hypotheses:

- `[CompleteSpace H]`

### `PhyslibColdAtoms.Scattering.EnergyOn.resolvent_T`

```lean
theorem PhyslibColdAtoms.Scattering.EnergyOn.resolvent_T.{u_1, u_2} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {D : Type u_2} [AddCommGroup D] [Module ℂ D]
  (E : PhyslibColdAtoms.Scattering.EnergyOn H D) [CompleteSpace H] (z : D) :
  E.resolvent (E.T z) = E.ι z
```

Hypotheses:

- `[CompleteSpace H]`

### `PhyslibColdAtoms.Scattering.EnergyOn.resolvent_symm`

```lean
theorem PhyslibColdAtoms.Scattering.EnergyOn.resolvent_symm.{u_1, u_2} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {D : Type u_2} [AddCommGroup D] [Module ℂ D]
  (E : PhyslibColdAtoms.Scattering.EnergyOn H D) [CompleteSpace H] (x y : H) :
  inner ℂ (E.resolvent x) y = inner ℂ x (E.resolvent y)
```

Hypotheses:

- `[CompleteSpace H]`

### `PhyslibColdAtoms.Scattering.EnergyOn.isSelfAdjoint_resolvent`

```lean
theorem PhyslibColdAtoms.Scattering.EnergyOn.isSelfAdjoint_resolvent.{u_1, u_2} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Type u_2} [AddCommGroup D] [Module ℂ D]
  (E : PhyslibColdAtoms.Scattering.EnergyOn H D) [CompleteSpace H] : IsSelfAdjoint E.resolvent
```

Hypotheses:

- `[CompleteSpace H]`

### `PhyslibColdAtoms.Scattering.EnergyOn.denseRange_resolvent`

```lean
theorem PhyslibColdAtoms.Scattering.EnergyOn.denseRange_resolvent.{u_1, u_2} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Type u_2} [AddCommGroup D] [Module ℂ D]
  (E : PhyslibColdAtoms.Scattering.EnergyOn H D) [CompleteSpace H] : DenseRange ⇑E.resolvent
```

Hypotheses:

- `[CompleteSpace H]`

### `PhyslibColdAtoms.Scattering.EnergyOn.resolvent_injective`

```lean
theorem PhyslibColdAtoms.Scattering.EnergyOn.resolvent_injective.{u_1, u_2} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Type u_2} [AddCommGroup D] [Module ℂ D]
  (E : PhyslibColdAtoms.Scattering.EnergyOn H D) [CompleteSpace H] : Function.Injective ⇑E.resolvent
```

Hypotheses:

- `[CompleteSpace H]`

### `PhyslibColdAtoms.Scattering.EnergyOn.isLimit_iff`

A limit of nice functions in the energy norm comes from the completed energy space.

```lean
theorem PhyslibColdAtoms.Scattering.EnergyOn.isLimit_iff.{u_1, u_2} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {D : Type u_2} [AddCommGroup D] [Module ℂ D]
  (E : PhyslibColdAtoms.Scattering.EnergyOn H D) [CompleteSpace H] (X : H) :
  E.IsLimit X ↔ X ∈ Set.range ⇑E.incl'
```

Hypotheses:

- `[CompleteSpace H]`

### `PhyslibColdAtoms.Scattering.EnergyOn.isLimit_resolvent`

```lean
theorem PhyslibColdAtoms.Scattering.EnergyOn.isLimit_resolvent.{u_1, u_2} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Type u_2} [AddCommGroup D] [Module ℂ D]
  (E : PhyslibColdAtoms.Scattering.EnergyOn H D) [CompleteSpace H] (g : H) :
  E.IsLimit (E.resolvent g)
```

Hypotheses:

- `[CompleteSpace H]`

### `PhyslibColdAtoms.Scattering.EnergyOn.eq_resolvent`

**The equation `T X = g` on average has one solution among the limits**, the one of the resolvent.

```lean
theorem PhyslibColdAtoms.Scattering.EnergyOn.eq_resolvent.{u_1, u_2} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {D : Type u_2} [AddCommGroup D] [Module ℂ D]
  (E : PhyslibColdAtoms.Scattering.EnergyOn H D) [CompleteSpace H] {X g : H} (hX : E.IsLimit X)
  (h : ∀ (z : D), inner ℂ (E.T z) X = inner ℂ (E.ι z) g) : X = E.resolvent g
```

Hypotheses:

- `[CompleteSpace H]`
- `hX : E.IsLimit X`
- `h : ∀ (z : D), inner ℂ (E.T z) X = inner ℂ (E.ι z) g`
