# An integral equation with a kernel that depends smoothly on a parameter

Module `PhyslibColdAtoms.Scattering.VolterraSlopes`, source [`PhyslibColdAtoms/Scattering/VolterraSlopes.lean`](../../../PhyslibColdAtoms/Scattering/VolterraSlopes.lean).

## Overview

The two factors of a partial wave obey `x(r) = x₀ + ∫_a^r m(s) x(s) ds` along the tail of the potential, and `x₀` and the kernel
`m` depend on the wave number. If the kernel is a smooth function of the wave number with values in the integrable functions, so
is the limit of `x` far away.

## Key results

* `accum`, `total` : the integral up to `r`, and the whole one, as bilinear maps.
* `farValue` : the limit of the solution, for a kernel with an integral below `1`; `tendsto_farValue` : that it is the limit.
* `contDiffAt_farValue` : **it depends smoothly on a parameter**.
* `farValue_slopes` : bounds of its first two slopes.

### `PhyslibColdAtoms.Scattering.Volterra.Kernel`

The integrable kernels beyond `a`.

```lean
abbrev PhyslibColdAtoms.Scattering.Volterra.Kernel.{u_2} (E : Type u_2) [NormedAddCommGroup E]
  [NormedSpace ℝ E] (a : ℝ) :
  AddSubgroup (ℝ →ₘ[MeasureTheory.volume.restrict (Set.Ioi a)] E →L[ℝ] E)
```

Definition:

```lean
noncomputable abbrev Kernel (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (a : ℝ) := Lp (E →L[ℝ] E) 1 (volume.restrict (Ioi a))
```

### `PhyslibColdAtoms.Scattering.Volterra.integrable_apply`

```lean
theorem PhyslibColdAtoms.Scattering.Volterra.integrable_apply.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {a : ℝ} (m : ↥(PhyslibColdAtoms.Scattering.Volterra.Kernel E a))
  (x : BoundedContinuousFunction ℝ E) :
  MeasureTheory.IntegrableOn (fun s => (↑↑m s) (x s)) (Set.Ioi a) MeasureTheory.volume
```

### `PhyslibColdAtoms.Scattering.Volterra.accumFun`

The integral of the kernel times a function, up to `r`.

```lean
def PhyslibColdAtoms.Scattering.Volterra.accumFun.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {a : ℝ} (m : ↥(PhyslibColdAtoms.Scattering.Volterra.Kernel E a))
  (x : BoundedContinuousFunction ℝ E) (r : ℝ) : E
```

Definition:

```lean
noncomputable def accumFun (m : Kernel E a) (x : ℝ →ᵇ E) (r : ℝ) : E := ∫ s in a..r, (Ioi a).indicator (fun s => m s (x s)) s
```

### `PhyslibColdAtoms.Scattering.Volterra.integrable_indicator`

```lean
theorem PhyslibColdAtoms.Scattering.Volterra.integrable_indicator.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {a : ℝ}
  (m : ↥(PhyslibColdAtoms.Scattering.Volterra.Kernel E a)) (x : BoundedContinuousFunction ℝ E) :
  MeasureTheory.Integrable ((Set.Ioi a).indicator fun s => (↑↑m s) (x s)) MeasureTheory.volume
```

### `PhyslibColdAtoms.Scattering.Volterra.integral_norm_apply_le`

```lean
theorem PhyslibColdAtoms.Scattering.Volterra.integral_norm_apply_le.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {a : ℝ}
  (m : ↥(PhyslibColdAtoms.Scattering.Volterra.Kernel E a)) (x : BoundedContinuousFunction ℝ E) :
  ∫ (s : ℝ) in Set.Ioi a, ‖(↑↑m s) (x s)‖ ≤ ‖m‖ * ‖x‖
```

### `PhyslibColdAtoms.Scattering.Volterra.norm_accumFun_le`

```lean
theorem PhyslibColdAtoms.Scattering.Volterra.norm_accumFun_le.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {a : ℝ} (m : ↥(PhyslibColdAtoms.Scattering.Volterra.Kernel E a))
  (x : BoundedContinuousFunction ℝ E) (r : ℝ) :
  ‖PhyslibColdAtoms.Scattering.Volterra.accumFun m x r‖ ≤ ‖m‖ * ‖x‖
```

### `PhyslibColdAtoms.Scattering.Volterra.continuous_accumFun`

```lean
theorem PhyslibColdAtoms.Scattering.Volterra.continuous_accumFun.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {a : ℝ} (m : ↥(PhyslibColdAtoms.Scattering.Volterra.Kernel E a))
  (x : BoundedContinuousFunction ℝ E) :
  Continuous (PhyslibColdAtoms.Scattering.Volterra.accumFun m x)
```

### `PhyslibColdAtoms.Scattering.Volterra.ae_add`

```lean
theorem PhyslibColdAtoms.Scattering.Volterra.ae_add.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {a : ℝ} (m m' : ↥(PhyslibColdAtoms.Scattering.Volterra.Kernel E a)) :
  ∀ᵐ (s : ℝ) ∂MeasureTheory.volume.restrict (Set.Ioi a), ↑↑(m + m') s = ↑↑m s + ↑↑m' s
```

### `PhyslibColdAtoms.Scattering.Volterra.ae_smul`

```lean
theorem PhyslibColdAtoms.Scattering.Volterra.ae_smul.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {a : ℝ} (c : ℝ) (m : ↥(PhyslibColdAtoms.Scattering.Volterra.Kernel E a)) :
  ∀ᵐ (s : ℝ) ∂MeasureTheory.volume.restrict (Set.Ioi a), ↑↑(c • m) s = c • ↑↑m s
```

### `PhyslibColdAtoms.Scattering.Volterra.accum`

**The integral up to `r`** as a bilinear map of the kernel and the function.

```lean
def PhyslibColdAtoms.Scattering.Volterra.accum.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {a : ℝ} :
  ↥(PhyslibColdAtoms.Scattering.Volterra.Kernel E a) →L[ℝ]
    BoundedContinuousFunction ℝ E →L[ℝ] BoundedContinuousFunction ℝ E
```

Definition:

```lean
noncomputable def accum : Kernel E a →L[ℝ] (ℝ →ᵇ E) →L[ℝ] (ℝ →ᵇ E) :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ (fun (m : Kernel E a) (x : ℝ →ᵇ E) =>
      BoundedContinuousFunction.ofNormedAddCommGroup (accumFun m x) (continuous_accumFun m x) (‖m‖ * ‖x‖) (norm_accumFun_le m x))
    (fun m m' x => by
      ext r
      change accumFun (m + m') x r = accumFun m x r + accumFun m' x r
      rw [accumFun, accumFun, accumFun, ← intervalIntegral.integral_add (integrable_indicator m x).intervalIntegrable
        (integrable_indicator m' x).intervalIntegrable]
      refine intervalIntegral.integral_congr_ae ?_
      have := ae_ind (f := fun s => (m + m') s (x s)) (g := fun s => m s (x s) + m' s (x s))
        ((ae_add m m').mono fun s hs => by rw [hs]; rfl)
      filter_upwards [this] with s hs _
      rw [hs, ind_add])
    (fun c m x => by
      ext r
      change accumFun (c • m) x r = c • accumFun m x r
      rw [accumFun, accumFun, ← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr_ae ?_
      have := ae_ind (f := fun s => (c • m) s (x s)) (g := fun s => c • m s (x s)) ((ae_smul c m).mono fun s hs => by rw [hs]; rfl)
      filter_upwards [this] with s hs _
      rw [hs, ind_smul])
    (fun m x y => by
      ext r
      change accumFun m (x + y) r = accumFun m x r + accumFun m y r
      rw [accumFun, accumFun, accumFun, ← intervalIntegral.integral_add (integrable_indicator m x).intervalIntegrable
        (integrable_indicator m y).intervalIntegrable]
      refine intervalIntegral.integral_congr fun s _ => ?_
      rw [← ind_add]
      congr 1; funext s; exact map_add _ _ _)
    (fun c m x => by
      ext r
      change accumFun m (c • x) r = c • accumFun m x r
      rw [accumFun, accumFun, ← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr fun s _ => ?_
      rw [← ind_smul]
      congr 1; funext s; exact map_smul _ _ _)) 1 fun m x => by
    rw [one_mul]
    exact (BoundedContinuousFunction.norm_le (by positivity)).2 fun r => norm_accumFun_le m x r
```

### `PhyslibColdAtoms.Scattering.Volterra.total`

**The whole integral** as a bilinear map.

```lean
def PhyslibColdAtoms.Scattering.Volterra.total.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {a : ℝ} :
  ↥(PhyslibColdAtoms.Scattering.Volterra.Kernel E a) →L[ℝ] BoundedContinuousFunction ℝ E →L[ℝ] E
```

Definition:

```lean
noncomputable def total : Kernel E a →L[ℝ] (ℝ →ᵇ E) →L[ℝ] E :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ (fun (m : Kernel E a) (x : ℝ →ᵇ E) => ∫ s in Ioi a, m s (x s))
    (fun m m' x => by
      rw [← integral_add (integrable_apply m x) (integrable_apply m' x)]
      exact integral_congr_ae ((ae_add m m').mono fun s hs => by simp only [hs]; rfl))
    (fun c m x => by
      rw [← integral_smul]
      exact integral_congr_ae ((ae_smul c m).mono fun s hs => by simp only [hs]; rfl))
    (fun m x y => by
      rw [← integral_add (integrable_apply m x) (integrable_apply m y)]
      simp)
    (fun c m x => by
      rw [← integral_smul]
      simp)) 1 fun m x => by
    rw [one_mul]
    exact (norm_integral_le_integral_norm _).trans (integral_norm_apply_le m x)
```

### `PhyslibColdAtoms.Scattering.Volterra.accum_apply`

```lean
theorem PhyslibColdAtoms.Scattering.Volterra.accum_apply.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {a : ℝ} (m : ↥(PhyslibColdAtoms.Scattering.Volterra.Kernel E a))
  (x : BoundedContinuousFunction ℝ E) (r : ℝ) :
  ((PhyslibColdAtoms.Scattering.Volterra.accum m) x) r =
    PhyslibColdAtoms.Scattering.Volterra.accumFun m x r
```

### `PhyslibColdAtoms.Scattering.Volterra.total_apply`

```lean
theorem PhyslibColdAtoms.Scattering.Volterra.total_apply.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {a : ℝ} (m : ↥(PhyslibColdAtoms.Scattering.Volterra.Kernel E a))
  (x : BoundedContinuousFunction ℝ E) :
  (PhyslibColdAtoms.Scattering.Volterra.total m) x = ∫ (s : ℝ) in Set.Ioi a, (↑↑m s) (x s)
```

### `PhyslibColdAtoms.Scattering.Volterra.norm_accum_le`

```lean
theorem PhyslibColdAtoms.Scattering.Volterra.norm_accum_le.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {a : ℝ} (m : ↥(PhyslibColdAtoms.Scattering.Volterra.Kernel E a))
  (x : BoundedContinuousFunction ℝ E) :
  ‖(PhyslibColdAtoms.Scattering.Volterra.accum m) x‖ ≤ ‖m‖ * ‖x‖
```

### `PhyslibColdAtoms.Scattering.Volterra.norm_accum_le'`

```lean
theorem PhyslibColdAtoms.Scattering.Volterra.norm_accum_le'.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {a : ℝ} (m : ↥(PhyslibColdAtoms.Scattering.Volterra.Kernel E a)) :
  ‖PhyslibColdAtoms.Scattering.Volterra.accum m‖ ≤ ‖m‖
```

### `PhyslibColdAtoms.Scattering.Volterra.norm_total_le`

```lean
theorem PhyslibColdAtoms.Scattering.Volterra.norm_total_le.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {a : ℝ} (m : ↥(PhyslibColdAtoms.Scattering.Volterra.Kernel E a))
  (x : BoundedContinuousFunction ℝ E) :
  ‖(PhyslibColdAtoms.Scattering.Volterra.total m) x‖ ≤ ‖m‖ * ‖x‖
```

### `PhyslibColdAtoms.Scattering.Volterra.solution`

The solution of `x = x₀ + ∫ m x`.

```lean
def PhyslibColdAtoms.Scattering.Volterra.solution.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {a : ℝ} (m : ↥(PhyslibColdAtoms.Scattering.Volterra.Kernel E a)) (x₀ : E) :
  BoundedContinuousFunction ℝ E
```

Definition:

```lean
noncomputable def solution (m : Kernel E a) (x₀ : E) : ℝ →ᵇ E :=
  Ring.inverse (1 - accum m) (BoundedContinuousFunction.const ℝ x₀)
```

### `PhyslibColdAtoms.Scattering.Volterra.farValue`

**The value of the solution far away.**

```lean
def PhyslibColdAtoms.Scattering.Volterra.farValue.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {a : ℝ} (m : ↥(PhyslibColdAtoms.Scattering.Volterra.Kernel E a)) (x₀ : E) : E
```

Definition:

```lean
noncomputable def farValue (m : Kernel E a) (x₀ : E) : E := x₀ + total m (solution m x₀)
```

### `PhyslibColdAtoms.Scattering.Volterra.isUnit_one_sub`

```lean
theorem PhyslibColdAtoms.Scattering.Volterra.isUnit_one_sub.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E] {a : ℝ}
  {m : ↥(PhyslibColdAtoms.Scattering.Volterra.Kernel E a)} (hm : ‖m‖ < 1) :
  IsUnit (1 - PhyslibColdAtoms.Scattering.Volterra.accum m)
```

Hypotheses:

- `[CompleteSpace E]`
- `hm : ‖m‖ < 1`

### `PhyslibColdAtoms.Scattering.Volterra.solution_eq`

```lean
theorem PhyslibColdAtoms.Scattering.Volterra.solution_eq.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E] {a : ℝ}
  {m : ↥(PhyslibColdAtoms.Scattering.Volterra.Kernel E a)} (hm : ‖m‖ < 1) (x₀ : E) :
  PhyslibColdAtoms.Scattering.Volterra.solution m x₀ =
    BoundedContinuousFunction.const ℝ x₀ +
      (PhyslibColdAtoms.Scattering.Volterra.accum m)
        (PhyslibColdAtoms.Scattering.Volterra.solution m x₀)
```

Hypotheses:

- `[CompleteSpace E]`
- `hm : ‖m‖ < 1`

### `PhyslibColdAtoms.Scattering.Volterra.solution_unique`

```lean
theorem PhyslibColdAtoms.Scattering.Volterra.solution_unique.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E] {a : ℝ}
  {m : ↥(PhyslibColdAtoms.Scattering.Volterra.Kernel E a)} (hm : ‖m‖ < 1) {x₀ : E}
  {x : BoundedContinuousFunction ℝ E}
  (hx :
    x = BoundedContinuousFunction.const ℝ x₀ + (PhyslibColdAtoms.Scattering.Volterra.accum m) x) :
  x = PhyslibColdAtoms.Scattering.Volterra.solution m x₀
```

Hypotheses:

- `[CompleteSpace E]`
- `hm : ‖m‖ < 1`
- `hx : x = BoundedContinuousFunction.const ℝ x₀ + (PhyslibColdAtoms.Scattering.Volterra.accum m) x`

### `PhyslibColdAtoms.Scattering.Volterra.tendsto_accumFun`

```lean
theorem PhyslibColdAtoms.Scattering.Volterra.tendsto_accumFun.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {a : ℝ} (m : ↥(PhyslibColdAtoms.Scattering.Volterra.Kernel E a))
  (x : BoundedContinuousFunction ℝ E) :
  Filter.Tendsto (PhyslibColdAtoms.Scattering.Volterra.accumFun m x) Filter.atTop
    (nhds ((PhyslibColdAtoms.Scattering.Volterra.total m) x))
```

### `PhyslibColdAtoms.Scattering.Volterra.tendsto_farValue`

**A bounded solution of the integral equation tends to `farValue`.**

```lean
theorem PhyslibColdAtoms.Scattering.Volterra.tendsto_farValue.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E] {a : ℝ}
  {m : ↥(PhyslibColdAtoms.Scattering.Volterra.Kernel E a)} (hm : ‖m‖ < 1) {x₀ : E} {x : ℝ → E}
  (hc : ContinuousOn x (Set.Ici a)) {B : ℝ} (hB : ∀ (r : ℝ), a ≤ r → ‖x r‖ ≤ B)
  (hx : ∀ (r : ℝ), a ≤ r → x r = x₀ + ∫ (s : ℝ) in a..r, (↑↑m s) (x s)) :
  Filter.Tendsto x Filter.atTop (nhds (PhyslibColdAtoms.Scattering.Volterra.farValue m x₀))
```

Hypotheses:

- `[CompleteSpace E]`
- `hm : ‖m‖ < 1`
- `hc : ContinuousOn x (Set.Ici a)`
- `hB : ∀ (r : ℝ), a ≤ r → ‖x r‖ ≤ B`
- `hx : ∀ (r : ℝ), a ≤ r → x r = x₀ + ∫ (s : ℝ) in a..r, (↑↑m s) (x s)`

## Dependence on a parameter

### `PhyslibColdAtoms.Scattering.Volterra.constL`

The constants as a linear map.

```lean
def PhyslibColdAtoms.Scattering.Volterra.constL.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] : E →L[ℝ] BoundedContinuousFunction ℝ E
```

Definition:

```lean
noncomputable def constL : E →L[ℝ] (ℝ →ᵇ E) :=
  LinearMap.mkContinuous { toFun := BoundedContinuousFunction.const ℝ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } 1
    fun x => by rw [one_mul]; exact BoundedContinuousFunction.norm_const_le x
```

### `PhyslibColdAtoms.Scattering.Volterra.constL_apply`

```lean
theorem PhyslibColdAtoms.Scattering.Volterra.constL_apply.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] (x : E) :
  PhyslibColdAtoms.Scattering.Volterra.constL x = BoundedContinuousFunction.const ℝ x
```

### `PhyslibColdAtoms.Scattering.Volterra.norm_constL_le`

```lean
theorem PhyslibColdAtoms.Scattering.Volterra.norm_constL_le.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] (x : E) : ‖PhyslibColdAtoms.Scattering.Volterra.constL x‖ ≤ ‖x‖
```

### `PhyslibColdAtoms.Scattering.Volterra.contDiffAt_solution`

```lean
theorem PhyslibColdAtoms.Scattering.Volterra.contDiffAt_solution.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E] {a : ℝ}
  {m : ℝ → ↥(PhyslibColdAtoms.Scattering.Volterra.Kernel E a)} {x₀ : ℝ → E} {k₀ : ℝ}
  {n : WithTop ℕ∞} (hm : ContDiffAt ℝ n m k₀) (hx : ContDiffAt ℝ n x₀ k₀) (h1 : ‖m k₀‖ < 1) :
  ContDiffAt ℝ n (fun k => PhyslibColdAtoms.Scattering.Volterra.solution (m k) (x₀ k)) k₀
```

Hypotheses:

- `[CompleteSpace E]`
- `hm : ContDiffAt ℝ n m k₀`
- `hx : ContDiffAt ℝ n x₀ k₀`
- `h1 : ‖m k₀‖ < 1`

### `PhyslibColdAtoms.Scattering.Volterra.contDiffAt_farValue`

**The value far away depends smoothly on the parameter.**

```lean
theorem PhyslibColdAtoms.Scattering.Volterra.contDiffAt_farValue.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E] {a : ℝ}
  {m : ℝ → ↥(PhyslibColdAtoms.Scattering.Volterra.Kernel E a)} {x₀ : ℝ → E} {k₀ : ℝ}
  {n : WithTop ℕ∞} (hm : ContDiffAt ℝ n m k₀) (hx : ContDiffAt ℝ n x₀ k₀) (h1 : ‖m k₀‖ < 1) :
  ContDiffAt ℝ n (fun k => PhyslibColdAtoms.Scattering.Volterra.farValue (m k) (x₀ k)) k₀
```

Hypotheses:

- `[CompleteSpace E]`
- `hm : ContDiffAt ℝ n m k₀`
- `hx : ContDiffAt ℝ n x₀ k₀`
- `h1 : ‖m k₀‖ < 1`

### `PhyslibColdAtoms.Scattering.Volterra.farValue_slopes`

**Bounds of the first two slopes**: with an integral `μ ≤ 1/2` of the kernel, the value far away differs from `x₀` by a
function with the bound `48 μ X` and the same scale.

```lean
theorem PhyslibColdAtoms.Scattering.Volterra.farValue_slopes.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E] {a : ℝ}
  {m : ℝ → ↥(PhyslibColdAtoms.Scattering.Volterra.Kernel E a)} {x₀ : ℝ → E} {k₀ μ X L : ℝ}
  (hL : 0 ≤ L) (hm : PhyslibColdAtoms.Scattering.SlopesLe m k₀ μ L) (hμ : μ ≤ 1 / 2)
  (hx : PhyslibColdAtoms.Scattering.SlopesLe x₀ k₀ X L) :
  PhyslibColdAtoms.Scattering.SlopesLe
    (fun k =>
      (PhyslibColdAtoms.Scattering.Volterra.total (m k))
        (PhyslibColdAtoms.Scattering.Volterra.solution (m k) (x₀ k)))
    k₀ (48 * (μ * X)) L
```

Hypotheses:

- `[CompleteSpace E]`
- `hL : 0 ≤ L`
- `hm : PhyslibColdAtoms.Scattering.SlopesLe m k₀ μ L`
- `hμ : μ ≤ 1 / 2`
- `hx : PhyslibColdAtoms.Scattering.SlopesLe x₀ k₀ X L`
