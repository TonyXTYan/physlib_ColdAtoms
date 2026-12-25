# The energy of two atoms on test functions beyond the core

Module `PhyslibColdAtoms.Scattering.SpaceEnergy`, source [`PhyslibColdAtoms/Scattering/SpaceEnergy.lean`](../../../PhyslibColdAtoms/Scattering/SpaceEnergy.lean).

## Overview

The wave functions of the relative motion are the square-integrable functions beyond the hard core. On smooth
functions that are zero except on a bounded region beyond the core, the energy is `∫ |∇ζ|² + U |ζ|²`. Lifted by a
constant it is at least `∫ |ζ|²`, and these functions come close to every wave function. So the energy fits
`EnergySpace`.

## Key results

* `testFunctions`, `Waves` : the smooth functions beyond the core, and the wave functions.
* `integral_conj_laplacian` : integration by parts, `∫ f* Δg = -∫ ∇f* · ∇g`.
* `dense_test` : test functions come close to every wave function.
* `LongTail.energyOn` : **the energy of the two atoms**.

## Hypotheses

The potential is bounded beyond the core and depends on the distance alone.

### `PhyslibColdAtoms.Scattering.axis`

The unit vectors along the axes.

```lean
abbrev PhyslibColdAtoms.Scattering.axis (i : Fin 3) : PhyslibColdAtoms.Scattering.Space3
```

Definition:

```lean
noncomputable abbrev axis (i : Fin 3) : Space3 := EuclideanSpace.basisFun (Fin 3) ℝ i
```

### `PhyslibColdAtoms.Scattering.testFunctions`

The smooth complex functions on space that are zero except on a bounded region beyond the radius `c`.

```lean
def PhyslibColdAtoms.Scattering.testFunctions (c : ℝ) :
  Submodule ℂ (PhyslibColdAtoms.Scattering.Space3 → ℂ)
```

Definition:

```lean
def testFunctions (c : ℝ) : Submodule ℂ (Space3 → ℂ) where
  carrier := {ζ | ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ {x | c < ‖x‖}}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero, by simp [tsupport]⟩
  add_mem' := fun {f g} hf hg => ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, (tsupport_add f g).trans (union_subset hf.2.2 hg.2.2)⟩
  smul_mem' := fun a f hf => ⟨contDiff_const.smul hf.1, hf.2.1.smul_left (f := fun _ => a),
    (closure_mono (Function.support_const_smul_subset a f)).trans hf.2.2⟩
```

### `PhyslibColdAtoms.Scattering.laplacian_axes`

```lean
theorem PhyslibColdAtoms.Scattering.laplacian_axes (f : PhyslibColdAtoms.Scattering.Space3 → ℂ)
  (x : PhyslibColdAtoms.Scattering.Space3) :
  Laplacian.laplacian f x =
    ∑ i,
      ((fderiv ℝ (fderiv ℝ f) x) (PhyslibColdAtoms.Scattering.axis i))
        (PhyslibColdAtoms.Scattering.axis i)
```

### `PhyslibColdAtoms.Scattering.contDiff_along`

```lean
theorem PhyslibColdAtoms.Scattering.contDiff_along {f : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hf : ContDiff ℝ (↑⊤) f) (v : PhyslibColdAtoms.Scattering.Space3) :
  ContDiff ℝ ↑⊤ fun x => (fderiv ℝ f x) v
```

Hypotheses:

- `hf : ContDiff ℝ (↑⊤) f`

### `PhyslibColdAtoms.Scattering.compact_along`

```lean
theorem PhyslibColdAtoms.Scattering.compact_along {f : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hf : HasCompactSupport f) (v : PhyslibColdAtoms.Scattering.Space3) :
  HasCompactSupport fun x => (fderiv ℝ f x) v
```

Hypotheses:

- `hf : HasCompactSupport f`

### `PhyslibColdAtoms.Scattering.laplacian_axes'`

```lean
theorem PhyslibColdAtoms.Scattering.laplacian_axes' {f : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hf : ContDiff ℝ (↑⊤) f) (x : PhyslibColdAtoms.Scattering.Space3) :
  Laplacian.laplacian f x =
    ∑ i,
      (fderiv ℝ (fun y => (fderiv ℝ f y) (PhyslibColdAtoms.Scattering.axis i)) x)
        (PhyslibColdAtoms.Scattering.axis i)
```

Hypotheses:

- `hf : ContDiff ℝ (↑⊤) f`

### `PhyslibColdAtoms.Scattering.continuous_laplacian_smooth`

```lean
theorem PhyslibColdAtoms.Scattering.continuous_laplacian_smooth {f : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hf : ContDiff ℝ (↑⊤) f) : Continuous (Laplacian.laplacian f)
```

Hypotheses:

- `hf : ContDiff ℝ (↑⊤) f`

### `PhyslibColdAtoms.Scattering.laplacian_eq_zero_outside`

```lean
theorem PhyslibColdAtoms.Scattering.laplacian_eq_zero_outside {f : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  {x : PhyslibColdAtoms.Scattering.Space3} (hx : x ∉ tsupport f) : Laplacian.laplacian f x = 0
```

Hypotheses:

- `hx : x ∉ tsupport f`

### `PhyslibColdAtoms.Scattering.integral_conj_laplacian`

**Integration by parts** for the kinetic energy.

```lean
theorem PhyslibColdAtoms.Scattering.integral_conj_laplacian {f g : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hf : ContDiff ℝ (↑⊤) f) (hg : ContDiff ℝ (↑⊤) g) (hfc : HasCompactSupport f) :
  ∫ (x : PhyslibColdAtoms.Scattering.Space3), (starRingEnd ℂ) (f x) * Laplacian.laplacian g x =
    -∑ i,
        ∫ (x : PhyslibColdAtoms.Scattering.Space3),
          (starRingEnd ℂ) ((fderiv ℝ f x) (PhyslibColdAtoms.Scattering.axis i)) *
            (fderiv ℝ g x) (PhyslibColdAtoms.Scattering.axis i)
```

Hypotheses:

- `hf : ContDiff ℝ (↑⊤) f`
- `hg : ContDiff ℝ (↑⊤) g`
- `hfc : HasCompactSupport f`

## The space of wave functions beyond the core

### `PhyslibColdAtoms.Scattering.beyondCore`

The space beyond the radius `c`.

```lean
abbrev PhyslibColdAtoms.Scattering.beyondCore (c : ℝ) :
  MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3
```

Definition:

```lean
noncomputable abbrev beyondCore (c : ℝ) : Measure Space3 := volume.restrict {x | c < ‖x‖}
```

### `PhyslibColdAtoms.Scattering.Waves`

**The wave functions**: the square-integrable functions beyond the radius `c`.

```lean
abbrev PhyslibColdAtoms.Scattering.Waves (c : ℝ) : Type
```

Definition:

```lean
noncomputable abbrev Waves (c : ℝ) : Type := Lp ℂ 2 (beyondCore c)
```

### `PhyslibColdAtoms.Scattering.testFunctions_zero`

```lean
theorem PhyslibColdAtoms.Scattering.testFunctions_zero {c : ℝ}
  (ζ : ↥(PhyslibColdAtoms.Scattering.testFunctions c)) {x : PhyslibColdAtoms.Scattering.Space3}
  (hx : x ∉ {x | c < ‖x‖}) : ↑ζ x = 0
```

Hypotheses:

- `hx : x ∉ {x | c < ‖x‖}`

### `PhyslibColdAtoms.Scattering.memLp_test`

```lean
theorem PhyslibColdAtoms.Scattering.memLp_test {c : ℝ}
  (ζ : ↥(PhyslibColdAtoms.Scattering.testFunctions c)) :
  MeasureTheory.MemLp (↑ζ) 2 (PhyslibColdAtoms.Scattering.beyondCore c)
```

### `PhyslibColdAtoms.Scattering.energyOf`

`-Δζ + Wζ`.

```lean
def PhyslibColdAtoms.Scattering.energyOf (W : ℝ → ℝ) (ζ : PhyslibColdAtoms.Scattering.Space3 → ℂ)
  (x : PhyslibColdAtoms.Scattering.Space3) : ℂ
```

Definition:

```lean
noncomputable def energyOf (W : ℝ → ℝ) (ζ : Space3 → ℂ) (x : Space3) : ℂ := -(Δ ζ) x + W ‖x‖ * ζ x
```

### `PhyslibColdAtoms.Scattering.memLp_energyOf`

```lean
theorem PhyslibColdAtoms.Scattering.memLp_energyOf {c : ℝ} {W : ℝ → ℝ} {M : ℝ}
  (hW : PhyslibColdAtoms.Scattering.BoundedBy W M)
  (ζ : ↥(PhyslibColdAtoms.Scattering.testFunctions c)) :
  MeasureTheory.MemLp (PhyslibColdAtoms.Scattering.energyOf W ↑ζ) 2
    (PhyslibColdAtoms.Scattering.beyondCore c)
```

Hypotheses:

- `hW : PhyslibColdAtoms.Scattering.BoundedBy W M`

### `PhyslibColdAtoms.Scattering.inner_toLp`

```lean
theorem PhyslibColdAtoms.Scattering.inner_toLp {c : ℝ} {f g : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hf : MeasureTheory.MemLp f 2 (PhyslibColdAtoms.Scattering.beyondCore c))
  (hg : MeasureTheory.MemLp g 2 (PhyslibColdAtoms.Scattering.beyondCore c)) :
  inner ℂ (MeasureTheory.MemLp.toLp f hf) (MeasureTheory.MemLp.toLp g hg) =
    ∫ (x : PhyslibColdAtoms.Scattering.Space3),
      (starRingEnd ℂ) (f x) * g x ∂PhyslibColdAtoms.Scattering.beyondCore c
```

Hypotheses:

- `hf : MeasureTheory.MemLp f 2 (PhyslibColdAtoms.Scattering.beyondCore c)`
- `hg : MeasureTheory.MemLp g 2 (PhyslibColdAtoms.Scattering.beyondCore c)`

### `PhyslibColdAtoms.Scattering.energyOf_add`

```lean
theorem PhyslibColdAtoms.Scattering.energyOf_add {c : ℝ} (W : ℝ → ℝ)
  (ζ ξ : ↥(PhyslibColdAtoms.Scattering.testFunctions c)) :
  PhyslibColdAtoms.Scattering.energyOf W ↑(ζ + ξ) =
    PhyslibColdAtoms.Scattering.energyOf W ↑ζ + PhyslibColdAtoms.Scattering.energyOf W ↑ξ
```

### `PhyslibColdAtoms.Scattering.energyOf_smul`

```lean
theorem PhyslibColdAtoms.Scattering.energyOf_smul {c : ℝ} (W : ℝ → ℝ) (a : ℂ)
  (ζ : ↥(PhyslibColdAtoms.Scattering.testFunctions c)) :
  PhyslibColdAtoms.Scattering.energyOf W ↑(a • ζ) = a • PhyslibColdAtoms.Scattering.energyOf W ↑ζ
```

### `PhyslibColdAtoms.Scattering.slopeSq`

`∫ |∇ζ|²`.

```lean
def PhyslibColdAtoms.Scattering.slopeSq (ζ : PhyslibColdAtoms.Scattering.Space3 → ℂ) : ℝ
```

Definition:

```lean
noncomputable def slopeSq (ζ : Space3 → ℂ) : ℝ := ∑ i, ∫ x, ‖fderiv ℝ ζ x (axis i)‖ ^ 2
```

### `PhyslibColdAtoms.Scattering.inner_energyOf`

```lean
theorem PhyslibColdAtoms.Scattering.inner_energyOf {c : ℝ} {W : ℝ → ℝ} {M : ℝ}
  (hW : PhyslibColdAtoms.Scattering.BoundedBy W M)
  (ζ ξ : ↥(PhyslibColdAtoms.Scattering.testFunctions c)) :
  inner ℂ (MeasureTheory.MemLp.toLp ↑ζ ⋯)
      (MeasureTheory.MemLp.toLp (PhyslibColdAtoms.Scattering.energyOf W ↑ξ) ⋯) =
    (∑ i,
        ∫ (x : PhyslibColdAtoms.Scattering.Space3),
          (starRingEnd ℂ) ((fderiv ℝ (↑ζ) x) (PhyslibColdAtoms.Scattering.axis i)) *
            (fderiv ℝ (↑ξ) x) (PhyslibColdAtoms.Scattering.axis i)) +
      ∫ (x : PhyslibColdAtoms.Scattering.Space3), ↑(W ‖x‖) * ((starRingEnd ℂ) (↑ζ x) * ↑ξ x)
```

Hypotheses:

- `hW : PhyslibColdAtoms.Scattering.BoundedBy W M`

### `PhyslibColdAtoms.Scattering.inner_energyOf_self`

```lean
theorem PhyslibColdAtoms.Scattering.inner_energyOf_self {c : ℝ} {W : ℝ → ℝ} {M : ℝ}
  (hW : PhyslibColdAtoms.Scattering.BoundedBy W M)
  (ζ : ↥(PhyslibColdAtoms.Scattering.testFunctions c)) :
  inner ℂ (MeasureTheory.MemLp.toLp ↑ζ ⋯)
      (MeasureTheory.MemLp.toLp (PhyslibColdAtoms.Scattering.energyOf W ↑ζ) ⋯) =
    ↑(PhyslibColdAtoms.Scattering.slopeSq ↑ζ +
        ∫ (x : PhyslibColdAtoms.Scattering.Space3), W ‖x‖ * ‖↑ζ x‖ ^ 2)
```

Hypotheses:

- `hW : PhyslibColdAtoms.Scattering.BoundedBy W M`

### `PhyslibColdAtoms.Scattering.integral_sq_test`

```lean
theorem PhyslibColdAtoms.Scattering.integral_sq_test {c : ℝ}
  (ζ : ↥(PhyslibColdAtoms.Scattering.testFunctions c)) :
  ‖MeasureTheory.MemLp.toLp ↑ζ ⋯‖ ^ 2 = ∫ (x : PhyslibColdAtoms.Scattering.Space3), ‖↑ζ x‖ ^ 2
```

### `PhyslibColdAtoms.Scattering.integrable_sq_test`

```lean
theorem PhyslibColdAtoms.Scattering.integrable_sq_test {c : ℝ}
  (ζ : ↥(PhyslibColdAtoms.Scattering.testFunctions c)) :
  MeasureTheory.Integrable (fun x => ‖↑ζ x‖ ^ 2) MeasureTheory.volume
```

### `PhyslibColdAtoms.Scattering.isOpen_beyond`

```lean
theorem PhyslibColdAtoms.Scattering.isOpen_beyond (c : ℝ) : IsOpen {x | c < ‖x‖}
```

### `PhyslibColdAtoms.Scattering.dense_test`

**Test functions come close to every wave function.**

```lean
theorem PhyslibColdAtoms.Scattering.dense_test (c : ℝ) : DenseRange fun ζ => MeasureTheory.MemLp.toLp ↑ζ ⋯
```

### `PhyslibColdAtoms.Scattering.toLp_test_injective`

```lean
theorem PhyslibColdAtoms.Scattering.toLp_test_injective (c : ℝ) :
  Function.Injective fun ζ => MeasureTheory.MemLp.toLp ↑ζ ⋯
```

### `PhyslibColdAtoms.Scattering.LongTail.bound_nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.bound_nonneg (L : PhyslibColdAtoms.Scattering.LongTail) :
  0 ≤ L.bound
```

### `PhyslibColdAtoms.Scattering.LongTail.lifted`

The potential, lifted until it is at least `1`.

```lean
def PhyslibColdAtoms.Scattering.LongTail.lifted (L : PhyslibColdAtoms.Scattering.LongTail) (r : ℝ) : ℝ
```

Definition:

```lean
noncomputable def lifted (r : ℝ) : ℝ := L.U r + (L.bound + 1)
```

### `PhyslibColdAtoms.Scattering.LongTail.one_le_lifted`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.one_le_lifted (L : PhyslibColdAtoms.Scattering.LongTail)
  (r : ℝ) : 1 ≤ L.lifted r
```

### `PhyslibColdAtoms.Scattering.LongTail.lifted_boundedBy`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.lifted_boundedBy (L : PhyslibColdAtoms.Scattering.LongTail) :
  PhyslibColdAtoms.Scattering.BoundedBy L.lifted (2 * L.bound + 1)
```

### `PhyslibColdAtoms.Scattering.LongTail.energyOn`

**The energy of the two atoms** on the test functions beyond the core, lifted by a constant.

```lean
def PhyslibColdAtoms.Scattering.LongTail.energyOn (L : PhyslibColdAtoms.Scattering.LongTail) :
  PhyslibColdAtoms.Scattering.EnergyOn (PhyslibColdAtoms.Scattering.Waves L.core)
    ↥(PhyslibColdAtoms.Scattering.testFunctions L.core)
```

Definition:

```lean
noncomputable def energyOn : EnergyOn (Waves L.core) (testFunctions L.core) where
  ι := { toFun := fun ζ => (memLp_test ζ).toLp _, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  T := { toFun := fun ζ => (memLp_energyOf L.lifted_boundedBy ζ).toLp _
         map_add' := fun ζ ξ => by
          rw [← MemLp.toLp_add]; exact MemLp.toLp_congr _ _ (ae_of_all _ fun x => congrFun (energyOf_add _ ζ ξ) x)
         map_smul' := fun a ζ => by
          rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
          exact MemLp.toLp_congr _ _ (ae_of_all _ fun x => congrFun (energyOf_smul _ a ζ) x) }
  symm ζ ξ := by
    show ⟪(memLp_energyOf L.lifted_boundedBy ζ).toLp _, (memLp_test ξ).toLp _⟫_ℂ = ⟪(memLp_test ζ).toLp _, (memLp_energyOf L.lifted_boundedBy ξ).toLp _⟫_ℂ
    rw [← inner_conj_symm, inner_energyOf L.lifted_boundedBy, inner_energyOf L.lifted_boundedBy, map_add, map_sum, ← integral_conj]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← integral_conj]
      exact integral_congr_ae (ae_of_all _ fun x => by simp only [map_mul, Complex.conj_conj]; ring)
    · exact integral_congr_ae (ae_of_all _ fun x => by simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]; ring)
  ge_one ζ := by
    show ‖(memLp_test ζ).toLp _‖ ^ 2 ≤ (⟪(memLp_energyOf L.lifted_boundedBy ζ).toLp _, (memLp_test ζ).toLp _⟫_ℂ).re
    rw [← inner_conj_symm, inner_energyOf_self L.lifted_boundedBy, Complex.conj_ofReal, Complex.ofReal_re, integral_sq_test]
    have h1 : 0 ≤ slopeSq ζ := Finset.sum_nonneg fun i _ => integral_nonneg fun x => sq_nonneg _
    have h2 : ∫ x, ‖(ζ : Space3 → ℂ) x‖ ^ 2 ≤ ∫ x, L.lifted ‖x‖ * ‖(ζ : Space3 → ℂ) x‖ ^ 2 := by
      refine integral_mono (integrable_sq_test ζ) ?_ fun x => ?_
      · exact (integrable_sq_test ζ).bdd_mul (L.lifted_boundedBy.meas.comp measurable_norm).aestronglyMeasurable
          (ae_of_all _ fun x => L.lifted_boundedBy.abs_le _)
      · exact le_mul_of_one_le_left (sq_nonneg _) (L.one_le_lifted _)
    linarith
  dense := dense_test L.core
  inj := toLp_test_injective L.core
```
