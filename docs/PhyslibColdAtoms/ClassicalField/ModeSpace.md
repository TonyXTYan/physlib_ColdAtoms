# Hamilton's equations for the amplitudes of finitely many modes

Module `PhyslibColdAtoms.ClassicalField.ModeSpace`, source [`PhyslibColdAtoms/ClassicalField/ModeSpace.lean`](../../../PhyslibColdAtoms/ClassicalField/ModeSpace.lean).

## Overview

A classical field with finitely many modes has one complex amplitude `cᵢ` per mode, so its states are the
points of `ℂᴹ`. For a real energy `K` the equation of motion is `iħ dcᵢ/dt = ∂K/∂cᵢ*`. This file proves
what holds for every such `K`.

## Key results

* `conjGrad` : `∂K/∂cᵢ*`, and `fderiv_eq` : `K'(c)v = 2 ∑ᵢ Re(vᵢ* ∂K/∂cᵢ*)`.
* `along_hamiltonField` : the motion conserves `K`.
* `divergence_hamiltonField` : it has no divergence (Liouville).
* `along_hamiltonField_number` : it conserves `∑ᵢ |cᵢ|²` if `K(e^{iθ}c) = K(c)`.
* `growth` : the same motion with damping `Gᵢ` and noise,
  `dcᵢ = -(i/ħ + Gᵢ) ∂K/∂cᵢ* dt + dηᵢ` with `⟨|dηᵢ|²⟩ = 2Gᵢ kT dt`, as a `Dynamics`.
* `growth_regular`, `growth_stationary` : the Gibbs density `e^{-K/kT}` is stationary for it.
* `equipartition` : `⟨Re(cᵢ* ∂K/∂cᵢ*)⟩ = kT` for each mode, with any interactions.

## A. Real and imaginary directions

### `PhyslibColdAtoms.ClassicalField.unitDir`

The unit change of the real part (`b = false`) or of the imaginary part (`b = true`) of `cᵢ`.

```lean
def PhyslibColdAtoms.ClassicalField.unitDir.{u_1} {ι : Type u_1} [DecidableEq ι] (k : ι × Bool) : ι → ℂ
```

Definition:

```lean
noncomputable def unitDir (k : ι × Bool) : ι → ℂ := Pi.single k.1 (if k.2 then I else 1)
```

### `PhyslibColdAtoms.ClassicalField.pd`

`∂K/∂(Re cᵢ)` or `∂K/∂(Im cᵢ)`.

```lean
def PhyslibColdAtoms.ClassicalField.pd.{u_1} {ι : Type u_1} [DecidableEq ι] (k : ι × Bool)
  (K : (ι → ℂ) → ℝ) (c : ι → ℂ) : ℝ
```

Definition:

```lean
noncomputable def pd (k : ι × Bool) (K : (ι → ℂ) → ℝ) (c : ι → ℂ) : ℝ := fderiv ℝ K c (unitDir k)
```

### `PhyslibColdAtoms.ClassicalField.eq_sum_unitDir`

```lean
theorem PhyslibColdAtoms.ClassicalField.eq_sum_unitDir.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (v : ι → ℂ) :
  v =
    ∑ i,
      ((v i).re • PhyslibColdAtoms.ClassicalField.unitDir (i, false) +
        (v i).im • PhyslibColdAtoms.ClassicalField.unitDir (i, true))
```

### `PhyslibColdAtoms.ClassicalField.fderiv_eq_sum`

```lean
theorem PhyslibColdAtoms.ClassicalField.fderiv_eq_sum.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (K : (ι → ℂ) → ℝ) (c v : ι → ℂ) :
  (fderiv ℝ K c) v =
    ∑ i,
      ((v i).re * PhyslibColdAtoms.ClassicalField.pd (i, false) K c +
        (v i).im * PhyslibColdAtoms.ClassicalField.pd (i, true) K c)
```

### `PhyslibColdAtoms.ClassicalField.conjGrad`

`∂K/∂cᵢ* = (∂K/∂(Re cᵢ) + i ∂K/∂(Im cᵢ))/2`.

```lean
def PhyslibColdAtoms.ClassicalField.conjGrad.{u_1} {ι : Type u_1} [DecidableEq ι] (K : (ι → ℂ) → ℝ)
  (c : ι → ℂ) (i : ι) : ℂ
```

Definition:

```lean
noncomputable def conjGrad (K : (ι → ℂ) → ℝ) (c : ι → ℂ) (i : ι) : ℂ :=
  ((pd (i, false) K c / 2 : ℝ) : ℂ) + ((pd (i, true) K c / 2 : ℝ) : ℂ) * I
```

### `PhyslibColdAtoms.ClassicalField.conjGrad_re`

```lean
theorem PhyslibColdAtoms.ClassicalField.conjGrad_re.{u_1} {ι : Type u_1} [DecidableEq ι] (K : (ι → ℂ) → ℝ)
  (c : ι → ℂ) (i : ι) :
  (PhyslibColdAtoms.ClassicalField.conjGrad K c i).re =
    PhyslibColdAtoms.ClassicalField.pd (i, false) K c / 2
```

### `PhyslibColdAtoms.ClassicalField.conjGrad_im`

```lean
theorem PhyslibColdAtoms.ClassicalField.conjGrad_im.{u_1} {ι : Type u_1} [DecidableEq ι] (K : (ι → ℂ) → ℝ)
  (c : ι → ℂ) (i : ι) :
  (PhyslibColdAtoms.ClassicalField.conjGrad K c i).im =
    PhyslibColdAtoms.ClassicalField.pd (i, true) K c / 2
```

### `PhyslibColdAtoms.ClassicalField.fderiv_eq`

`K'(c)v = 2 ∑ᵢ Re(vᵢ* ∂K/∂cᵢ*)`.

```lean
theorem PhyslibColdAtoms.ClassicalField.fderiv_eq.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (K : (ι → ℂ) → ℝ) (c v : ι → ℂ) :
  (fderiv ℝ K c) v =
    2 * ∑ i, ((starRingEnd ℂ) (v i) * PhyslibColdAtoms.ClassicalField.conjGrad K c i).re
```

### `PhyslibColdAtoms.ClassicalField.conjGrad_unique`

The gradient is the only vector with this property.

```lean
theorem PhyslibColdAtoms.ClassicalField.conjGrad_unique.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  {K : (ι → ℂ) → ℝ} {c F : ι → ℂ}
  (h : ∀ (v : ι → ℂ), (fderiv ℝ K c) v = 2 * ∑ i, ((starRingEnd ℂ) (v i) * F i).re) :
  PhyslibColdAtoms.ClassicalField.conjGrad K c = F
```

Hypotheses:

- `h : ∀ (v : ι → ℂ), (fderiv ℝ K c) v = 2 * ∑ i, ((starRingEnd ℂ) (v i) * F i).re`

### `PhyslibColdAtoms.ClassicalField.temperate_pd`

```lean
theorem PhyslibColdAtoms.ClassicalField.temperate_pd.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  {K : (ι → ℂ) → ℝ} (hK : Function.HasTemperateGrowth K) (k : ι × Bool) :
  Function.HasTemperateGrowth (PhyslibColdAtoms.ClassicalField.pd k K)
```

Hypotheses:

- `hK : Function.HasTemperateGrowth K`

### `PhyslibColdAtoms.ClassicalField.temperate_pi`

A map to `ℂᴹ` is smooth with polynomial growth if each component is.

```lean
theorem PhyslibColdAtoms.ClassicalField.temperate_pi.{u_1, u_2} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  {E : Type u_2} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : E → ι → ℂ}
  (h : ∀ (i : ι), Function.HasTemperateGrowth fun x => X x i) : Function.HasTemperateGrowth X
```

Hypotheses:

- `h : ∀ (i : ι), Function.HasTemperateGrowth fun x => X x i`

### `PhyslibColdAtoms.ClassicalField.fderiv_apply_comp`

```lean
theorem PhyslibColdAtoms.ClassicalField.fderiv_apply_comp.{u_1} {ι : Type u_1} [Fintype ι] {c : ι → ℂ}
  {X : (ι → ℂ) → ι → ℂ} (hX : DifferentiableAt ℝ X c) (v : ι → ℂ) (i : ι) :
  (fderiv ℝ X c) v i = (fderiv ℝ (fun c => X c i) c) v
```

Hypotheses:

- `hX : DifferentiableAt ℝ X c`

### `PhyslibColdAtoms.ClassicalField.divergence_modes`

The divergence in terms of the amplitudes.

```lean
theorem PhyslibColdAtoms.ClassicalField.divergence_modes.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (X : (ι → ℂ) → ι → ℂ) (c : ι → ℂ) :
  PhyslibColdAtoms.ClassicalField.divergence X c =
    ∑ i,
      (((fderiv ℝ X c) (PhyslibColdAtoms.ClassicalField.unitDir (i, false)) i).re +
        ((fderiv ℝ X c) (PhyslibColdAtoms.ClassicalField.unitDir (i, true)) i).im)
```

## B. Hamilton's equations

### `PhyslibColdAtoms.ClassicalField.hamiltonField`

Right-hand side of `dcᵢ/dt = -(i/ħ) ∂K/∂cᵢ*`.

```lean
def PhyslibColdAtoms.ClassicalField.hamiltonField.{u_1} {ι : Type u_1} [DecidableEq ι] (hbar : ℝ)
  (K : (ι → ℂ) → ℝ) (c : ι → ℂ) (i : ι) : ℂ
```

Definition:

```lean
noncomputable def hamiltonField (hbar : ℝ) (K : (ι → ℂ) → ℝ) (c : ι → ℂ) (i : ι) : ℂ :=
  -(I / hbar) * conjGrad K c i
```

### `PhyslibColdAtoms.ClassicalField.hamiltonField_eq`

```lean
theorem PhyslibColdAtoms.ClassicalField.hamiltonField_eq.{u_1} {ι : Type u_1} [DecidableEq ι] (hbar : ℝ)
  (K : (ι → ℂ) → ℝ) (c : ι → ℂ) (i : ι) :
  PhyslibColdAtoms.ClassicalField.hamiltonField hbar K c i =
    ↑((2 * hbar)⁻¹ * PhyslibColdAtoms.ClassicalField.pd (i, true) K c) -
      ↑((2 * hbar)⁻¹ * PhyslibColdAtoms.ClassicalField.pd (i, false) K c) * Complex.I
```

### `PhyslibColdAtoms.ClassicalField.temperate_hamiltonField`

```lean
theorem PhyslibColdAtoms.ClassicalField.temperate_hamiltonField.{u_1} {ι : Type u_1} [Fintype ι]
  [DecidableEq ι] {K : (ι → ℂ) → ℝ} (hbar : ℝ) (hK : Function.HasTemperateGrowth K) :
  Function.HasTemperateGrowth (PhyslibColdAtoms.ClassicalField.hamiltonField hbar K)
```

Hypotheses:

- `hK : Function.HasTemperateGrowth K`

### `PhyslibColdAtoms.ClassicalField.along_hamiltonField`

**The energy is conserved.**

```lean
theorem PhyslibColdAtoms.ClassicalField.along_hamiltonField.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (hbar : ℝ) (K : (ι → ℂ) → ℝ) (c : ι → ℂ) :
  PhyslibColdAtoms.ClassicalField.along (PhyslibColdAtoms.ClassicalField.hamiltonField hbar K) K c =
    0
```

### `PhyslibColdAtoms.ClassicalField.divergence_hamiltonField`

**Liouville**: the motion has no divergence in the space of amplitudes.

```lean
theorem PhyslibColdAtoms.ClassicalField.divergence_hamiltonField.{u_1} {ι : Type u_1} [Fintype ι]
  [DecidableEq ι] {K : (ι → ℂ) → ℝ} (hbar : ℝ) (hK : Function.HasTemperateGrowth K) (c : ι → ℂ) :
  PhyslibColdAtoms.ClassicalField.divergence (PhyslibColdAtoms.ClassicalField.hamiltonField hbar K)
      c =
    0
```

Hypotheses:

- `hK : Function.HasTemperateGrowth K`

### `PhyslibColdAtoms.ClassicalField.number`

The number of atoms, `∑ᵢ |cᵢ|²`.

```lean
def PhyslibColdAtoms.ClassicalField.number.{u_1} {ι : Type u_1} [Fintype ι] (c : ι → ℂ) : ℝ
```

Definition:

```lean
noncomputable def number (c : ι → ℂ) : ℝ := ∑ i, ‖c i‖ ^ 2
```

### `PhyslibColdAtoms.ClassicalField.temperate_coord`

```lean
theorem PhyslibColdAtoms.ClassicalField.temperate_coord.{u_1} {ι : Type u_1} [Fintype ι] (i : ι) :
  Function.HasTemperateGrowth fun c => c i
```

### `PhyslibColdAtoms.ClassicalField.temperate_normSq`

```lean
theorem PhyslibColdAtoms.ClassicalField.temperate_normSq.{u_1} {ι : Type u_1} [Fintype ι] (i : ι) :
  Function.HasTemperateGrowth fun c => ‖c i‖ ^ 2
```

### `PhyslibColdAtoms.ClassicalField.hasFDerivAt_normSq`

```lean
theorem PhyslibColdAtoms.ClassicalField.hasFDerivAt_normSq.{u_1} {ι : Type u_1} [Fintype ι] (i : ι)
  (c : ι → ℂ) :
  HasFDerivAt (fun c => ‖c i‖ ^ 2) (2 • (innerSL ℝ) (c i) ∘SL ContinuousLinearMap.proj i) c
```

### `PhyslibColdAtoms.ClassicalField.fderiv_normSq`

```lean
theorem PhyslibColdAtoms.ClassicalField.fderiv_normSq.{u_1} {ι : Type u_1} [Fintype ι] (i : ι)
  (c v : ι → ℂ) : (fderiv ℝ (fun c => ‖c i‖ ^ 2) c) v = 2 * ((starRingEnd ℂ) (c i) * v i).re
```

### `PhyslibColdAtoms.ClassicalField.fderiv_weighted`

Derivative of a weighted sum of the occupations.

```lean
theorem PhyslibColdAtoms.ClassicalField.fderiv_weighted.{u_1} {ι : Type u_1} [Fintype ι] (w : ι → ℝ)
  (c v : ι → ℂ) :
  (fderiv ℝ (fun c => ∑ i, w i * ‖c i‖ ^ 2) c) v = 2 * ∑ i, w i * ((starRingEnd ℂ) (c i) * v i).re
```

### `PhyslibColdAtoms.ClassicalField.temperate_weighted`

```lean
theorem PhyslibColdAtoms.ClassicalField.temperate_weighted.{u_1} {ι : Type u_1} [Fintype ι] (w : ι → ℝ) :
  Function.HasTemperateGrowth fun c => ∑ i, w i * ‖c i‖ ^ 2
```

### `PhyslibColdAtoms.ClassicalField.number_eq_weighted`

```lean
theorem PhyslibColdAtoms.ClassicalField.number_eq_weighted.{u_1} {ι : Type u_1} [Fintype ι] :
  PhyslibColdAtoms.ClassicalField.number = fun c => ∑ i, 1 * ‖c i‖ ^ 2
```

### `PhyslibColdAtoms.ClassicalField.fderiv_I_smul`

An energy that does not change under `c → e^{iθ}c` has no slope along `ic`.

```lean
theorem PhyslibColdAtoms.ClassicalField.fderiv_I_smul.{u_1} {ι : Type u_1} [Fintype ι] {K : (ι → ℂ) → ℝ}
  {c : ι → ℂ} (hK : DifferentiableAt ℝ K c)
  (hθ : ∀ (θ : ℝ), (K fun i => Complex.exp (↑θ * Complex.I) * c i) = K c) :
  ((fderiv ℝ K c) fun i => Complex.I * c i) = 0
```

Hypotheses:

- `hK : DifferentiableAt ℝ K c`
- `hθ : ∀ (θ : ℝ), (K fun i => Complex.exp (↑θ * Complex.I) * c i) = K c`

### `PhyslibColdAtoms.ClassicalField.along_hamiltonField_number`

**The number of atoms is conserved** if the energy does not depend on the overall phase.

```lean
theorem PhyslibColdAtoms.ClassicalField.along_hamiltonField_number.{u_1} {ι : Type u_1} [Fintype ι]
  [DecidableEq ι] {K : (ι → ℂ) → ℝ} {c : ι → ℂ} (hbar : ℝ) (hK : DifferentiableAt ℝ K c)
  (hθ : ∀ (θ : ℝ), (K fun i => Complex.exp (↑θ * Complex.I) * c i) = K c) :
  PhyslibColdAtoms.ClassicalField.along (PhyslibColdAtoms.ClassicalField.hamiltonField hbar K)
      PhyslibColdAtoms.ClassicalField.number c =
    0
```

Hypotheses:

- `hK : DifferentiableAt ℝ K c`
- `hθ : ∀ (θ : ℝ), (K fun i => Complex.exp (↑θ * Complex.I) * c i) = K c`

## C. Damping and noise in every mode

### `PhyslibColdAtoms.ClassicalField.growth`

The equation `dcᵢ = -(i/ħ + Gᵢ) ∂K/∂cᵢ* dt + dηᵢ` with `⟨|dηᵢ|²⟩ = 2Gᵢ kT dt`: the real and the
imaginary part of `cᵢ` each have friction `Gᵢ/2` and noise strength `Gᵢ kT/2`.

```lean
def PhyslibColdAtoms.ClassicalField.growth.{u_1} {ι : Type u_1} [DecidableEq ι] (hbar kT : ℝ)
  (G : ι → ℝ) (K : (ι → ℂ) → ℝ) : PhyslibColdAtoms.ClassicalField.Dynamics (ι × Bool) (ι → ℂ)
```

Definition:

```lean
noncomputable def growth (hbar kT : ℝ) (G : ι → ℝ) (K : (ι → ℂ) → ℝ) :
    Dynamics (ι × Bool) (ι → ℂ) where
  stream := hamiltonField hbar K
  dir k _ := unitDir k
  friction k := G k.1 / 2
  noise k := G k.1 * kT / 2
```

### `PhyslibColdAtoms.ClassicalField.growth_damping`

The damping in `growth` is `-Gᵢ ∂K/∂cᵢ*`.

```lean
theorem PhyslibColdAtoms.ClassicalField.growth_damping.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (hbar kT : ℝ) (G : ι → ℝ) (K : (ι → ℂ) → ℝ) (c : ι → ℂ) (i : ι) :
  (∑ k,
        -((PhyslibColdAtoms.ClassicalField.growth hbar kT G K).friction k *
              PhyslibColdAtoms.ClassicalField.along
                ((PhyslibColdAtoms.ClassicalField.growth hbar kT G K).dir k) K c) •
          (PhyslibColdAtoms.ClassicalField.growth hbar kT G K).dir k c)
      i =
    -↑(G i) * PhyslibColdAtoms.ClassicalField.conjGrad K c i
```

### `PhyslibColdAtoms.ClassicalField.growth_regular`

```lean
theorem PhyslibColdAtoms.ClassicalField.growth_regular.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  {K : (ι → ℂ) → ℝ} (hbar kT : ℝ) (G : ι → ℝ) (hK : Function.HasTemperateGrowth K) :
  (PhyslibColdAtoms.ClassicalField.growth hbar kT G K).Regular K
```

Hypotheses:

- `hK : Function.HasTemperateGrowth K`

### `PhyslibColdAtoms.ClassicalField.growth_stationary`

**The Gibbs density `e^{-K/kT}` is stationary** for the classical field with damping and noise.

```lean
theorem PhyslibColdAtoms.ClassicalField.growth_stationary.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  {K : (ι → ℂ) → ℝ} (hbar : ℝ) {kT : ℝ} (hT : kT ≠ 0) (G : ι → ℝ)
  (hK : Function.HasTemperateGrowth K) (c : ι → ℂ) :
  (PhyslibColdAtoms.ClassicalField.growth hbar kT G K).fokkerPlanck K
      (PhyslibColdAtoms.ClassicalField.weight kT⁻¹ K) c =
    0
```

Hypotheses:

- `hT : kT ≠ 0`
- `hK : Function.HasTemperateGrowth K`

## D. Equipartition

### `PhyslibColdAtoms.ClassicalField.scaleMode`

The field that rescales mode `i`.

```lean
def PhyslibColdAtoms.ClassicalField.scaleMode.{u_1} {ι : Type u_1} [DecidableEq ι] (i : ι) :
  (ι → ℂ) →L[ℝ] ι → ℂ
```

Definition:

```lean
noncomputable def scaleMode (i : ι) : (ι → ℂ) →L[ℝ] (ι → ℂ) :=
  (ContinuousLinearMap.single ℝ (fun _ : ι => ℂ) i).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℂ) i)
```

### `PhyslibColdAtoms.ClassicalField.scaleMode_apply`

```lean
theorem PhyslibColdAtoms.ClassicalField.scaleMode_apply.{u_1} {ι : Type u_1} [DecidableEq ι] (i : ι)
  (c : ι → ℂ) : (PhyslibColdAtoms.ClassicalField.scaleMode i) c = Pi.single i (c i)
```

### `PhyslibColdAtoms.ClassicalField.divergence_scaleMode`

```lean
theorem PhyslibColdAtoms.ClassicalField.divergence_scaleMode.{u_1} {ι : Type u_1} [Fintype ι]
  [DecidableEq ι] (i : ι) (c : ι → ℂ) :
  PhyslibColdAtoms.ClassicalField.divergence
      (fun c => (PhyslibColdAtoms.ClassicalField.scaleMode i) c) c =
    2
```

### `PhyslibColdAtoms.ClassicalField.along_scaleMode`

```lean
theorem PhyslibColdAtoms.ClassicalField.along_scaleMode.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (i : ι) (K : (ι → ℂ) → ℝ) (c : ι → ℂ) :
  PhyslibColdAtoms.ClassicalField.along (fun c => (PhyslibColdAtoms.ClassicalField.scaleMode i) c) K
      c =
    2 * ((starRingEnd ℂ) (c i) * PhyslibColdAtoms.ClassicalField.conjGrad K c i).re
```

### `PhyslibColdAtoms.ClassicalField.thermalMean`

The average of `f` in the state `e^{-K/kT}/Z` of the classical field.

```lean
def PhyslibColdAtoms.ClassicalField.thermalMean.{u_1} {ι : Type u_1} [Fintype ι] (kT : ℝ)
  (K f : (ι → ℂ) → ℝ) : ℝ
```

Definition:

```lean
noncomputable def thermalMean (kT : ℝ) (K f : (ι → ℂ) → ℝ) : ℝ :=
  mean volume (fun c => kT⁻¹ * K c) f
```

### `PhyslibColdAtoms.ClassicalField.equipartition`

**Equipartition with interactions**: `⟨Re(cᵢ* ∂K/∂cᵢ*)⟩ = kT` for every mode.

```lean
theorem PhyslibColdAtoms.ClassicalField.equipartition.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  {K : (ι → ℂ) → ℝ} {kT : ℝ} (hT : 0 < kT)
  (hK : PhyslibColdAtoms.ClassicalField.Confined fun c => kT⁻¹ * K c) (i : ι) :
  (PhyslibColdAtoms.ClassicalField.thermalMean kT K fun c =>
      ((starRingEnd ℂ) (c i) * PhyslibColdAtoms.ClassicalField.conjGrad K c i).re) =
    kT
```

Hypotheses:

- `hT : 0 < kT`
- `hK : PhyslibColdAtoms.ClassicalField.Confined fun c => kT⁻¹ * K c`
