# The condensate state exists

Module `PhyslibColdAtoms.DiluteGas.GroundState`, source [`PhyslibColdAtoms/DiluteGas/GroundState.lean`](../../../PhyslibColdAtoms/DiluteGas/GroundState.lean).

## Overview

In a trap `w` that is continuously differentiable and grows at infinity, and for a repulsion `c ≥ 0`, there is a
state `φ > 0` with two continuous derivatives that solves the Gross-Pitaevskii equation
`-Δφ + wφ + 2cφ³ = νφ`, holds one atom, goes to zero far away and has a finite energy.

## Idea

The limit of waves of lowest energy solves the equation in the weak sense, and it is bounded. At almost every
point it is the field of the sources `(ν - w - 2cφ²)φ`, up to a smooth term. The field of bounded sources is
`C¹`. Then the sources are `C¹` too, and their field is `C²`.

## Key results

* `exists_condensate` : **the condensate state exists.**

## References

* E. H. Lieb, R. Seiringer, J. Yngvason, *Phys. Rev. A* **61**, 043602 (2000), appendix A.

## A. From almost every point to every point

### `PhyslibColdAtoms.DiluteGas.le_of_ae_le`

A bound at almost every point of an open set holds at every point, for a continuous function.

```lean
theorem PhyslibColdAtoms.DiluteGas.le_of_ae_le {f : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hf : Continuous f) {U : Set (PhyslibColdAtoms.ManyAtoms.Pos 3)} (hU : IsOpen U) {b : ℝ}
  (h : ∀ᵐ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), x ∈ U → f x ≤ b)
  {x : PhyslibColdAtoms.ManyAtoms.Pos 3} (hx : x ∈ U) : f x ≤ b
```

Hypotheses:

- `hf : Continuous f`
- `hU : IsOpen U`
- `h : ∀ᵐ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), x ∈ U → f x ≤ b`
- `hx : x ∈ U`

## B. The state is a field

### `PhyslibColdAtoms.DiluteGas.sources`

The sources of the state.

```lean
def PhyslibColdAtoms.DiluteGas.sources (w : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ) (c ν : ℝ)
  (φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ) (x : PhyslibColdAtoms.ManyAtoms.Pos 3) : ℝ
```

Definition:

```lean
noncomputable def sources (w : Pos 3 → ℝ) (c ν : ℝ) (φ : Pos 3 → ℝ) (x : Pos 3) : ℝ :=
  (ν - w x - 2 * c * φ x ^ 2) * φ x
```

### `PhyslibColdAtoms.DiluteGas.sources_bounded`

```lean
theorem PhyslibColdAtoms.DiluteGas.sources_bounded {w : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hw : Continuous w) (c ν : ℝ) {φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} {K : ℝ}
  (hK : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), |φ x| ≤ K) (R : ℝ) :
  ∃ A,
    ∀ (t : PhyslibColdAtoms.ManyAtoms.Pos 3),
      ‖t‖ ≤ R → |PhyslibColdAtoms.DiluteGas.sources w c ν φ t| ≤ A
```

Hypotheses:

- `hw : Continuous w`
- `hK : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), |φ x| ≤ K`

### `PhyslibColdAtoms.DiluteGas.integral_sources`

```lean
theorem PhyslibColdAtoms.DiluteGas.integral_sources {w : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hw : Continuous w) {c ν : ℝ} {φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hφ : MeasureTheory.MemLp φ 2 MeasureTheory.volume) {K : ℝ}
  (hK : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), |φ x| ≤ K)
  {η : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} (hη : PhyslibColdAtoms.DiluteGas.IsTest η) :
  ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), PhyslibColdAtoms.DiluteGas.sources w c ν φ x * η x =
    ((ν * ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x * η x) -
        ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x * (w x * η x)) -
      2 * (c * ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x ^ 3 * η x)
```

Hypotheses:

- `hw : Continuous w`
- `hφ : MeasureTheory.MemLp φ 2 MeasureTheory.volume`
- `hK : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), |φ x| ≤ K`
- `hη : PhyslibColdAtoms.DiluteGas.IsTest η`

### `PhyslibColdAtoms.DiluteGas.ae_eq_field`

**At almost every point, the state is the field of its sources**, up to a smooth term.

```lean
theorem PhyslibColdAtoms.DiluteGas.ae_eq_field {w : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hw : Continuous w) {c ν : ℝ} {φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (h : PhyslibColdAtoms.DiluteGas.IsWeakState w c ν φ)
  (hφ : MeasureTheory.MemLp φ 2 MeasureTheory.volume) {K : ℝ}
  (hK : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), |φ x| ≤ K) :
  ∀ᵐ (x : PhyslibColdAtoms.ManyAtoms.Pos 3),
    φ x =
      PhyslibColdAtoms.DiluteGas.field (PhyslibColdAtoms.DiluteGas.sources w c ν φ) x -
        ∫ (t : PhyslibColdAtoms.ManyAtoms.Pos 3), φ t * PhyslibColdAtoms.DiluteGas.rest (x - t)
```

Hypotheses:

- `hw : Continuous w`
- `h : PhyslibColdAtoms.DiluteGas.IsWeakState w c ν φ`
- `hφ : MeasureTheory.MemLp φ 2 MeasureTheory.volume`
- `hK : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), |φ x| ≤ K`

### `PhyslibColdAtoms.DiluteGas.integral_slope_mul'`

Integration by parts, with a wave `ψ` that vanishes outside a bounded set.

```lean
theorem PhyslibColdAtoms.DiluteGas.integral_slope_mul' {ψ η : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hψ : PhyslibColdAtoms.DiluteGas.IsTest ψ) (hη : ContDiff ℝ 2 η) :
  ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3),
      ∑ a, (fderiv ℝ ψ x) (Pi.single a 1) * (fderiv ℝ η x) (Pi.single a 1) =
    -∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), ψ x * PhyslibColdAtoms.DiluteGas.lapR η x
```

Hypotheses:

- `hψ : PhyslibColdAtoms.DiluteGas.IsTest ψ`
- `hη : ContDiff ℝ 2 η`

### `PhyslibColdAtoms.DiluteGas.integral_lapR_comm`

The Laplacian may be moved from the state to a test function.

```lean
theorem PhyslibColdAtoms.DiluteGas.integral_lapR_comm {φ η : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hφ : ContDiff ℝ 2 φ) (hη : PhyslibColdAtoms.DiluteGas.IsTest η) :
  ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x * PhyslibColdAtoms.DiluteGas.lapR η x =
    ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), η x * PhyslibColdAtoms.DiluteGas.lapR φ x
```

Hypotheses:

- `hφ : ContDiff ℝ 2 φ`
- `hη : PhyslibColdAtoms.DiluteGas.IsTest η`

### `PhyslibColdAtoms.DiluteGas.equation_of_weak`

A smooth weak solution solves the equation at every point.

```lean
theorem PhyslibColdAtoms.DiluteGas.equation_of_weak {w : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hw : Continuous w) {c ν : ℝ} {φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (h : PhyslibColdAtoms.DiluteGas.IsWeakState w c ν φ)
  (hφ : MeasureTheory.MemLp φ 2 MeasureTheory.volume) {K : ℝ}
  (hK : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), |φ x| ≤ K) (h2 : ContDiff ℝ 2 φ)
  (x : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.DiluteGas.lapR φ x + PhyslibColdAtoms.DiluteGas.sources w c ν φ x = 0
```

Hypotheses:

- `hw : Continuous w`
- `h : PhyslibColdAtoms.DiluteGas.IsWeakState w c ν φ`
- `hφ : MeasureTheory.MemLp φ 2 MeasureTheory.volume`
- `hK : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), |φ x| ≤ K`
- `h2 : ContDiff ℝ 2 φ`

## C. The state is smooth

### `PhyslibColdAtoms.DiluteGas.IsWeakState.congr`

```lean
theorem PhyslibColdAtoms.DiluteGas.IsWeakState.congr {w : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} {c ν : ℝ}
  {φ χ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} (h : PhyslibColdAtoms.DiluteGas.IsWeakState w c ν φ)
  (he : φ =ᵐ[MeasureTheory.volume] χ) : PhyslibColdAtoms.DiluteGas.IsWeakState w c ν χ
```

Hypotheses:

- `h : PhyslibColdAtoms.DiluteGas.IsWeakState w c ν φ`
- `he : φ =ᵐ[MeasureTheory.volume] χ`

### `PhyslibColdAtoms.DiluteGas.exists_smooth_state`

A bounded weak solution is equal, at almost every point, to one with two continuous derivatives.

```lean
theorem PhyslibColdAtoms.DiluteGas.exists_smooth_state {w : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hw : ContDiff ℝ 1 w) {c ν : ℝ} {φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (h : PhyslibColdAtoms.DiluteGas.IsWeakState w c ν φ)
  (hφ : MeasureTheory.MemLp φ 2 MeasureTheory.volume) {K : ℝ}
  (hK : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ φ x ∧ φ x ≤ K) :
  ∃ u,
    ContDiff ℝ 2 u ∧
      φ =ᵐ[MeasureTheory.volume] u ∧ ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ u x ∧ u x ≤ K
```

Hypotheses:

- `hw : ContDiff ℝ 1 w`
- `h : PhyslibColdAtoms.DiluteGas.IsWeakState w c ν φ`
- `hφ : MeasureTheory.MemLp φ 2 MeasureTheory.volume`
- `hK : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ φ x ∧ φ x ≤ K`

### `PhyslibColdAtoms.DiluteGas.tendsto_zero_of_nearby`

A continuous state that is bounded by the number of atoms nearby goes to zero far away.

```lean
theorem PhyslibColdAtoms.DiluteGas.tendsto_zero_of_nearby {φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hc : Continuous φ) (hφ : MeasureTheory.MemLp φ 2 MeasureTheory.volume)
  (h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ φ x) {K : ℝ} (hK0 : 0 ≤ K)
  (hK :
    ∀ᵐ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x ≤ K * √(PhyslibColdAtoms.DiluteGas.nearby φ x)) :
  Filter.Tendsto φ (Filter.cocompact (PhyslibColdAtoms.ManyAtoms.Pos 3)) (nhds 0)
```

Hypotheses:

- `hc : Continuous φ`
- `hφ : MeasureTheory.MemLp φ 2 MeasureTheory.volume`
- `h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ φ x`
- `hK0 : 0 ≤ K`
- `hK : ∀ᵐ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x ≤ K * √(PhyslibColdAtoms.DiluteGas.nearby φ x)`

## D. The kinetic energy is finite

### `PhyslibColdAtoms.DiluteGas.IsCondensate.integrable_gradSq`

The kinetic energy of a condensate in a trap `w ≥ 0` is finite.

```lean
theorem PhyslibColdAtoms.DiluteGas.IsCondensate.integrable_gradSq {w : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ w x) {c ν : ℝ} (hc : 0 ≤ c) (hν : 0 ≤ ν)
  {φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} (h : PhyslibColdAtoms.DiluteGas.IsCondensate w c ν φ) :
  MeasureTheory.Integrable (PhyslibColdAtoms.ManyAtoms.gradSq fun x => ↑(φ x)) MeasureTheory.volume
```

Hypotheses:

- `h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ w x`
- `hc : 0 ≤ c`
- `hν : 0 ≤ ν`
- `h : PhyslibColdAtoms.DiluteGas.IsCondensate w c ν φ`

## E. The state exists

### `PhyslibColdAtoms.DiluteGas.exists_condensate`

**The condensate state exists**: in a trap `w ≥ 0` that is continuously differentiable and grows at infinity,
with a repulsion `c ≥ 0`, the equation `-Δφ + wφ + 2cφ³ = νφ` has a solution `φ > 0` with two continuous
derivatives, that holds one atom, goes to zero far away, and has a finite energy.

```lean
theorem PhyslibColdAtoms.DiluteGas.exists_condensate {w : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hw : ContDiff ℝ 1 w) (h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ w x)
  (hinf : Filter.Tendsto w (Filter.cocompact (PhyslibColdAtoms.ManyAtoms.Pos 3)) Filter.atTop)
  {c : ℝ} (hc : 0 ≤ c) :
  ∃ φ ν,
    PhyslibColdAtoms.DiluteGas.IsCondensate w c ν φ ∧
      MeasureTheory.Integrable (PhyslibColdAtoms.ManyAtoms.gradSq fun x => ↑(φ x))
          MeasureTheory.volume ∧
        MeasureTheory.Integrable (fun x => w x * φ x ^ 2) MeasureTheory.volume
```

Hypotheses:

- `hw : ContDiff ℝ 1 w`
- `h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ w x`
- `hinf : Filter.Tendsto w (Filter.cocompact (PhyslibColdAtoms.ManyAtoms.Pos 3)) Filter.atTop`
- `hc : 0 ≤ c`
