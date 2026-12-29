# Dark survival under momentum changes

Module `PhyslibColdAtoms.Trap.ShelvingRecoil`, source [`PhyslibColdAtoms/Trap/ShelvingRecoil.lean`](../../../PhyslibColdAtoms/Trap/ShelvingRecoil.lean).

## Overview

Summing the unnormalised populations over all momentum labels leaves
only two direct routes out of the quiet dark population, incoherent
return and independent background. The detuning and the redistribution
of spontaneous emission can change the population that enters the
dark state, but this contribution is always nonnegative.

## Key results

* `mass_flow` gives conservation when both detector rates vanish.
* `dark_weight` bounds the remaining dark population at every time.
* `weight_quiet` identifies both terms of the dark population balance.

## Hypotheses

Start with a classical mixture of positive matrices. Only bright emission
and independent background register. The detector has fixed efficiency
during each live interval. The estimates allow arbitrary initial
momentum weights. No stationarity is assumed for the atom in flight.

### `PhyslibColdAtoms.Doppler.ShelvingMotion.mass`

Total probability of the selected subensemble.

```lean
def PhyslibColdAtoms.Doppler.ShelvingMotion.mass {σ : Type} [Fintype σ] :
  (σ → PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat) →L[ℝ] ℝ
```

Definition:

```lean
def mass : (E) →L[ℝ] ℝ :=
  ∑ i, (Complex.reCLM.comp
    ((traceLinearMap (Fin 3) ℂ ℂ).toContinuousLinearMap.restrictScalars ℝ)).comp
      (ContinuousLinearMap.proj i : (E) →L[ℝ] Mat)
```

### `PhyslibColdAtoms.Doppler.ShelvingMotion.mass_apply`

The total mass is the sum of the traces of all momentum blocks.

```lean
theorem PhyslibColdAtoms.Doppler.ShelvingMotion.mass_apply {σ : Type} [Fintype σ]
  (x : σ → PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat) :
  PhyslibColdAtoms.Doppler.ShelvingMotion.mass x = ∑ i, (Matrix.trace (x i)).re
```

### `PhyslibColdAtoms.Doppler.ShelvingMotion.weight`

Probability in all dark blocks, before conditioning.

```lean
def PhyslibColdAtoms.Doppler.ShelvingMotion.weight {σ : Type} [Fintype σ] :
  (σ → PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat) →L[ℝ] ℝ
```

Definition:

```lean
def weight : (E) →L[ℝ] ℝ :=
  let entry : Mat →ₗ[ℂ] ℂ :=
    ⟨⟨fun A => A 2 2, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  ∑ i, (Complex.reCLM.comp (entry.toContinuousLinearMap.restrictScalars ℝ)).comp
    (ContinuousLinearMap.proj i : (E) →L[ℝ] Mat)
```

### `PhyslibColdAtoms.Doppler.ShelvingMotion.weight_apply`

Add the dark populations of all momentum blocks.

```lean
theorem PhyslibColdAtoms.Doppler.ShelvingMotion.weight_apply {σ : Type} [Fintype σ]
  (x : σ → PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat) :
  PhyslibColdAtoms.Doppler.ShelvingMotion.weight x =
    ∑ i, PhyslibQuantumMechanics.AtomicPhysics.Shelving.dark (x i)
```

### `PhyslibColdAtoms.Doppler.ShelvingMotion.flow_zero`

An empty time interval leaves the ensemble unchanged.

```lean
theorem PhyslibColdAtoms.Doppler.ShelvingMotion.flow_zero {σ : Type} [Fintype σ]
  (P : PhyslibColdAtoms.Doppler.ShelvingMotion.Model σ) (Γ Δ Ω β κ η b : ℝ) :
  PhyslibColdAtoms.Doppler.ShelvingMotion.flow P Γ Δ Ω β κ η b 0 = 1
```

### `PhyslibColdAtoms.Doppler.ShelvingMotion.flow_deriv`

The momentum-resolved exponential solves the quiet evolution equation.

```lean
theorem PhyslibColdAtoms.Doppler.ShelvingMotion.flow_deriv {σ : Type} [Fintype σ]
  (P : PhyslibColdAtoms.Doppler.ShelvingMotion.Model σ) (Γ Δ Ω β κ η b : ℝ)
  (x : σ → PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat) (t : ℝ) :
  HasDerivAt (fun s => (PhyslibColdAtoms.Doppler.ShelvingMotion.flow P Γ Δ Ω β κ η b s) x)
    ((PhyslibColdAtoms.Doppler.ShelvingMotion.quiet P Γ Δ Ω β κ η b)
      ((PhyslibColdAtoms.Doppler.ShelvingMotion.flow P Γ Δ Ω β κ η b t) x))
    t
```

### `PhyslibColdAtoms.Doppler.ShelvingMotion.mass_quiet`

The no-count loss rate contains exactly the two observed channels.

```lean
theorem PhyslibColdAtoms.Doppler.ShelvingMotion.mass_quiet {σ : Type} [Fintype σ]
  (P : PhyslibColdAtoms.Doppler.ShelvingMotion.Model σ) (Γ Δ Ω β κ η b : ℝ)
  (x : σ → PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat) :
  PhyslibColdAtoms.Doppler.ShelvingMotion.mass
      ((PhyslibColdAtoms.Doppler.ShelvingMotion.quiet P Γ Δ Ω β κ η b) x) =
    -η * ∑ i, PhyslibQuantumMechanics.AtomicPhysics.Shelving.brightRate Γ β (x i) -
      b * PhyslibColdAtoms.Doppler.ShelvingMotion.mass x
```

### `PhyslibColdAtoms.Doppler.ShelvingMotion.mass_flow`

Conservation through an unobserved gap, including all recoils.

```lean
theorem PhyslibColdAtoms.Doppler.ShelvingMotion.mass_flow {σ : Type} [Fintype σ]
  (P : PhyslibColdAtoms.Doppler.ShelvingMotion.Model σ) (Γ Δ Ω β κ t : ℝ)
  (x : σ → PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat) :
  PhyslibColdAtoms.Doppler.ShelvingMotion.mass
      ((PhyslibColdAtoms.Doppler.ShelvingMotion.flow P Γ Δ Ω β κ 0 0 t) x) =
    PhyslibColdAtoms.Doppler.ShelvingMotion.mass x
```

### `PhyslibColdAtoms.Doppler.ShelvingMotion.mass_le`

Requiring silence over any nonnegative duration can only reduce the mass.

```lean
theorem PhyslibColdAtoms.Doppler.ShelvingMotion.mass_le {σ : Type} [Fintype σ]
  (P : PhyslibColdAtoms.Doppler.ShelvingMotion.Model σ) {Γ : ℝ} (Δ Ω : ℝ) {β η b t : ℝ} (hΓ : 0 ≤ Γ)
  (hβ : β ∈ Set.Icc 0 1) (hη : η ∈ Set.Icc 0 1) (hb : 0 ≤ b) (ht : 0 ≤ t) (κ : ℝ)
  {x : σ → PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat}
  (hx : ∀ (i : σ), Matrix.PosSemidef (x i)) :
  PhyslibColdAtoms.Doppler.ShelvingMotion.mass
      ((PhyslibColdAtoms.Doppler.ShelvingMotion.flow P Γ Δ Ω β κ η b t) x) ≤
    PhyslibColdAtoms.Doppler.ShelvingMotion.mass x
```

Hypotheses:

- `hΓ : 0 ≤ Γ`
- `hβ : β ∈ Set.Icc 0 1`
- `hη : η ∈ Set.Icc 0 1`
- `hb : 0 ≤ b`
- `ht : 0 ≤ t`
- `hx : ∀ (i : σ), Matrix.PosSemidef (x i)`

### `PhyslibColdAtoms.Doppler.ShelvingMotion.weight_quiet`

Summing across labels eliminates recoil transport from the dark
balance. In particular, the direct loss is independent of η.

```lean
theorem PhyslibColdAtoms.Doppler.ShelvingMotion.weight_quiet {σ : Type} [Fintype σ]
  (P : PhyslibColdAtoms.Doppler.ShelvingMotion.Model σ) {Γ : ℝ} (Δ Ω : ℝ) {β κ : ℝ} (hΓ : 0 ≤ Γ)
  (hβ : β ∈ Set.Icc 0 1) (hκ : 0 ≤ κ) (η b : ℝ)
  (x : σ → PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat) :
  PhyslibColdAtoms.Doppler.ShelvingMotion.weight
      ((PhyslibColdAtoms.Doppler.ShelvingMotion.quiet P Γ Δ Ω β κ η b) x) =
    β * Γ * ∑ i, (x i 1 1).re - (κ + b) * PhyslibColdAtoms.Doppler.ShelvingMotion.weight x
```

Hypotheses:

- `hΓ : 0 ≤ Γ`
- `hβ : β ∈ Set.Icc 0 1`
- `hκ : 0 ≤ κ`

### `PhyslibColdAtoms.Doppler.ShelvingMotion.dark_weight`

A contribution from trajectories initially dark that neither
returned nor produced a background count by time T.

```lean
theorem PhyslibColdAtoms.Doppler.ShelvingMotion.dark_weight {σ : Type} [Fintype σ]
  (P : PhyslibColdAtoms.Doppler.ShelvingMotion.Model σ) {Γ : ℝ} (Δ Ω : ℝ) {β κ η T : ℝ} (hΓ : 0 ≤ Γ)
  (hβ : β ∈ Set.Icc 0 1) (hκ : 0 ≤ κ) (hη : η ≤ 1) (b : ℝ) (hT : 0 ≤ T)
  {x : σ → PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat}
  (hx : ∀ (i : σ), Matrix.PosSemidef (x i)) :
  PhyslibColdAtoms.Doppler.ShelvingMotion.weight x * Real.exp (-(κ + b) * T) ≤
    PhyslibColdAtoms.Doppler.ShelvingMotion.weight
      ((PhyslibColdAtoms.Doppler.ShelvingMotion.flow P Γ Δ Ω β κ η b T) x)
```

Hypotheses:

- `hΓ : 0 ≤ Γ`
- `hβ : β ∈ Set.Icc 0 1`
- `hκ : 0 ≤ κ`
- `hη : η ≤ 1`
- `hT : 0 ≤ T`
- `hx : ∀ (i : σ), Matrix.PosSemidef (x i)`
