# Recoil transport with a dark level

Module `PhyslibColdAtoms.Trap.ShelvingTransport`, source [`PhyslibColdAtoms/Trap/ShelvingTransport.lean`](../../../PhyslibColdAtoms/Trap/ShelvingTransport.lean).

## Overview

The classical label stores a Doppler shift u. The coherent drive
uses detuning Δ − u. Each bright or dark branch of spontaneous
decay and each incoherent return has its own law of momentum transfer.
A missed bright emission still moves the atom. A background count
removes a trajectory from the quiet record without moving the atom.

## Key results

* `sum_quiet` cancels the redistribution of each of the three jumps
  separately, keeping the drive at the detuning of the source label.
* `flow_positive` gives positivity of every momentum block after a quiet
  interval, including a free interval with both detection rates zero.

## Hypotheses

The classical labels form a finite set with no coherence between labels.
All three transition tables are stochastic. The detector registers a
fraction η of the bright emissions and no dark emissions or returns.
The no-record interpretation uses 0 ≤ η ≤ 1 and nonnegative background
rate b. The classical routing table may include a momentum cutoff.

### `PhyslibColdAtoms.Doppler.ShelvingMotion.Model`

Channel 0 is bright emission, 1 is shelving and 2 is return.
Each row starts at the current momentum and selects the next one.

```lean
structure PhyslibColdAtoms.Doppler.ShelvingMotion.Model (σ : Type) [Fintype σ] : Type
```

Definition:

```lean
structure Model (σ : Type) [Fintype σ] where
  shift : σ → ℝ
  step : Fin 3 → σ → σ → ℝ
  pos : ∀ c i j, 0 ≤ step c i j
  row : ∀ c i, ∑ j, step c i j = 1
```

### `PhyslibColdAtoms.Doppler.ShelvingMotion.quiet`

Momentum-resolved generator conditional on zero observed counts.
At η = b = 0 it describes all trajectories.

```lean
def PhyslibColdAtoms.Doppler.ShelvingMotion.quiet {σ : Type} [Fintype σ]
  (P : PhyslibColdAtoms.Doppler.ShelvingMotion.Model σ) (Γ Δ Ω β κ η b : ℝ) :
  (σ → PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat) →L[ℂ]
    σ → PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat
```

Definition:

```lean
def quiet (P : Model σ) (Γ Δ Ω β κ η b : ℝ) : Op :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x i => driftAt P Γ Δ Ω β κ b i * x i +
      x i * (driftAt P Γ Δ Ω β κ b i)ᴴ + gain P Γ β κ η x i
    map_add' := by
      intro x y
      ext1 i
      simp only [Pi.add_apply, gain, Matrix.mul_add, Matrix.add_mul, smul_add,
        Finset.sum_add_distrib]
      abel
    map_smul' := by
      intro z x
      ext1 i
      simp only [gain, Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul, smul_add,
        RingHom.id_apply, Finset.smul_sum]
      refine congrArg (fun t : Mat => (_ : Mat) + t) ?_
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      rw [smul_comm z, smul_comm z] }
```

### `PhyslibColdAtoms.Doppler.ShelvingMotion.flow`

Evolution of the subnormalised ensemble with no registered events.

```lean
def PhyslibColdAtoms.Doppler.ShelvingMotion.flow {σ : Type} [Fintype σ]
  (P : PhyslibColdAtoms.Doppler.ShelvingMotion.Model σ) (Γ Δ Ω β κ η b t : ℝ) :
  (σ → PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat) →L[ℂ]
    σ → PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat
```

Definition:

```lean
def flow (P : Model σ) (Γ Δ Ω β κ η b t : ℝ) : Op :=
  exp ((t : ℂ) • quiet P Γ Δ Ω β κ η b)
```

### `PhyslibColdAtoms.Doppler.ShelvingMotion.sum_quiet`

After summing over destinations the three gains return to their
source terms. Removal of detected bright jumps and the background are
the only changes from the sum of local Lindblad generators.

```lean
theorem PhyslibColdAtoms.Doppler.ShelvingMotion.sum_quiet {σ : Type} [Fintype σ]
  (P : PhyslibColdAtoms.Doppler.ShelvingMotion.Model σ) (Γ Δ Ω β κ η b : ℝ)
  (x : σ → PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat) :
  ∑ i, (PhyslibColdAtoms.Doppler.ShelvingMotion.quiet P Γ Δ Ω β κ η b) x i =
    ∑ i,
      ((PhyslibQuantumMechanics.Lindblad.generator
              (PhyslibQuantumMechanics.AtomicPhysics.Shelving.drive (Δ - P.shift i) Ω)
              (PhyslibQuantumMechanics.AtomicPhysics.Shelving.jumps Γ β κ))
            (x i) -
          ↑η •
            (PhyslibQuantumMechanics.AtomicPhysics.Shelving.jumps Γ β κ 0 * x i *
              Matrix.conjTranspose (PhyslibQuantumMechanics.AtomicPhysics.Shelving.jumps Γ β κ 0)) -
        ↑b • x i)
```

### `PhyslibColdAtoms.Doppler.ShelvingMotion.flow_positive`

Each time step is a blockwise congruence plus a positive mixture
of incoming jumps, up to a quadratic correction that vanishes in the limit.

```lean
theorem PhyslibColdAtoms.Doppler.ShelvingMotion.flow_positive {σ : Type} [Fintype σ]
  (P : PhyslibColdAtoms.Doppler.ShelvingMotion.Model σ) (Γ Δ Ω β κ b : ℝ) {η t : ℝ} (hη : η ≤ 1)
  (ht : 0 ≤ t) {x : σ → PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat}
  (hx : ∀ (i : σ), Matrix.PosSemidef (x i)) (i : σ) :
  Matrix.PosSemidef ((PhyslibColdAtoms.Doppler.ShelvingMotion.flow P Γ Δ Ω β κ η b t) x i)
```

Hypotheses:

- `hη : η ≤ 1`
- `ht : 0 ≤ t`
- `hx : ∀ (i : σ), Matrix.PosSemidef (x i)`

### `PhyslibColdAtoms.Doppler.ShelvingMotion.click`

The registered gain includes transferred bright population and background.

```lean
def PhyslibColdAtoms.Doppler.ShelvingMotion.click {σ : Type} [Fintype σ]
  (P : PhyslibColdAtoms.Doppler.ShelvingMotion.Model σ) (Γ Δ Ω β κ η b : ℝ) :
  (σ → PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat) →L[ℂ]
    σ → PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat
```

Definition:

```lean
def click (P : Model σ) (Γ Δ Ω β κ η b : ℝ) : Op :=
  quiet P Γ Δ Ω β κ 0 0 - quiet P Γ Δ Ω β κ η b
```

### `PhyslibColdAtoms.Doppler.ShelvingMotion.generator_sum`

Splitting the no-count and registered parts does not change the
unconditional dynamics.

```lean
theorem PhyslibColdAtoms.Doppler.ShelvingMotion.generator_sum {σ : Type} [Fintype σ]
  (P : PhyslibColdAtoms.Doppler.ShelvingMotion.Model σ) (Γ Δ Ω β κ η b : ℝ) :
  PhyslibColdAtoms.Doppler.ShelvingMotion.quiet P Γ Δ Ω β κ η b +
      PhyslibColdAtoms.Doppler.ShelvingMotion.click P Γ Δ Ω β κ η b =
    PhyslibColdAtoms.Doppler.ShelvingMotion.quiet P Γ Δ Ω β κ 0 0
```

### `PhyslibColdAtoms.Doppler.ShelvingMotion.click_positive`

Both registered channels preserve positivity, including recoil of bright decays.

```lean
theorem PhyslibColdAtoms.Doppler.ShelvingMotion.click_positive {σ : Type} [Fintype σ]
  (P : PhyslibColdAtoms.Doppler.ShelvingMotion.Model σ) (Γ Δ Ω β κ : ℝ) {η b : ℝ} (hη : 0 ≤ η)
  (hb : 0 ≤ b) {x : σ → PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat}
  (hx : ∀ (i : σ), Matrix.PosSemidef (x i)) (i : σ) :
  Matrix.PosSemidef ((PhyslibColdAtoms.Doppler.ShelvingMotion.click P Γ Δ Ω β κ η b) x i)
```

Hypotheses:

- `hη : 0 ≤ η`
- `hb : 0 ≤ b`
- `hx : ∀ (i : σ), Matrix.PosSemidef (x i)`

### `PhyslibColdAtoms.Doppler.ShelvingMotion.Model.three`

For each jump and starting momentum, the three entries of next
give destinations for emission cosines −1, 0 and 1. Multiple cosines
may yield the same label, for instance at a boundary.

```lean
def PhyslibColdAtoms.Doppler.ShelvingMotion.Model.three {σ : Type} [Fintype σ] [DecidableEq σ]
  (shift : σ → ℝ) (next : Fin 3 → σ → Fin 3 → σ) : PhyslibColdAtoms.Doppler.ShelvingMotion.Model σ
```

Definition:

```lean
def Model.three [DecidableEq σ] (shift : σ → ℝ) (next : Fin 3 → σ → Fin 3 → σ) :
    Model σ where
  shift := shift
  step c i j := ((if next c i 0 = j then 1 else 0) +
    (if next c i 1 = j then 4 else 0) + (if next c i 2 = j then 1 else 0)) / 6
  pos _ _ _ := by split_ifs <;> norm_num
  row c i := by
    rw [← Finset.sum_div]
    simp [Finset.sum_add_distrib]
    norm_num
```
