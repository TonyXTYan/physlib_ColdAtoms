# Bell tests with waves that settle

Module `PhyslibColdAtoms.Scattering.BranchLimits`, source [`PhyslibColdAtoms/Scattering/BranchLimits.lean`](../../../PhyslibColdAtoms/Scattering/BranchLimits.lean).

## Overview

The correlations of `PacketBell` depend on the two branches only through their overlap and their
weight, so they are continuous in the mean square. This file has the two limits that a Bell test after a
collision needs: branches that settle at late times, and selections that become small.

## Key results

* `packetCorr_splitter_eq` : the correlation is `-2 Re(e^{-i(φ_A + φ_B)} ⟨u, w⟩)/(⟨u, u⟩ + ⟨w, w⟩)`.
* `tendsto_packetCorr`, `tendsto_bellS` : **if the two branches settle, so does every correlation**.
* `tendsto_visibility_ball` : **small selections**: the contrast tends to that of two sharp momenta.
* `visibility_total` : a total momentum whose amplitude is a common factor of both branches does not
  matter.

## Hypotheses

Ideal pulses, as in `PacketBell`. The branches are square integrable; for small selections they are
continuous.

### `PhyslibColdAtoms.Scattering.packetCorr_splitter_eq`

The correlation for ideal pulses, from the overlap and the weight alone.

```lean
theorem PhyslibColdAtoms.Scattering.packetCorr_splitter_eq.{u_1} {X : Type u_1} [MeasurableSpace X]
  {ν : MeasureTheory.Measure X} {u w : X → ℂ} (hu : MeasureTheory.MemLp u 2 ν)
  (hw : MeasureTheory.MemLp w 2 ν) (h0 : 0 < PhyslibColdAtoms.Scattering.branchWeight ν u w)
  (φA φB : ℝ) :
  PhyslibColdAtoms.Scattering.packetCorr ν (fun x => PhyslibQuantumMechanics.Bragg.splitter φA)
      (fun x => PhyslibQuantumMechanics.Bragg.splitter φB) u w =
    -(2 *
          (PhyslibQuantumMechanics.Bragg.ph (-(φA + φB)) *
              PhyslibColdAtoms.Scattering.branchOverlap ν u w).re /
        PhyslibColdAtoms.Scattering.branchWeight ν u w)
```

Hypotheses:

- `hu : MeasureTheory.MemLp u 2 ν`
- `hw : MeasureTheory.MemLp w 2 ν`
- `h0 : 0 < PhyslibColdAtoms.Scattering.branchWeight ν u w`

### `PhyslibColdAtoms.Scattering.branchOverlap_eq_inner`

```lean
theorem PhyslibColdAtoms.Scattering.branchOverlap_eq_inner.{u_1} {X : Type u_1} [MeasurableSpace X]
  {ν : MeasureTheory.Measure X} {u w : X → ℂ} (hu : MeasureTheory.MemLp u 2 ν)
  (hw : MeasureTheory.MemLp w 2 ν) :
  PhyslibColdAtoms.Scattering.branchOverlap ν u w =
    inner ℂ (MeasureTheory.MemLp.toLp u hu) (MeasureTheory.MemLp.toLp w hw)
```

Hypotheses:

- `hu : MeasureTheory.MemLp u 2 ν`
- `hw : MeasureTheory.MemLp w 2 ν`

### `PhyslibColdAtoms.Scattering.branchWeight_eq_norm`

```lean
theorem PhyslibColdAtoms.Scattering.branchWeight_eq_norm.{u_1} {X : Type u_1} [MeasurableSpace X]
  {ν : MeasureTheory.Measure X} {u w : X → ℂ} (hu : MeasureTheory.MemLp u 2 ν)
  (hw : MeasureTheory.MemLp w 2 ν) :
  PhyslibColdAtoms.Scattering.branchWeight ν u w =
    ‖MeasureTheory.MemLp.toLp u hu‖ ^ 2 + ‖MeasureTheory.MemLp.toLp w hw‖ ^ 2
```

Hypotheses:

- `hu : MeasureTheory.MemLp u 2 ν`
- `hw : MeasureTheory.MemLp w 2 ν`

### `PhyslibColdAtoms.Scattering.tendsto_toLp`

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_toLp.{u_1, u_2} {X : Type u_1} [MeasurableSpace X]
  {ν : MeasureTheory.Measure X} {u : X → ℂ} {ι : Type u_2} {T : Filter ι} {f : ι → X → ℂ}
  (hf : ∀ (t : ι), MeasureTheory.MemLp (f t) 2 ν) (hu : MeasureTheory.MemLp u 2 ν)
  (h : Filter.Tendsto (fun t => ∫ (x : X), ‖f t x - u x‖ ^ 2 ∂ν) T (nhds 0)) :
  Filter.Tendsto (fun t => MeasureTheory.MemLp.toLp (f t) ⋯) T
    (nhds (MeasureTheory.MemLp.toLp u hu))
```

Hypotheses:

- `hf : ∀ (t : ι), MeasureTheory.MemLp (f t) 2 ν`
- `hu : MeasureTheory.MemLp u 2 ν`
- `h : Filter.Tendsto (fun t => ∫ (x : X), ‖f t x - u x‖ ^ 2 ∂ν) T (nhds 0)`

### `PhyslibColdAtoms.Scattering.tendsto_overlap_weight`

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_overlap_weight.{u_1, u_2} {X : Type u_1} [MeasurableSpace X]
  {ν : MeasureTheory.Measure X} {u w : X → ℂ} {ι : Type u_2} {T : Filter ι} {f g : ι → X → ℂ}
  (hf : ∀ (t : ι), MeasureTheory.MemLp (f t) 2 ν) (hg : ∀ (t : ι), MeasureTheory.MemLp (g t) 2 ν)
  (hu : MeasureTheory.MemLp u 2 ν) (hw : MeasureTheory.MemLp w 2 ν)
  (h1 : Filter.Tendsto (fun t => ∫ (x : X), ‖f t x - u x‖ ^ 2 ∂ν) T (nhds 0))
  (h2 : Filter.Tendsto (fun t => ∫ (x : X), ‖g t x - w x‖ ^ 2 ∂ν) T (nhds 0)) :
  Filter.Tendsto (fun t => PhyslibColdAtoms.Scattering.branchOverlap ν (f t) (g t)) T
      (nhds (PhyslibColdAtoms.Scattering.branchOverlap ν u w)) ∧
    Filter.Tendsto (fun t => PhyslibColdAtoms.Scattering.branchWeight ν (f t) (g t)) T
      (nhds (PhyslibColdAtoms.Scattering.branchWeight ν u w))
```

Hypotheses:

- `hf : ∀ (t : ι), MeasureTheory.MemLp (f t) 2 ν`
- `hg : ∀ (t : ι), MeasureTheory.MemLp (g t) 2 ν`
- `hu : MeasureTheory.MemLp u 2 ν`
- `hw : MeasureTheory.MemLp w 2 ν`
- `h1 : Filter.Tendsto (fun t => ∫ (x : X), ‖f t x - u x‖ ^ 2 ∂ν) T (nhds 0)`
- `h2 : Filter.Tendsto (fun t => ∫ (x : X), ‖g t x - w x‖ ^ 2 ∂ν) T (nhds 0)`

### `PhyslibColdAtoms.Scattering.tendsto_packetCorr`

**If the two branches settle in the mean square, so does the correlation** for any laser phases.

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_packetCorr.{u_1, u_2} {X : Type u_1} [MeasurableSpace X]
  {ν : MeasureTheory.Measure X} {u w : X → ℂ} {ι : Type u_2} {T : Filter ι} {f g : ι → X → ℂ}
  (hf : ∀ (t : ι), MeasureTheory.MemLp (f t) 2 ν) (hg : ∀ (t : ι), MeasureTheory.MemLp (g t) 2 ν)
  (hu : MeasureTheory.MemLp u 2 ν) (hw : MeasureTheory.MemLp w 2 ν)
  (h1 : Filter.Tendsto (fun t => ∫ (x : X), ‖f t x - u x‖ ^ 2 ∂ν) T (nhds 0))
  (h2 : Filter.Tendsto (fun t => ∫ (x : X), ‖g t x - w x‖ ^ 2 ∂ν) T (nhds 0))
  (h0 : 0 < PhyslibColdAtoms.Scattering.branchWeight ν u w) (φA φB : ℝ) :
  Filter.Tendsto
    (fun t =>
      PhyslibColdAtoms.Scattering.packetCorr ν (fun x => PhyslibQuantumMechanics.Bragg.splitter φA)
        (fun x => PhyslibQuantumMechanics.Bragg.splitter φB) (f t) (g t))
    T
    (nhds
      (PhyslibColdAtoms.Scattering.packetCorr ν (fun x => PhyslibQuantumMechanics.Bragg.splitter φA)
        (fun x => PhyslibQuantumMechanics.Bragg.splitter φB) u w))
```

Hypotheses:

- `hf : ∀ (t : ι), MeasureTheory.MemLp (f t) 2 ν`
- `hg : ∀ (t : ι), MeasureTheory.MemLp (g t) 2 ν`
- `hu : MeasureTheory.MemLp u 2 ν`
- `hw : MeasureTheory.MemLp w 2 ν`
- `h1 : Filter.Tendsto (fun t => ∫ (x : X), ‖f t x - u x‖ ^ 2 ∂ν) T (nhds 0)`
- `h2 : Filter.Tendsto (fun t => ∫ (x : X), ‖g t x - w x‖ ^ 2 ∂ν) T (nhds 0)`
- `h0 : 0 < PhyslibColdAtoms.Scattering.branchWeight ν u w`

### `PhyslibColdAtoms.Scattering.tendsto_bellS`

The CHSH value settles too, for any four laser phases.

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_bellS.{u_1, u_2} {X : Type u_1} [MeasurableSpace X]
  {ν : MeasureTheory.Measure X} {u w : X → ℂ} {ι : Type u_2} {T : Filter ι} {f g : ι → X → ℂ}
  (hf : ∀ (t : ι), MeasureTheory.MemLp (f t) 2 ν) (hg : ∀ (t : ι), MeasureTheory.MemLp (g t) 2 ν)
  (hu : MeasureTheory.MemLp u 2 ν) (hw : MeasureTheory.MemLp w 2 ν)
  (h1 : Filter.Tendsto (fun t => ∫ (x : X), ‖f t x - u x‖ ^ 2 ∂ν) T (nhds 0))
  (h2 : Filter.Tendsto (fun t => ∫ (x : X), ‖g t x - w x‖ ^ 2 ∂ν) T (nhds 0))
  (h0 : 0 < PhyslibColdAtoms.Scattering.branchWeight ν u w) (a₀ a₁ b₀ b₁ : ℝ) :
  Filter.Tendsto
    (fun t =>
      PhyslibQuantumMechanics.Bell.bellS
        (fun φA φB =>
          PhyslibColdAtoms.Scattering.packetCorr ν
            (fun x => PhyslibQuantumMechanics.Bragg.splitter φA)
            (fun x => PhyslibQuantumMechanics.Bragg.splitter φB) (f t) (g t))
        a₀ a₁ b₀ b₁)
    T
    (nhds
      (PhyslibQuantumMechanics.Bell.bellS
        (fun φA φB =>
          PhyslibColdAtoms.Scattering.packetCorr ν
            (fun x => PhyslibQuantumMechanics.Bragg.splitter φA)
            (fun x => PhyslibQuantumMechanics.Bragg.splitter φB) u w)
        a₀ a₁ b₀ b₁))
```

Hypotheses:

- `hf : ∀ (t : ι), MeasureTheory.MemLp (f t) 2 ν`
- `hg : ∀ (t : ι), MeasureTheory.MemLp (g t) 2 ν`
- `hu : MeasureTheory.MemLp u 2 ν`
- `hw : MeasureTheory.MemLp w 2 ν`
- `h1 : Filter.Tendsto (fun t => ∫ (x : X), ‖f t x - u x‖ ^ 2 ∂ν) T (nhds 0)`
- `h2 : Filter.Tendsto (fun t => ∫ (x : X), ‖g t x - w x‖ ^ 2 ∂ν) T (nhds 0)`
- `h0 : 0 < PhyslibColdAtoms.Scattering.branchWeight ν u w`

## B. Small selections

### `PhyslibColdAtoms.Scattering.tendsto_average_ball`

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_average_ball.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E] {g : PhyslibColdAtoms.Scattering.Space3 → E}
  (hg : Continuous g) :
  Filter.Tendsto
    (fun η =>
      (MeasureTheory.volume.real (Metric.ball 0 η))⁻¹ •
        ∫ (x : PhyslibColdAtoms.Scattering.Space3) in Metric.ball 0 η, g x)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds (g 0))
```

Hypotheses:

- `[CompleteSpace E]`
- `hg : Continuous g`

### `PhyslibColdAtoms.Scattering.eventually_weight_pos`

```lean
theorem PhyslibColdAtoms.Scattering.eventually_weight_pos {u w : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hu : Continuous u) (hw : Continuous w) (h0 : 0 < ‖u 0‖ ^ 2 + ‖w 0‖ ^ 2) :
  ∀ᶠ (η : ℝ) in nhdsWithin 0 (Set.Ioi 0),
    0 <
      PhyslibColdAtoms.Scattering.branchWeight (MeasureTheory.volume.restrict (Metric.ball 0 η)) u w
```

Hypotheses:

- `hu : Continuous u`
- `hw : Continuous w`
- `h0 : 0 < ‖u 0‖ ^ 2 + ‖w 0‖ ^ 2`

### `PhyslibColdAtoms.Scattering.tendsto_visibility_ball`

**Small selections**: if the selections shrink, the contrast tends to that of two sharp momenta.

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_visibility_ball {u w : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hu : Continuous u) (hw : Continuous w) (h0 : 0 < ‖u 0‖ ^ 2 + ‖w 0‖ ^ 2) :
  Filter.Tendsto
    (fun η =>
      PhyslibColdAtoms.Scattering.visibility (MeasureTheory.volume.restrict (Metric.ball 0 η)) u w)
    (nhdsWithin 0 (Set.Ioi 0))
    (nhds
      (PhyslibColdAtoms.Scattering.visibility (MeasureTheory.Measure.dirac ()) (fun x => u 0)
        fun x => w 0))
```

Hypotheses:

- `hu : Continuous u`
- `hw : Continuous w`
- `h0 : 0 < ‖u 0‖ ^ 2 + ‖w 0‖ ^ 2`

## C. The total momentum

### `PhyslibColdAtoms.Scattering.visibility_total`

**A total momentum `P` does not matter if the wave is a product** of any amplitude `g(P)` and a wave of the
relative motion: the pulses move the two atoms of a pair by opposite momenta, so both branches have the same
factor `g`. If the branches depend on `P` in other ways, use `visibility_ge_of_slices`.

```lean
theorem PhyslibColdAtoms.Scattering.visibility_total.{u_1, u_2} {Λ : Type u_1} {X : Type u_2}
  [MeasurableSpace Λ] [MeasurableSpace X] {ρ : MeasureTheory.Measure Λ}
  {ν : MeasureTheory.Measure X} [MeasureTheory.SFinite ρ] [MeasureTheory.SFinite ν] {g : Λ → ℂ}
  (hg : ∫ (l : Λ), ‖g l‖ ^ 2 ∂ρ ≠ 0) (u w : X → ℂ) :
  (PhyslibColdAtoms.Scattering.visibility (ρ.prod ν) (fun y => g y.1 * u y.2) fun y =>
      g y.1 * w y.2) =
    PhyslibColdAtoms.Scattering.visibility ν u w
```

Hypotheses:

- `[MeasureTheory.SFinite ρ]`
- `[MeasureTheory.SFinite ν]`
- `hg : ∫ (l : Λ), ‖g l‖ ^ 2 ∂ρ ≠ 0`
