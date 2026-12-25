# A pair with a total momentum that nobody records

Module `PhyslibColdAtoms.Scattering.PairMomentum`, source [`PhyslibColdAtoms/Scattering/PairMomentum.lean`](../../../PhyslibColdAtoms/Scattering/PairMomentum.lean).

## Overview

The relative wave of a pair can depend on its total momentum `P`. The collision and the pulses of a Bell test, which
move the two atoms by opposite momenta, leave `P` as it is. So `P` is a label: each value has its own relative wave
`Ψ P`, and the counts of all values add up. The best `S` is then `2√2 · 2|∫ O_P dP| / ∫ W_P dP`, with the overlap `O_P` and the
weight `W_P` of the two branches for each `P`.

## Key results

* `labelCorr`, `labelCorr_splitter` : the correlation of pairs with such a label; the overlaps add up.
* `labelCorr_eq_packetCorr` : it is that of one packet in the label and the offset together.
* `labelCorr_phase` : a phase that depends on the label alone, like that of the flight of the centre of mass, drops out.
* `fringe_chsh` : the best CHSH value of a fringe.
* `LongTail.settled`, `LongTail.tendsto_settled` : the momenta without the phase of the free flight, and their limit.
* `LongTail.tendsto_pairCHSH` : **`S` settles after the collision for any correlation** of total and relative momentum.

## Hypotheses

Those of `AllPackets` for the potential. The pulses are ideal for every total momentum and act long after the collision. The
relative wave depends continuously on `P` in the mean square.

## A. Pairs with a label that nobody records

### `PhyslibColdAtoms.Scattering.fringe`

The fringe of a Bell test with the overlap `O` and the weight `W`.

```lean
def PhyslibColdAtoms.Scattering.fringe (O : ℂ) (W φA φB : ℝ) : ℝ
```

Definition:

```lean
noncomputable def fringe (O : ℂ) (W φA φB : ℝ) : ℝ := -(2 * (ph (-(φA + φB)) * O).re / W)
```

### `PhyslibColdAtoms.Scattering.fringe_chsh`

**The best CHSH value of a fringe** is `2√2 · 2|O|/W`.

```lean
theorem PhyslibColdAtoms.Scattering.fringe_chsh (O : ℂ) (W : ℝ) :
  PhyslibQuantumMechanics.Bell.bellS (PhyslibColdAtoms.Scattering.fringe O W) O.arg
      (O.arg + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) =
    2 * √2 * (2 * ‖O‖ / W)
```

### `PhyslibColdAtoms.Scattering.tendsto_fringe_chsh`

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_fringe_chsh.{u_1} {ι : Type u_1} {T : Filter ι} {O : ι → ℂ}
  {W : ι → ℝ} {O' : ℂ} {W' : ℝ} (hO : Filter.Tendsto O T (nhds O'))
  (hW : Filter.Tendsto W T (nhds W')) (h0 : W' ≠ 0) (a₀ a₁ b₀ b₁ : ℝ) :
  Filter.Tendsto
    (fun i =>
      PhyslibQuantumMechanics.Bell.bellS (PhyslibColdAtoms.Scattering.fringe (O i) (W i)) a₀ a₁ b₀
        b₁)
    T
    (nhds
      (PhyslibQuantumMechanics.Bell.bellS (PhyslibColdAtoms.Scattering.fringe O' W') a₀ a₁ b₀ b₁))
```

Hypotheses:

- `hO : Filter.Tendsto O T (nhds O')`
- `hW : Filter.Tendsto W T (nhds W')`
- `h0 : W' ≠ 0`

### `PhyslibColdAtoms.Scattering.labelCorr`

The correlation of pairs with a label `P` that nobody records, such as their total momentum: the mean over the
pairs, each value of the label with its weight.

```lean
def PhyslibColdAtoms.Scattering.labelCorr.{u_1, u_2} {Λ : Type u_1} {X : Type u_2} [MeasurableSpace Λ]
  [MeasurableSpace X] (ρ : MeasureTheory.Measure Λ) (ν : MeasureTheory.Measure X)
  (U V : X → Matrix (Fin 2) (Fin 2) ℂ) (u w : Λ → X → ℂ) : ℝ
```

Definition:

```lean
noncomputable def labelCorr (ρ : Measure Λ) (ν : Measure X) (U V : X → Matrix (Fin 2) (Fin 2) ℂ) (u w : Λ → X → ℂ) : ℝ :=
  (∫ P, branchWeight ν (u P) (w P) * packetCorr ν U V (u P) (w P) ∂ρ) / ∫ P, branchWeight ν (u P) (w P) ∂ρ
```

### `PhyslibColdAtoms.Scattering.norm_branchOverlap_le`

```lean
theorem PhyslibColdAtoms.Scattering.norm_branchOverlap_le.{u_2} {X : Type u_2} [MeasurableSpace X]
  {ν : MeasureTheory.Measure X} {u w : X → ℂ} (hu : MeasureTheory.MemLp u 2 ν)
  (hw : MeasureTheory.MemLp w 2 ν) :
  ‖PhyslibColdAtoms.Scattering.branchOverlap ν u w‖ ≤
    PhyslibColdAtoms.Scattering.branchWeight ν u w / 2
```

Hypotheses:

- `hu : MeasureTheory.MemLp u 2 ν`
- `hw : MeasureTheory.MemLp w 2 ν`

### `PhyslibColdAtoms.Scattering.labelCorr_splitter`

With ideal pulses the overlaps of all values of the label add up.

```lean
theorem PhyslibColdAtoms.Scattering.labelCorr_splitter.{u_1, u_2} {Λ : Type u_1} {X : Type u_2}
  [MeasurableSpace Λ] [MeasurableSpace X] {ρ : MeasureTheory.Measure Λ}
  {ν : MeasureTheory.Measure X} {u w : Λ → X → ℂ} (hu : ∀ (P : Λ), MeasureTheory.MemLp (u P) 2 ν)
  (hw : ∀ (P : Λ), MeasureTheory.MemLp (w P) 2 ν)
  (hO :
    MeasureTheory.Integrable (fun P => PhyslibColdAtoms.Scattering.branchOverlap ν (u P) (w P)) ρ)
  (φA φB : ℝ) :
  PhyslibColdAtoms.Scattering.labelCorr ρ ν (fun x => PhyslibQuantumMechanics.Bragg.splitter φA)
      (fun x => PhyslibQuantumMechanics.Bragg.splitter φB) u w =
    PhyslibColdAtoms.Scattering.fringe
      (∫ (P : Λ), PhyslibColdAtoms.Scattering.branchOverlap ν (u P) (w P) ∂ρ)
      (∫ (P : Λ), PhyslibColdAtoms.Scattering.branchWeight ν (u P) (w P) ∂ρ) φA φB
```

Hypotheses:

- `hu : ∀ (P : Λ), MeasureTheory.MemLp (u P) 2 ν`
- `hw : ∀ (P : Λ), MeasureTheory.MemLp (w P) 2 ν`
- `hO : MeasureTheory.Integrable (fun P => PhyslibColdAtoms.Scattering.branchOverlap ν (u P) (w P)) ρ`

### `PhyslibColdAtoms.Scattering.labelCorr_eq_packetCorr`

The same as one packet that depends on the label and the offset together, where this wave is square integrable.

```lean
theorem PhyslibColdAtoms.Scattering.labelCorr_eq_packetCorr.{u_1, u_2} {Λ : Type u_1} {X : Type u_2}
  [MeasurableSpace Λ] [MeasurableSpace X] {ρ : MeasureTheory.Measure Λ}
  {ν : MeasureTheory.Measure X} {u w : Λ → X → ℂ} [MeasureTheory.SFinite ρ]
  [MeasureTheory.SFinite ν] (hu : ∀ (P : Λ), MeasureTheory.MemLp (u P) 2 ν)
  (hw : ∀ (P : Λ), MeasureTheory.MemLp (w P) 2 ν)
  (hu' : MeasureTheory.MemLp (fun y => u y.1 y.2) 2 (ρ.prod ν))
  (hw' : MeasureTheory.MemLp (fun y => w y.1 y.2) 2 (ρ.prod ν))
  (h0 :
    0 < PhyslibColdAtoms.Scattering.branchWeight (ρ.prod ν) (fun y => u y.1 y.2) fun y => w y.1 y.2)
  (φA φB : ℝ) :
  PhyslibColdAtoms.Scattering.labelCorr ρ ν (fun x => PhyslibQuantumMechanics.Bragg.splitter φA)
      (fun x => PhyslibQuantumMechanics.Bragg.splitter φB) u w =
    PhyslibColdAtoms.Scattering.packetCorr (ρ.prod ν)
      (fun x => PhyslibQuantumMechanics.Bragg.splitter φA)
      (fun x => PhyslibQuantumMechanics.Bragg.splitter φB) (fun y => u y.1 y.2) fun y => w y.1 y.2
```

Hypotheses:

- `[MeasureTheory.SFinite ρ]`
- `[MeasureTheory.SFinite ν]`
- `hu : ∀ (P : Λ), MeasureTheory.MemLp (u P) 2 ν`
- `hw : ∀ (P : Λ), MeasureTheory.MemLp (w P) 2 ν`
- `hu' : MeasureTheory.MemLp (fun y => u y.1 y.2) 2 (ρ.prod ν)`
- `hw' : MeasureTheory.MemLp (fun y => w y.1 y.2) 2 (ρ.prod ν)`
- `h0 : 0 < PhyslibColdAtoms.Scattering.branchWeight (ρ.prod ν) (fun y => u y.1 y.2) fun y => w y.1 y.2`

## B. The selections of a square-integrable wave

### `PhyslibColdAtoms.Scattering.selOverlap`

The overlap of the selections `p + B` and `p' + B`.

```lean
def PhyslibColdAtoms.Scattering.selOverlap (p p' : PhyslibColdAtoms.Scattering.Space3)
  (B : Set PhyslibColdAtoms.Scattering.Space3) (G : PhyslibColdAtoms.Scattering.Space3 → ℂ) : ℂ
```

Definition:

```lean
noncomputable def selOverlap (p p' : Space3) (B : Set Space3) (G : Space3 → ℂ) : ℂ :=
  branchOverlap (volume.restrict B) (fun x => G (p + x)) fun x => G (p' + x)
```

### `PhyslibColdAtoms.Scattering.selWeight`

The weight of the selections `p + B` and `p' + B`.

```lean
def PhyslibColdAtoms.Scattering.selWeight (p p' : PhyslibColdAtoms.Scattering.Space3)
  (B : Set PhyslibColdAtoms.Scattering.Space3) (G : PhyslibColdAtoms.Scattering.Space3 → ℂ) : ℝ
```

Definition:

```lean
noncomputable def selWeight (p p' : Space3) (B : Set Space3) (G : Space3 → ℂ) : ℝ :=
  branchWeight (volume.restrict B) (fun x => G (p + x)) fun x => G (p' + x)
```

### `PhyslibColdAtoms.Scattering.memLp_sel`

```lean
theorem PhyslibColdAtoms.Scattering.memLp_sel (B : Set PhyslibColdAtoms.Scattering.Space3)
  {G : PhyslibColdAtoms.Scattering.Space3 → ℂ} (h : MeasureTheory.MemLp G 2 MeasureTheory.volume)
  (q : PhyslibColdAtoms.Scattering.Space3) :
  MeasureTheory.MemLp (fun x => G (q + x)) 2 (MeasureTheory.volume.restrict B)
```

Hypotheses:

- `h : MeasureTheory.MemLp G 2 MeasureTheory.volume`

### `PhyslibColdAtoms.Scattering.sel_congr`

```lean
theorem PhyslibColdAtoms.Scattering.sel_congr (p p' : PhyslibColdAtoms.Scattering.Space3)
  (B : Set PhyslibColdAtoms.Scattering.Space3) {G G' : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (h : G =ᵐ[MeasureTheory.volume] G') :
  PhyslibColdAtoms.Scattering.selOverlap p p' B G =
      PhyslibColdAtoms.Scattering.selOverlap p p' B G' ∧
    PhyslibColdAtoms.Scattering.selWeight p p' B G = PhyslibColdAtoms.Scattering.selWeight p p' B G'
```

Hypotheses:

- `h : G =ᵐ[MeasureTheory.volume] G'`

### `PhyslibColdAtoms.Scattering.selWeight_nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.selWeight_nonneg (p p' : PhyslibColdAtoms.Scattering.Space3)
  (B : Set PhyslibColdAtoms.Scattering.Space3) (G : PhyslibColdAtoms.Scattering.Space3 → ℂ) :
  0 ≤ PhyslibColdAtoms.Scattering.selWeight p p' B G
```

### `PhyslibColdAtoms.Scattering.norm_selOverlap_le`

```lean
theorem PhyslibColdAtoms.Scattering.norm_selOverlap_le (p p' : PhyslibColdAtoms.Scattering.Space3)
  (B : Set PhyslibColdAtoms.Scattering.Space3) {G : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (h : MeasureTheory.MemLp G 2 MeasureTheory.volume) :
  ‖PhyslibColdAtoms.Scattering.selOverlap p p' B G‖ ≤
    PhyslibColdAtoms.Scattering.selWeight p p' B G / 2
```

Hypotheses:

- `h : MeasureTheory.MemLp G 2 MeasureTheory.volume`

### `PhyslibColdAtoms.Scattering.integral_sel_le`

```lean
theorem PhyslibColdAtoms.Scattering.integral_sel_le (B : Set PhyslibColdAtoms.Scattering.Space3)
  {G : PhyslibColdAtoms.Scattering.Space3 → ℂ} (h : MeasureTheory.MemLp G 2 MeasureTheory.volume)
  (q : PhyslibColdAtoms.Scattering.Space3) :
  ∫ (x : PhyslibColdAtoms.Scattering.Space3) in B, ‖G (q + x)‖ ^ 2 ≤
    ∫ (K : PhyslibColdAtoms.Scattering.Space3), ‖G K‖ ^ 2
```

Hypotheses:

- `h : MeasureTheory.MemLp G 2 MeasureTheory.volume`

### `PhyslibColdAtoms.Scattering.selWeight_le`

```lean
theorem PhyslibColdAtoms.Scattering.selWeight_le (p p' : PhyslibColdAtoms.Scattering.Space3)
  (B : Set PhyslibColdAtoms.Scattering.Space3) (G : PhyslibColdAtoms.Scattering.SquareIntegrable) :
  PhyslibColdAtoms.Scattering.selWeight p p' B ↑↑G ≤ 2 * ‖G‖ ^ 2
```

### `PhyslibColdAtoms.Scattering.continuous_sel`

Both depend continuously on the wave.

```lean
theorem PhyslibColdAtoms.Scattering.continuous_sel (p p' : PhyslibColdAtoms.Scattering.Space3)
  (B : Set PhyslibColdAtoms.Scattering.Space3) :
  (Continuous fun G => PhyslibColdAtoms.Scattering.selOverlap p p' B ↑↑G) ∧
    Continuous fun G => PhyslibColdAtoms.Scattering.selWeight p p' B ↑↑G
```

## C. The collision, one total momentum after the other

### `PhyslibColdAtoms.Scattering.pairCHSH`

**The CHSH value of pairs with a total momentum `P`** that nobody records. The relative wave `Ψ P` belongs to the
pairs with the total momentum `P`. The pulses move the two atoms by opposite momenta, so they leave `P` as it is and
take the relative momentum `p + x` to `p' + x` for every `P`. The flight of the centre of mass gives both branches
the same phase, which drops out (`labelCorr_phase`).

```lean
def PhyslibColdAtoms.Scattering.pairCHSH.{u_1} {Λ : Type u_1} [MeasurableSpace Λ]
  (ρ : MeasureTheory.Measure Λ) (c t : ℝ) (Ψ : Λ → PhyslibColdAtoms.Scattering.Space3 → ℂ)
  (p p' : PhyslibColdAtoms.Scattering.Space3) (B : Set PhyslibColdAtoms.Scattering.Space3)
  (a₀ a₁ b₀ b₁ : ℝ) : ℝ
```

Definition:

```lean
noncomputable def pairCHSH {Λ : Type*} [MeasurableSpace Λ] (ρ : Measure Λ) (c t : ℝ) (Ψ : Λ → Space3 → ℂ) (p p' : Space3)
    (B : Set Space3) (a₀ a₁ b₀ b₁ : ℝ) : ℝ :=
  bellS (fun φA φB => labelCorr ρ (volume.restrict B) (fun _ => splitter φA) (fun _ => splitter φB)
    (fun P => echoBranch c t (momenta (Ψ P)) p p') fun P => echoBranch c t (momenta (Ψ P)) p' p) a₀ a₁ b₀ b₁
```

### `PhyslibColdAtoms.Scattering.labelCorr_phase`

A phase that depends on the label alone, like that of the flight of the centre of mass, drops out.

```lean
theorem PhyslibColdAtoms.Scattering.labelCorr_phase.{u_1, u_2} {Λ : Type u_1} {X : Type u_2}
  [MeasurableSpace Λ] [MeasurableSpace X] {ρ : MeasureTheory.Measure Λ}
  {ν : MeasureTheory.Measure X} {u w : Λ → X → ℂ} (hu : ∀ (P : Λ), MeasureTheory.MemLp (u P) 2 ν)
  (hw : ∀ (P : Λ), MeasureTheory.MemLp (w P) 2 ν)
  (hO :
    MeasureTheory.Integrable (fun P => PhyslibColdAtoms.Scattering.branchOverlap ν (u P) (w P)) ρ)
  (z : Λ → ℂ) (hz : ∀ (P : Λ), ‖z P‖ = 1) (φA φB : ℝ) :
  (PhyslibColdAtoms.Scattering.labelCorr ρ ν (fun x => PhyslibQuantumMechanics.Bragg.splitter φA)
      (fun x => PhyslibQuantumMechanics.Bragg.splitter φB) (fun P x => z P * u P x) fun P x =>
      z P * w P x) =
    PhyslibColdAtoms.Scattering.labelCorr ρ ν (fun x => PhyslibQuantumMechanics.Bragg.splitter φA)
      (fun x => PhyslibQuantumMechanics.Bragg.splitter φB) u w
```

Hypotheses:

- `hu : ∀ (P : Λ), MeasureTheory.MemLp (u P) 2 ν`
- `hw : ∀ (P : Λ), MeasureTheory.MemLp (w P) 2 ν`
- `hO : MeasureTheory.Integrable (fun P => PhyslibColdAtoms.Scattering.branchOverlap ν (u P) (w P)) ρ`
- `hz : ∀ (P : Λ), ‖z P‖ = 1`

### `PhyslibColdAtoms.Scattering.LongTail.memLp_settled`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.memLp_settled {L : PhyslibColdAtoms.Scattering.LongTail}
  {c D R : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hc : 0 < c) (t : ℝ)
  (f : PhyslibColdAtoms.Scattering.SquareIntegrable) :
  MeasureTheory.MemLp
    (fun K =>
      (starRingEnd ℂ) (PhyslibColdAtoms.Scattering.energyPhase c t ‖K‖) *
        PhyslibColdAtoms.Scattering.momenta
          (↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD hc t) f)) K)
    2 MeasureTheory.volume
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hc : 0 < c`

### `PhyslibColdAtoms.Scattering.LongTail.settled`

The momenta at the time `t` without the phase of the free flight.

```lean
def PhyslibColdAtoms.Scattering.LongTail.settled {L : PhyslibColdAtoms.Scattering.LongTail} {c D R : ℝ}
  (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hc : 0 < c) (t : ℝ)
  (f : PhyslibColdAtoms.Scattering.SquareIntegrable) : PhyslibColdAtoms.Scattering.SquareIntegrable
```

Definition:

```lean
noncomputable def settled (hc : 0 < c) (t : ℝ) (f : SquareIntegrable) : SquareIntegrable :=
  (memLp_settled hR hD hc t f).toLp _
```

### `PhyslibColdAtoms.Scattering.LongTail.norm_settled_sub`

They keep every distance.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.norm_settled_sub {L : PhyslibColdAtoms.Scattering.LongTail}
  {c D R : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hc : 0 < c) (t : ℝ)
  (f g : PhyslibColdAtoms.Scattering.SquareIntegrable) :
  ‖PhyslibColdAtoms.Scattering.LongTail.settled hR hD hc t f -
        PhyslibColdAtoms.Scattering.LongTail.settled hR hD hc t g‖ =
    ‖f - g‖
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hc : 0 < c`

### `PhyslibColdAtoms.Scattering.LongTail.continuous_settled`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.continuous_settled {L : PhyslibColdAtoms.Scattering.LongTail}
  {c D R : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hc : 0 < c) (t : ℝ) :
  Continuous (PhyslibColdAtoms.Scattering.LongTail.settled hR hD hc t)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hc : 0 < c`

### `PhyslibColdAtoms.Scattering.LongTail.tendsto_settled`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.tendsto_settled {L : PhyslibColdAtoms.Scattering.LongTail}
  {c D R : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hc : 0 < c)
  (f : PhyslibColdAtoms.Scattering.SquareIntegrable) :
  Filter.Tendsto (fun t => PhyslibColdAtoms.Scattering.LongTail.settled hR hD hc t f) Filter.atTop
    (nhds ((PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) f))
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hc : 0 < c`

### `PhyslibColdAtoms.Scattering.LongTail.norm_settled`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.norm_settled {L : PhyslibColdAtoms.Scattering.LongTail}
  {c D R : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hc : 0 < c) (t : ℝ)
  (f : PhyslibColdAtoms.Scattering.SquareIntegrable) :
  ‖PhyslibColdAtoms.Scattering.LongTail.settled hR hD hc t f‖ = ‖f‖
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hc : 0 < c`

### `PhyslibColdAtoms.Scattering.LongTail.echo_eq_sel`

After the mirror pulse and the second flight the overlap and the weight are those of `settled`.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.echo_eq_sel {L : PhyslibColdAtoms.Scattering.LongTail}
  {c D R : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hc : 0 < c) (t : ℝ)
  (f : PhyslibColdAtoms.Scattering.SquareIntegrable) (p p' : PhyslibColdAtoms.Scattering.Space3)
  (B : Set PhyslibColdAtoms.Scattering.Space3) :
  PhyslibColdAtoms.Scattering.branchOverlap (MeasureTheory.volume.restrict B)
        (PhyslibColdAtoms.Scattering.echoBranch c t
          (PhyslibColdAtoms.Scattering.momenta
            ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD hc t) f))
          p p')
        (PhyslibColdAtoms.Scattering.echoBranch c t
          (PhyslibColdAtoms.Scattering.momenta
            ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD hc t) f))
          p' p) =
      PhyslibColdAtoms.Scattering.selOverlap p p' B
        ↑↑(PhyslibColdAtoms.Scattering.LongTail.settled hR hD hc t f) ∧
    PhyslibColdAtoms.Scattering.branchWeight (MeasureTheory.volume.restrict B)
        (PhyslibColdAtoms.Scattering.echoBranch c t
          (PhyslibColdAtoms.Scattering.momenta
            ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD hc t) f))
          p p')
        (PhyslibColdAtoms.Scattering.echoBranch c t
          (PhyslibColdAtoms.Scattering.momenta
            ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD hc t) f))
          p' p) =
      PhyslibColdAtoms.Scattering.selWeight p p' B
        ↑↑(PhyslibColdAtoms.Scattering.LongTail.settled hR hD hc t f)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hc : 0 < c`

### `PhyslibColdAtoms.Scattering.LongTail.memLp_echoBranch`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.memLp_echoBranch {L : PhyslibColdAtoms.Scattering.LongTail}
  {c D R : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hc : 0 < c) (t : ℝ)
  (f : PhyslibColdAtoms.Scattering.SquareIntegrable) (q q' : PhyslibColdAtoms.Scattering.Space3)
  (B : Set PhyslibColdAtoms.Scattering.Space3) :
  MeasureTheory.MemLp
    (PhyslibColdAtoms.Scattering.echoBranch c t
      (PhyslibColdAtoms.Scattering.momenta
        ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD hc t) f))
      q q')
    2 (MeasureTheory.volume.restrict B)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hc : 0 < c`

### `PhyslibColdAtoms.Scattering.LongTail.integrable_sel`

Overlap and weight of all total momenta together are finite.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.integrable_sel.{u_1} {Λ : Type u_1} [TopologicalSpace Λ]
  [MeasurableSpace Λ] [OpensMeasurableSpace Λ] {ρ : MeasureTheory.Measure Λ}
  {G : Λ → PhyslibColdAtoms.Scattering.SquareIntegrable} (hG : Continuous G)
  (hG2 : MeasureTheory.Integrable (fun P => ‖G P‖ ^ 2) ρ)
  (p p' : PhyslibColdAtoms.Scattering.Space3) (B : Set PhyslibColdAtoms.Scattering.Space3) :
  MeasureTheory.Integrable (fun P => PhyslibColdAtoms.Scattering.selOverlap p p' B ↑↑(G P)) ρ ∧
    MeasureTheory.Integrable (fun P => PhyslibColdAtoms.Scattering.selWeight p p' B ↑↑(G P)) ρ
```

Hypotheses:

- `[OpensMeasurableSpace Λ]`
- `hG : Continuous G`
- `hG2 : MeasureTheory.Integrable (fun P => ‖G P‖ ^ 2) ρ`

### `PhyslibColdAtoms.Scattering.LongTail.tendsto_integral_sel`

Overlap and weight of all total momenta settle, also if each total momentum counts with a factor `q P`.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.tendsto_integral_sel.{u_1}
  {L : PhyslibColdAtoms.Scattering.LongTail} {c D R : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) {Λ : Type u_1} [TopologicalSpace Λ]
  [MeasurableSpace Λ] [OpensMeasurableSpace Λ] {ρ : MeasureTheory.Measure Λ}
  {F : Λ → PhyslibColdAtoms.Scattering.SquareIntegrable} (hc : 0 < c) (hF : Continuous F)
  {q : Λ → ℝ} (cq : Continuous q) (hq : ∀ (P : Λ), 0 ≤ q P)
  (hF2 : MeasureTheory.Integrable (fun P => q P * ‖F P‖ ^ 2) ρ)
  (p p' : PhyslibColdAtoms.Scattering.Space3) (B : Set PhyslibColdAtoms.Scattering.Space3) :
  Filter.Tendsto
      (fun t =>
        ∫ (P : Λ),
          ↑(q P) *
            PhyslibColdAtoms.Scattering.selOverlap p p' B
              ↑↑(PhyslibColdAtoms.Scattering.LongTail.settled hR hD hc t (F P)) ∂ρ)
      Filter.atTop
      (nhds
        (∫ (P : Λ),
          ↑(q P) *
            PhyslibColdAtoms.Scattering.selOverlap p p' B
              ↑↑((PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) (F P)) ∂ρ)) ∧
    Filter.Tendsto
      (fun t =>
        ∫ (P : Λ),
          q P *
            PhyslibColdAtoms.Scattering.selWeight p p' B
              ↑↑(PhyslibColdAtoms.Scattering.LongTail.settled hR hD hc t (F P)) ∂ρ)
      Filter.atTop
      (nhds
        (∫ (P : Λ),
          q P *
            PhyslibColdAtoms.Scattering.selWeight p p' B
              ↑↑((PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) (F P)) ∂ρ))
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `[OpensMeasurableSpace Λ]`
- `hc : 0 < c`
- `hF : Continuous F`
- `cq : Continuous q`
- `hq : ∀ (P : Λ), 0 ≤ q P`
- `hF2 : MeasureTheory.Integrable (fun P => q P * ‖F P‖ ^ 2) ρ`

### `PhyslibColdAtoms.Scattering.LongTail.tendsto_pairCHSH`

**`S` settles after the collision**, whatever the correlation of total and relative momentum.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.tendsto_pairCHSH.{u_1}
  {L : PhyslibColdAtoms.Scattering.LongTail} {c D R : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) {Λ : Type u_1} [TopologicalSpace Λ]
  [MeasurableSpace Λ] [OpensMeasurableSpace Λ] {ρ : MeasureTheory.Measure Λ}
  {F : Λ → PhyslibColdAtoms.Scattering.SquareIntegrable} (hc : 0 < c) (hF : Continuous F)
  (hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) ρ)
  (p p' : PhyslibColdAtoms.Scattering.Space3) (B : Set PhyslibColdAtoms.Scattering.Space3)
  (h0 :
    ∫ (P : Λ),
        PhyslibColdAtoms.Scattering.selWeight p p' B
          ↑↑((PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) (F P)) ∂ρ ≠
      0)
  (a₀ a₁ b₀ b₁ : ℝ) :
  Filter.Tendsto
    (fun t =>
      PhyslibColdAtoms.Scattering.pairCHSH ρ c t
        (fun P => ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD hc t) (F P))) p p' B a₀ a₁
        b₀ b₁)
    Filter.atTop
    (nhds
      (PhyslibQuantumMechanics.Bell.bellS
        (PhyslibColdAtoms.Scattering.fringe
          (∫ (P : Λ),
            PhyslibColdAtoms.Scattering.selOverlap p p' B
              ↑↑((PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) (F P)) ∂ρ)
          (∫ (P : Λ),
            PhyslibColdAtoms.Scattering.selWeight p p' B
              ↑↑((PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) (F P)) ∂ρ))
        a₀ a₁ b₀ b₁))
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `[OpensMeasurableSpace Λ]`
- `hc : 0 < c`
- `hF : Continuous F`
- `hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) ρ`
- `h0 : ∫ (P : Λ), PhyslibColdAtoms.Scattering.selWeight p p' B ↑↑((PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) (F P)) ∂ρ ≠ 0`
