# Few pairs are near the edge of a selection with an edge of finite area

Module `PhyslibColdAtoms.Scattering.SelectionEdge`, source [`PhyslibColdAtoms/Scattering/SelectionEdge.lean`](../../../PhyslibColdAtoms/Scattering/SelectionEdge.lean).

## Overview

`FlightTime` needs that few pairs are so close to the edge of the selected momenta that a small change of the momentum takes them in or out. For a selection whose
edge has a finite area, the volume that such a change moves across the edge is at most the area times the change. So for a bounded amplitude the number of such pairs falls
like `1/T`. Balls have this property, and so have the pairs whose total momentum and offset both lie in such sets.

## Key results

* `EdgeArea D β` : a shift by `a` moves at most the volume `β|a|` across the edge of `D`.
* `EdgeArea.edge` : **few pairs are near such an edge**, `e = B²β/T` for amplitudes of at most `B`.
* `edgeArea_closedBall` : a ball of the radius `r` has `β = 8 r²` times the volume of the unit ball.
* `edgeArea_selected` : the pairs with a total momentum in one such set and an offset in another.

### `PhyslibColdAtoms.Scattering.EdgeArea`

**An edge of finite area**: a shift by `a` moves at most the volume `β|a|` into the set or out of it.

```lean
def PhyslibColdAtoms.Scattering.EdgeArea.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] (D : Set S)
  (β : ℝ) : Prop
```

Definition:

```lean
def EdgeArea (D : Set S) (β : ℝ) : Prop := ∀ a : S, volume {κ | ¬(κ + a ∈ D ↔ κ ∈ D)} ≤ ENNReal.ofReal (β * ‖a‖)
```

### `PhyslibColdAtoms.Scattering.measurableSet_crossing`

```lean
theorem PhyslibColdAtoms.Scattering.measurableSet_crossing.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [MeasurableSpace S] [BorelSpace S] {D : Set S} (mD : MeasurableSet D) (a : S) :
  MeasurableSet {κ | ¬(κ + a ∈ D ↔ κ ∈ D)}
```

Hypotheses:

- `[BorelSpace S]`
- `mD : MeasurableSet D`

### `PhyslibColdAtoms.Scattering.EdgeArea.edge`

**Few pairs are near an edge of finite area.**

```lean
theorem PhyslibColdAtoms.Scattering.EdgeArea.edge.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {D : Set S}
  (mD : MeasurableSet D) {β B T : ℝ} (h : PhyslibColdAtoms.Scattering.EdgeArea D β) (hβ : 0 ≤ β)
  (hT : 0 < T) {f : ↥(PhyslibColdAtoms.Scattering.Packet S)} (hf : ∀ᵐ (κ : S), ‖↑↑f κ‖ ≤ B) :
  PhyslibColdAtoms.Scattering.Edge D T (B ^ 2 * β / T) f
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `mD : MeasurableSet D`
- `h : PhyslibColdAtoms.Scattering.EdgeArea D β`
- `hβ : 0 ≤ β`
- `hT : 0 < T`
- `hf : ∀ᵐ (κ : S), ‖↑↑f κ‖ ≤ B`

## A. A ball

### `PhyslibColdAtoms.Scattering.unitBall`

The volume of the unit ball.

```lean
def PhyslibColdAtoms.Scattering.unitBall : ℝ
```

Definition:

```lean
noncomputable def unitBall : ℝ := (volume : Measure Space3).real (ball 0 1)
```

### `PhyslibColdAtoms.Scattering.unitBall_nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.unitBall_nonneg : 0 ≤ PhyslibColdAtoms.Scattering.unitBall
```

### `PhyslibColdAtoms.Scattering.volume_closedBall_eq`

```lean
theorem PhyslibColdAtoms.Scattering.volume_closedBall_eq (c : PhyslibColdAtoms.Scattering.Space3) {r : ℝ}
  (hr : 0 ≤ r) :
  MeasureTheory.volume (Metric.closedBall c r) =
    ENNReal.ofReal (r ^ 3 * PhyslibColdAtoms.Scattering.unitBall)
```

Hypotheses:

- `hr : 0 ≤ r`

### `PhyslibColdAtoms.Scattering.edgeArea_closedBall`

**A ball** has an edge of finite area.

```lean
theorem PhyslibColdAtoms.Scattering.edgeArea_closedBall (c : PhyslibColdAtoms.Scattering.Space3) {r : ℝ}
  (hr : 0 ≤ r) :
  PhyslibColdAtoms.Scattering.EdgeArea (Metric.closedBall c r)
    (8 * r ^ 2 * PhyslibColdAtoms.Scattering.unitBall)
```

Hypotheses:

- `hr : 0 ≤ r`

## B. The pairs with a total momentum in one set and an offset in another

### `PhyslibColdAtoms.Scattering.TwoMasses.μ_le`

```lean
theorem PhyslibColdAtoms.Scattering.TwoMasses.μ_le (M : PhyslibColdAtoms.Scattering.TwoMasses) :
  0 ≤ M.μ₁ ∧ M.μ₁ ≤ 1 ∧ 0 ≤ M.μ₂ ∧ M.μ₂ ≤ 1
```

### `PhyslibColdAtoms.Scattering.norm_fst_snd_le`

```lean
theorem PhyslibColdAtoms.Scattering.norm_fst_snd_le
  (a :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
      PhyslibColdAtoms.Scattering.Space3) :
  ‖WithLp.fst a‖ ≤ ‖a‖ ∧ ‖WithLp.snd a‖ ≤ ‖a‖
```

### `PhyslibColdAtoms.Scattering.norm_total_offset_le`

The change of the total momentum and of the offset when the momenta of both atoms change by `a`.

```lean
theorem PhyslibColdAtoms.Scattering.norm_total_offset_le (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (a :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
      PhyslibColdAtoms.Scattering.Space3) :
  ‖WithLp.fst a + WithLp.snd a‖ ≤ 2 * ‖a‖ ∧ ‖M.μ₂ • WithLp.fst a - M.μ₁ • WithLp.snd a‖ ≤ 2 * ‖a‖
```

### `PhyslibColdAtoms.Scattering.measurePreserving_pair`

```lean
theorem PhyslibColdAtoms.Scattering.measurePreserving_pair (M : PhyslibColdAtoms.Scattering.TwoMasses) :
  MeasureTheory.MeasurePreserving (fun y => WithLp.toLp 2 (M.split y)) MeasureTheory.volume
    MeasureTheory.volume
```

### `PhyslibColdAtoms.Scattering.edgeArea_selected`

**The selected pairs have an edge of finite area** when the total momenta and the offsets have.

```lean
theorem PhyslibColdAtoms.Scattering.edgeArea_selected (M : PhyslibColdAtoms.Scattering.TwoMasses)
  {W V : Set PhyslibColdAtoms.Scattering.Space3} (mW : MeasurableSet W) (mV : MeasurableSet V)
  (fW : MeasureTheory.volume W ≠ ⊤) (fV : MeasureTheory.volume V ≠ ⊤) {β γ : ℝ} (hβ : 0 ≤ β)
  (hγ : 0 ≤ γ) (hW : PhyslibColdAtoms.Scattering.EdgeArea W β)
  (hV : PhyslibColdAtoms.Scattering.EdgeArea V γ) :
  PhyslibColdAtoms.Scattering.EdgeArea (PhyslibColdAtoms.Scattering.bothIn (M.selected W V))
    (4 * β * MeasureTheory.volume.real V + 2 * γ * MeasureTheory.volume.real W)
```

Hypotheses:

- `mW : MeasurableSet W`
- `mV : MeasurableSet V`
- `fW : MeasureTheory.volume W ≠ ⊤`
- `fV : MeasureTheory.volume V ≠ ⊤`
- `hβ : 0 ≤ β`
- `hγ : 0 ≤ γ`
- `hW : PhyslibColdAtoms.Scattering.EdgeArea W β`
- `hV : PhyslibColdAtoms.Scattering.EdgeArea V γ`
