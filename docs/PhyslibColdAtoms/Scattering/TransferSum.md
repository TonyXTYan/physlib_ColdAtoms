# Sums over nonzero momentum transfers

Module `PhyslibColdAtoms.Scattering.TransferSum`, source [`PhyslibColdAtoms/Scattering/TransferSum.lean`](../../../PhyslibColdAtoms/Scattering/TransferSum.lean).

## Overview

In a periodic cube each transfer is a multiple of the reciprocal spacing h.
The zero transfer leaves the incident pair in its original state and is omitted.
The probability can depend on the direction of the transfer and oscillate with
its length. For convergence we ask only that a decreasing radial function bounds
its absolute value and is integrable in space.

## Key results

* `summable_transfers` proves absolute convergence for each positive spacing.
* `tendsto_transfers` takes the limit as the spacing tends to zero for a
  continuous function, using the nearest lattice point at each position.

### `PhyslibColdAtoms.BoxSum.point`

Vector with integer coordinates n in units of h.

```lean
def PhyslibColdAtoms.BoxSum.point.{u_1} {ι : Type u_1} (h : ℝ) (n : ι → ℤ) : EuclideanSpace ℝ ι
```

Definition:

```lean
def point (h : ℝ) (n : ι → ℤ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun d => h * n d)
```

### `PhyslibColdAtoms.BoxSum.transfer`

The contribution of a momentum transfer, excluding the incident mode.

```lean
def PhyslibColdAtoms.BoxSum.transfer.{u_1} {ι : Type u_1} [Fintype ι] (F : EuclideanSpace ℝ ι → ℝ)
  (h : ℝ) (n : ι → ℤ) : ℝ
```

Definition:

```lean
def transfer (F : EuclideanSpace ℝ ι → ℝ) (h : ℝ) (n : ι → ℤ) : ℝ :=
  open Classical in if n = 0 then 0 else F (point h n)
```

### `PhyslibColdAtoms.BoxSum.summable_transfers`

Any angular dependence is allowed under the same integrable radial bound.

```lean
theorem PhyslibColdAtoms.BoxSum.summable_transfers.{u_1} {ι : Type u_1} [Fintype ι] {h : ℝ}
  {F : EuclideanSpace ℝ ι → ℝ} {g : ℝ → ℝ} [Nonempty ι]
  (hb : ∀ (x : EuclideanSpace ℝ ι), ‖F x‖ ≤ g ‖x‖) (hg : ∀ (r : ℝ), 0 < r → 0 ≤ g r)
  (hd : AntitoneOn g (Set.Ioi 0))
  (hi : MeasureTheory.Integrable (fun x => g ‖x‖) MeasureTheory.volume) (hh : 0 < h) :
  Summable (PhyslibColdAtoms.BoxSum.transfer F h)
```

Hypotheses:

- `[Nonempty ι]`
- `hb : ∀ (x : EuclideanSpace ℝ ι), ‖F x‖ ≤ g ‖x‖`
- `hg : ∀ (r : ℝ), 0 < r → 0 ≤ g r`
- `hd : AntitoneOn g (Set.Ioi 0)`
- `hi : MeasureTheory.Integrable (fun x => g ‖x‖) MeasureTheory.volume`
- `hh : 0 < h`

### `PhyslibColdAtoms.BoxSum.tendsto_transfers`

**From momentum transfers to an integral.** The function may oscillate.
Only the radial bound is required to decrease.

```lean
theorem PhyslibColdAtoms.BoxSum.tendsto_transfers.{u_1} {ι : Type u_1} [Fintype ι]
  {F : EuclideanSpace ℝ ι → ℝ} {g : ℝ → ℝ} [Nonempty ι] (hc : Continuous F)
  (hb : ∀ (x : EuclideanSpace ℝ ι), ‖F x‖ ≤ g ‖x‖) (hg : ∀ (r : ℝ), 0 < r → 0 ≤ g r)
  (hd : AntitoneOn g (Set.Ioi 0))
  (hi : MeasureTheory.Integrable (fun x => g ‖x‖) MeasureTheory.volume) :
  Filter.Tendsto
    (fun h => h ^ Fintype.card ι * ∑' (n : ι → ℤ), PhyslibColdAtoms.BoxSum.transfer F h n)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ (x : EuclideanSpace ℝ ι), F x))
```

Hypotheses:

- `[Nonempty ι]`
- `hc : Continuous F`
- `hb : ∀ (x : EuclideanSpace ℝ ι), ‖F x‖ ≤ g ‖x‖`
- `hg : ∀ (r : ℝ), 0 < r → 0 ≤ g r`
- `hd : AntitoneOn g (Set.Ioi 0)`
- `hi : MeasureTheory.Integrable (fun x => g ‖x‖) MeasureTheory.volume`
