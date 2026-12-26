# How far a motion is from a wave that nearly solves the equation

Module `PhyslibColdAtoms.Scattering.SourcedMotion`, source [`PhyslibColdAtoms/Scattering/SourcedMotion.lean`](../../../PhyslibColdAtoms/Scattering/SourcedMotion.lean).

## Overview

Let `Φ` be a motion with the energy `T - β`, and let `w` be a wave that solves the same equation up to a source,
`w' + i c (T - β) w = F`. The distance between the two changes by at most `∫ ‖F‖ dt`, because the flow keeps every
distance. So if they meet in the end, their distance at the time `t` is at most what the source still adds from `t` on
(Cook's argument).

## Key results

* `EnergyOn.IsMotion.hasDerivAt_resolvent` : the slope of `R Φ` in time, with the inverse energy `R`.
* `EnergyOn.IsMotion.hasDerivAt_inner` : the slope of `⟪Φ, w⟫` is `⟪Φ, F⟫`.
* `EnergyOn.IsMotion.norm_sub_le` : **the distance grows by the source at most**.
* `EnergyOn.IsMotion.norm_sub_le_of_tendsto` : **the distance of two waves that meet in the end**.

### `PhyslibColdAtoms.Scattering.EnergyOn.IsMotion.hasDerivAt_resolvent`

The inverse energy makes a motion smooth in time.

```lean
theorem PhyslibColdAtoms.Scattering.EnergyOn.IsMotion.hasDerivAt_resolvent.{u_1, u_2} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {D : Type u_2} [AddCommGroup D]
  [Module ℂ D] {E : PhyslibColdAtoms.Scattering.EnergyOn H D} {β c : ℝ} {Φ : ℝ → H}
  (h : E.IsMotion β c Φ) (hc : c ≠ 0) (t : ℝ) :
  HasDerivAt (fun t => E.resolvent (Φ t))
    ((Complex.I * ↑c * ↑β) • E.resolvent (Φ t) - (Complex.I * ↑c) • Φ t) t
```

Hypotheses:

- `[CompleteSpace H]`
- `h : E.IsMotion β c Φ`
- `hc : c ≠ 0`

### `PhyslibColdAtoms.Scattering.EnergyOn.IsMotion.hasDerivAt_inner`

**The product of a motion and a wave with a source.**

```lean
theorem PhyslibColdAtoms.Scattering.EnergyOn.IsMotion.hasDerivAt_inner.{u_1, u_2} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {D : Type u_2} [AddCommGroup D]
  [Module ℂ D] {E : PhyslibColdAtoms.Scattering.EnergyOn H D} {β c : ℝ} {Φ : ℝ → H}
  (h : E.IsMotion β c Φ) (hc : c ≠ 0) {w : ℝ → H} {w' g : H} {t : ℝ} (hw : HasDerivAt w w' t)
  (hg : w t = E.resolvent g) :
  HasDerivAt (fun s => inner ℂ (Φ s) (w s)) (inner ℂ (Φ t) (w' + (Complex.I * ↑c) • (g - ↑β • w t)))
    t
```

Hypotheses:

- `[CompleteSpace H]`
- `h : E.IsMotion β c Φ`
- `hc : c ≠ 0`
- `hw : HasDerivAt w w' t`
- `hg : w t = E.resolvent g`

### `PhyslibColdAtoms.Scattering.EnergyOn.IsMotion.norm_sub_le`

**The distance of a motion from a wave with a source** grows by the source at most. `b` bounds the size of the source and is
the slope of `B`.

```lean
theorem PhyslibColdAtoms.Scattering.EnergyOn.IsMotion.norm_sub_le.{u_1, u_2} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {D : Type u_2} [AddCommGroup D]
  [Module ℂ D] {E : PhyslibColdAtoms.Scattering.EnergyOn H D} {β c : ℝ} {Φ : ℝ → H}
  (h : E.IsMotion β c Φ) (hc : c ≠ 0) {w w' g : ℝ → H} {b B : ℝ → ℝ} {t T : ℝ} (htT : t ≤ T)
  (hw : ∀ s ∈ Set.Icc t T, HasDerivAt w (w' s) s) (hg : ∀ s ∈ Set.Icc t T, w s = E.resolvent (g s))
  (hF : ∀ s ∈ Set.Icc t T, ‖w' s + (Complex.I * ↑c) • (g s - ↑β • w s)‖ ≤ b s)
  (hB : ∀ s ∈ Set.Icc t T, HasDerivAt B (b s) s) : ‖Φ t - w t‖ ≤ ‖Φ T - w T‖ + (B T - B t)
```

Hypotheses:

- `[CompleteSpace H]`
- `h : E.IsMotion β c Φ`
- `hc : c ≠ 0`
- `htT : t ≤ T`
- `hw : ∀ s ∈ Set.Icc t T, HasDerivAt w (w' s) s`
- `hg : ∀ s ∈ Set.Icc t T, w s = E.resolvent (g s)`
- `hF : ∀ s ∈ Set.Icc t T, ‖w' s + (Complex.I * ↑c) • (g s - ↑β • w s)‖ ≤ b s`
- `hB : ∀ s ∈ Set.Icc t T, HasDerivAt B (b s) s`

### `PhyslibColdAtoms.Scattering.EnergyOn.IsMotion.norm_sub_le_of_tendsto`

**Two waves that meet in the end.** Their distance at the time `t` is at most what the source still adds, here `C/t` for a source of
the size `C/s²`.

```lean
theorem PhyslibColdAtoms.Scattering.EnergyOn.IsMotion.norm_sub_le_of_tendsto.{u_1, u_2} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {D : Type u_2} [AddCommGroup D]
  [Module ℂ D] {E : PhyslibColdAtoms.Scattering.EnergyOn H D} {β c : ℝ} {Φ : ℝ → H}
  (h : E.IsMotion β c Φ) (hc : c ≠ 0) {w w' g : ℝ → H} {C t : ℝ} (ht : 0 < t)
  (hw : ∀ (s : ℝ), t ≤ s → HasDerivAt w (w' s) s) (hg : ∀ (s : ℝ), t ≤ s → w s = E.resolvent (g s))
  (hF : ∀ (s : ℝ), t ≤ s → ‖w' s + (Complex.I * ↑c) • (g s - ↑β • w s)‖ ≤ C / s ^ 2)
  (hlim : Filter.Tendsto (fun s => ‖Φ s - w s‖) Filter.atTop (nhds 0)) : ‖Φ t - w t‖ ≤ C / t
```

Hypotheses:

- `[CompleteSpace H]`
- `h : E.IsMotion β c Φ`
- `hc : c ≠ 0`
- `ht : 0 < t`
- `hw : ∀ (s : ℝ), t ≤ s → HasDerivAt w (w' s) s`
- `hg : ∀ (s : ℝ), t ≤ s → w s = E.resolvent (g s)`
- `hF : ∀ (s : ℝ), t ≤ s → ‖w' s + (Complex.I * ↑c) • (g s - ↑β • w s)‖ ≤ C / s ^ 2`
- `hlim : Filter.Tendsto (fun s => ‖Φ s - w s‖) Filter.atTop (nhds 0)`
