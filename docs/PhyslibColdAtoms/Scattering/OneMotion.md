# Every start has exactly one motion

Module `PhyslibColdAtoms.Scattering.OneMotion`, source [`PhyslibColdAtoms/Scattering/OneMotion.lean`](../../../PhyslibColdAtoms/Scattering/OneMotion.lean).

## Overview

A motion with the energy `T - β` solves `i Φ' = c (T - β) Φ` on average over the nice functions, and its mean over any
stretch of time is a limit of nice functions in the energy norm. `UnitaryFlow` gives one for every start. The mean of
the difference of two motions with the same start keeps its norm, which is zero, so there is no other.

## Key results

* `EnergyOn.IsMotion` : a motion.
* `EnergyOn.IsMotion.eq_of_start` : **a start has at most one motion**.
* `EnergyOn.exists_motion` : **every start has a motion**, and all of them together are a unitary flow.
* `EnergyOn.mean_eq_zero` : the step behind it, for families that are continuous only in each of their products.

### `PhyslibColdAtoms.Scattering.EnergyOn.IsMotion`

**A motion** with the energy `T - β`, `i Φ' = c (T - β) Φ`: it is continuous in time, the equation holds on average
over the nice functions, and its average over any stretch of time is a limit of nice functions in the energy norm.

```lean
structure PhyslibColdAtoms.Scattering.EnergyOn.IsMotion.{u_1, u_2} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {D : Type u_2} [AddCommGroup D] [Module ℂ D]
  (E : PhyslibColdAtoms.Scattering.EnergyOn H D) (β c : ℝ) (Φ : ℝ → H) : Prop
```

Definition:

```lean
structure IsMotion (β c : ℝ) (Φ : ℝ → H) : Prop where
  continuous : Continuous Φ
  equation : ∀ z t, HasDerivAt (fun t => ⟪E.ι z, Φ t⟫_ℂ) (-(Complex.I * c) * ⟪E.T z - (β : ℂ) • E.ι z, Φ t⟫_ℂ) t
  average : ∀ a b, E.IsLimit (∫ s in a..b, Φ s)
```

### `PhyslibColdAtoms.Scattering.EnergyOn.hasDerivAt_inner_left`

```lean
theorem PhyslibColdAtoms.Scattering.EnergyOn.hasDerivAt_inner_left.{u_3} {H : Type u_3}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {f : ℝ → H} {f' : H} {t : ℝ}
  (hf : HasDerivAt f f' t) (h : H) : HasDerivAt (fun t => inner ℂ h (f t)) (inner ℂ h f') t
```

Hypotheses:

- `hf : HasDerivAt f f' t`

### `PhyslibColdAtoms.Scattering.EnergyOn.mean_equation`

The mean of a motion over a stretch of time solves the equation with its two ends as the source.

```lean
theorem PhyslibColdAtoms.Scattering.EnergyOn.mean_equation.{u_1, u_2} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {D : Type u_2} [AddCommGroup D] [Module ℂ D]
  {E : PhyslibColdAtoms.Scattering.EnergyOn H D} {β c : ℝ} (hc : c ≠ 0) {W X : ℝ → H}
  (hX : ∀ (h : H) (t : ℝ), HasDerivAt (fun t => inner ℂ h (X t)) (inner ℂ h (W t)) t) {a : ℝ}
  (h0 : X a = 0)
  (he :
    ∀ (z : D) (t : ℝ),
      HasDerivAt (fun t => inner ℂ (E.ι z) (W t))
        (-(Complex.I * ↑c) * inner ℂ (E.T z - ↑β • E.ι z) (W t)) t)
  (t : ℝ) (z : D) :
  inner ℂ (E.T z) (X t) = inner ℂ (E.ι z) (↑β • X t + (Complex.I / ↑c) • (W t - W a))
```

Hypotheses:

- `hc : c ≠ 0`
- `hX : ∀ (h : H) (t : ℝ), HasDerivAt (fun t => inner ℂ h (X t)) (inner ℂ h (W t)) t`
- `h0 : X a = 0`
- `he : ∀ (z : D) (t : ℝ), HasDerivAt (fun t => inner ℂ (E.ι z) (W t)) (-(Complex.I * ↑c) * inner ℂ (E.T z - ↑β • E.ι z) (W t)) t`

### `PhyslibColdAtoms.Scattering.EnergyOn.mean_eq_resolvent`

The mean of a motion over a stretch of time, from its two ends.

```lean
theorem PhyslibColdAtoms.Scattering.EnergyOn.mean_eq_resolvent.{u_1, u_2} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Type u_2} [AddCommGroup D] [Module ℂ D]
  {E : PhyslibColdAtoms.Scattering.EnergyOn H D} [CompleteSpace H] {β c : ℝ} (hc : c ≠ 0)
  {W X : ℝ → H} (hX : ∀ (h : H) (t : ℝ), HasDerivAt (fun t => inner ℂ h (X t)) (inner ℂ h (W t)) t)
  {a : ℝ} (h0 : X a = 0) (hl : ∀ (t : ℝ), E.IsLimit (X t))
  (he :
    ∀ (z : D) (t : ℝ),
      HasDerivAt (fun t => inner ℂ (E.ι z) (W t))
        (-(Complex.I * ↑c) * inner ℂ (E.T z - ↑β • E.ι z) (W t)) t)
  (t : ℝ) : X t = E.resolvent (↑β • X t + (Complex.I / ↑c) • (W t - W a))
```

Hypotheses:

- `[CompleteSpace H]`
- `hc : c ≠ 0`
- `hX : ∀ (h : H) (t : ℝ), HasDerivAt (fun t => inner ℂ h (X t)) (inner ℂ h (W t)) t`
- `h0 : X a = 0`
- `hl : ∀ (t : ℝ), E.IsLimit (X t)`
- `he : ∀ (z : D) (t : ℝ), HasDerivAt (fun t => inner ℂ (E.ι z) (W t)) (-(Complex.I * ↑c) * inner ℂ (E.T z - ↑β • E.ι z) (W t)) t`

### `PhyslibColdAtoms.Scattering.EnergyOn.mean_eq_zero`

**Nothing starts from nothing**: a mean that solves the equation and starts at zero stays zero.

```lean
theorem PhyslibColdAtoms.Scattering.EnergyOn.mean_eq_zero.{u_1, u_2} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {D : Type u_2} [AddCommGroup D] [Module ℂ D]
  {E : PhyslibColdAtoms.Scattering.EnergyOn H D} [CompleteSpace H] {β c : ℝ} (hc : c ≠ 0)
  {W X : ℝ → H} (hX : ∀ (h : H) (t : ℝ), HasDerivAt (fun t => inner ℂ h (X t)) (inner ℂ h (W t)) t)
  {a : ℝ} (h0 : X a = 0) (hL : ∀ (t : ℝ), ∃ K, ∀ᶠ (s : ℝ) in nhds t, ‖X s - X t‖ ≤ K * |s - t|)
  (hR : ∀ (t : ℝ), X t = E.resolvent (↑β • X t + (Complex.I / ↑c) • W t)) (t : ℝ) : X t = 0
```

Hypotheses:

- `[CompleteSpace H]`
- `hc : c ≠ 0`
- `hX : ∀ (h : H) (t : ℝ), HasDerivAt (fun t => inner ℂ h (X t)) (inner ℂ h (W t)) t`
- `h0 : X a = 0`
- `hL : ∀ (t : ℝ), ∃ K, ∀ᶠ (s : ℝ) in nhds t, ‖X s - X t‖ ≤ K * |s - t|`
- `hR : ∀ (t : ℝ), X t = E.resolvent (↑β • X t + (Complex.I / ↑c) • W t)`

### `PhyslibColdAtoms.Scattering.EnergyOn.norm_le_of_inner`

A vector is as long as its largest product with a unit vector.

```lean
theorem PhyslibColdAtoms.Scattering.EnergyOn.norm_le_of_inner.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {v : H} {C : ℝ} (hC : 0 ≤ C) (h : ∀ (w : H), ‖inner ℂ w v‖ ≤ C * ‖w‖) :
  ‖v‖ ≤ C
```

Hypotheses:

- `hC : 0 ≤ C`
- `h : ∀ (w : H), ‖inner ℂ w v‖ ≤ C * ‖w‖`

### `PhyslibColdAtoms.Scattering.EnergyOn.exists_weak_integral`

**The mean over a stretch of time** of a family that is continuous only in each of its products.

```lean
theorem PhyslibColdAtoms.Scattering.EnergyOn.exists_weak_integral.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {W : ℝ → H}
  (hW : ∀ (h : H), Continuous fun t => inner ℂ h (W t)) {a t M : ℝ}
  (hM : ∀ s ∈ Set.uIcc a t, ‖W s‖ ≤ M) :
  ∃ X, ∀ (h : H), inner ℂ h X = ∫ (s : ℝ) in a..t, inner ℂ h (W s)
```

Hypotheses:

- `[CompleteSpace H]`
- `hW : ∀ (h : H), Continuous fun t => inner ℂ h (W t)`
- `hM : ∀ s ∈ Set.uIcc a t, ‖W s‖ ≤ M`

### `PhyslibColdAtoms.Scattering.EnergyOn.weak_deriv_integral`

```lean
theorem PhyslibColdAtoms.Scattering.EnergyOn.weak_deriv_integral.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {Φ : ℝ → H} (hΦ : Continuous Φ) (a : ℝ) (h : H)
  (t : ℝ) : HasDerivAt (fun t => inner ℂ h (∫ (s : ℝ) in a..t, Φ s)) (inner ℂ h (Φ t)) t
```

Hypotheses:

- `[CompleteSpace H]`
- `hΦ : Continuous Φ`

### `PhyslibColdAtoms.Scattering.EnergyOn.IsMotion.integral_eq`

The mean of a motion over a stretch of time.

```lean
theorem PhyslibColdAtoms.Scattering.EnergyOn.IsMotion.integral_eq.{u_1, u_2} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Type u_2} [AddCommGroup D] [Module ℂ D]
  {E : PhyslibColdAtoms.Scattering.EnergyOn H D} [CompleteSpace H] {β c : ℝ} {Φ : ℝ → H}
  (h : E.IsMotion β c Φ) (hc : c ≠ 0) (a t : ℝ) :
  ∫ (s : ℝ) in a..t, Φ s =
    E.resolvent ((↑β • ∫ (s : ℝ) in a..t, Φ s) + (Complex.I / ↑c) • (Φ t - Φ a))
```

Hypotheses:

- `[CompleteSpace H]`
- `h : E.IsMotion β c Φ`
- `hc : c ≠ 0`

### `PhyslibColdAtoms.Scattering.EnergyOn.IsMotion.exists_mean`

The means of a motion from the time `0` on, and what is known of them.

```lean
theorem PhyslibColdAtoms.Scattering.EnergyOn.IsMotion.exists_mean.{u_1, u_2} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Type u_2} [AddCommGroup D] [Module ℂ D]
  {E : PhyslibColdAtoms.Scattering.EnergyOn H D} [CompleteSpace H] {β c : ℝ} {Φ : ℝ → H}
  (h : E.IsMotion β c Φ) (hc : c ≠ 0) :
  ∃ Y,
    Y 0 = 0 ∧
      (∀ (g : H) (t : ℝ), HasDerivAt (fun t => inner ℂ g (Y t)) (inner ℂ g (Φ t)) t) ∧
        (∀ (t : ℝ), Y t = E.resolvent (↑β • Y t + (Complex.I / ↑c) • (Φ t - Φ 0))) ∧
          ∀ (t : ℝ), ∃ K, ∀ᶠ (s : ℝ) in nhds t, ‖Y s - Y t‖ ≤ K * |s - t|
```

Hypotheses:

- `[CompleteSpace H]`
- `h : E.IsMotion β c Φ`
- `hc : c ≠ 0`

### `PhyslibColdAtoms.Scattering.EnergyOn.IsMotion.eq_of_start`

**A start has at most one motion.**

```lean
theorem PhyslibColdAtoms.Scattering.EnergyOn.IsMotion.eq_of_start.{u_1, u_2} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Type u_2} [AddCommGroup D] [Module ℂ D]
  {E : PhyslibColdAtoms.Scattering.EnergyOn H D} [CompleteSpace H] {β c : ℝ} {Φ Φ' : ℝ → H}
  (h : E.IsMotion β c Φ) (h' : E.IsMotion β c Φ') (hc : c ≠ 0) {a : ℝ} (h0 : Φ a = Φ' a) (t : ℝ) :
  Φ t = Φ' t
```

Hypotheses:

- `[CompleteSpace H]`
- `h : E.IsMotion β c Φ`
- `h' : E.IsMotion β c Φ'`
- `hc : c ≠ 0`
- `h0 : Φ a = Φ' a`

### `PhyslibColdAtoms.Scattering.EnergyOn.exists_motion`

**Every start has a motion**: a unitary flow in time.

```lean
theorem PhyslibColdAtoms.Scattering.EnergyOn.exists_motion.{u_1, u_2} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {D : Type u_2} [AddCommGroup D] [Module ℂ D] [CompleteSpace H]
  (E : PhyslibColdAtoms.Scattering.EnergyOn H D) (β : ℝ) {c : ℝ} (hc : c ≠ 0) :
  ∃ U,
    (∀ (x : H), (U 0) x = x) ∧
      (∀ (s t : ℝ) (x : H), (U s) ((U t) x) = (U (s + t)) x) ∧
        (∀ (t : ℝ) (x : H), ‖(U t) x‖ = ‖x‖) ∧ ∀ (x : H), E.IsMotion β c fun t => (U t) x
```

Hypotheses:

- `[CompleteSpace H]`
- `hc : c ≠ 0`
