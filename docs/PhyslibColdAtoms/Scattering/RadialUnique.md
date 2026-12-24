# One radial wave that vanishes at the core

Module `PhyslibColdAtoms.Scattering.RadialUnique`, source [`PhyslibColdAtoms/Scattering/RadialUnique.lean`](../../../PhyslibColdAtoms/Scattering/RadialUnique.lean).

## Overview

Two facts about the radial equation `u'' = W u` beyond a radius `c`, for a coefficient `W` that may
jump.

1. A solution that vanishes at `c` is a multiple of the regular one: the combination `a u' - a' u`
   is constant, and if it were not zero, `a` would stay away from zero at `c`. Nothing is assumed on
   how fast `a` vanishes.
2. A real solution that is a free wave far away is a standing wave, so no multiple of it other than
   zero can only go out.

## Key results

* `RadialSolution` : a solution beyond `c`, with an absolutely continuous slope.
* `RadialSolution.wronskian_eq_zero`, `RadialSolution.exists_eq_mul` : the first fact.
* `eq_zero_of_outgoing` : the second.

### `PhyslibColdAtoms.Scattering.RadialSolution`

A solution of `u'' = W u` beyond the radius `c`, with the slope `p`.

```lean
structure PhyslibColdAtoms.Scattering.RadialSolution (W : ℝ → ℝ) (c : ℝ) (u p : ℝ → ℝ) : Prop
```

Definition:

```lean
structure RadialSolution (W : ℝ → ℝ) (c : ℝ) (u p : ℝ → ℝ) : Prop where
  hasDerivAt : ∀ r, c < r → HasDerivAt u (p r) r
  ac : ∀ x, c < x → ∀ y, c < y → AbsolutelyContinuousOnInterval p x y
  eq : ∀ᵐ r, c < r → HasDerivAt p (W r * u r) r
```

### `PhyslibColdAtoms.Scattering.RadialSolution.neg`

```lean
theorem PhyslibColdAtoms.Scattering.RadialSolution.neg {W u p : ℝ → ℝ} {c : ℝ}
  (h : PhyslibColdAtoms.Scattering.RadialSolution W c u p) :
  PhyslibColdAtoms.Scattering.RadialSolution W c (fun r => -u r) fun r => -p r
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.RadialSolution W c u p`

### `PhyslibColdAtoms.Scattering.RadialSolution.ac_value`

```lean
theorem PhyslibColdAtoms.Scattering.RadialSolution.ac_value {W u p : ℝ → ℝ} {c : ℝ}
  (h : PhyslibColdAtoms.Scattering.RadialSolution W c u p) {x y : ℝ} (hx : c < x) (hy : c < y) :
  AbsolutelyContinuousOnInterval u x y
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.RadialSolution W c u p`
- `hx : c < x`
- `hy : c < y`

### `PhyslibColdAtoms.Scattering.RadialSolution.wronskian_eq`

The combination `a u' - a' u` is constant.

```lean
theorem PhyslibColdAtoms.Scattering.RadialSolution.wronskian_eq {W u p a a' : ℝ → ℝ} {c : ℝ}
  (ha : PhyslibColdAtoms.Scattering.RadialSolution W c a a')
  (hu : PhyslibColdAtoms.Scattering.RadialSolution W c u p) {x y : ℝ} (hx : c < x) (hy : c < y) :
  a x * p x - a' x * u x = a y * p y - a' y * u y
```

Hypotheses:

- `ha : PhyslibColdAtoms.Scattering.RadialSolution W c a a'`
- `hu : PhyslibColdAtoms.Scattering.RadialSolution W c u p`
- `hx : c < x`
- `hy : c < y`

### `PhyslibColdAtoms.Scattering.RadialSolution.wronskian_eq_zero`

**A solution that vanishes at the start does so together with the regular one**: the
combination `a u' - a' u` is zero if `u > 0` close to the start, with a bounded slope, and `a → 0`.

```lean
theorem PhyslibColdAtoms.Scattering.RadialSolution.wronskian_eq_zero {W u p a a' : ℝ → ℝ} {c : ℝ}
  (ha : PhyslibColdAtoms.Scattering.RadialSolution W c a a')
  (hu : PhyslibColdAtoms.Scattering.RadialSolution W c u p)
  (hu0 : Filter.Tendsto u (nhdsWithin c (Set.Ioi c)) (nhds 0))
  (hup : ∀ᶠ (r : ℝ) in nhdsWithin c (Set.Ioi c), 0 < u r) {P : ℝ}
  (hp : Filter.Tendsto p (nhdsWithin c (Set.Ioi c)) (nhds P))
  (ha0 : Filter.Tendsto a (nhdsWithin c (Set.Ioi c)) (nhds 0)) {r : ℝ} (hr : c < r) :
  a r * p r - a' r * u r = 0
```

Hypotheses:

- `ha : PhyslibColdAtoms.Scattering.RadialSolution W c a a'`
- `hu : PhyslibColdAtoms.Scattering.RadialSolution W c u p`
- `hu0 : Filter.Tendsto u (nhdsWithin c (Set.Ioi c)) (nhds 0)`
- `hup : ∀ᶠ (r : ℝ) in nhdsWithin c (Set.Ioi c), 0 < u r`
- `hp : Filter.Tendsto p (nhdsWithin c (Set.Ioi c)) (nhds P)`
- `ha0 : Filter.Tendsto a (nhdsWithin c (Set.Ioi c)) (nhds 0)`
- `hr : c < r`

### `PhyslibColdAtoms.Scattering.RadialSolution.exists_eq_mul`

**It is a multiple of the regular one.**

```lean
theorem PhyslibColdAtoms.Scattering.RadialSolution.exists_eq_mul {W u p a a' : ℝ → ℝ} {c : ℝ}
  (ha : PhyslibColdAtoms.Scattering.RadialSolution W c a a')
  (hu : PhyslibColdAtoms.Scattering.RadialSolution W c u p)
  (hw : ∀ (r : ℝ), c < r → a r * p r - a' r * u r = 0)
  (hne : ∀ (r : ℝ), c < r → u r ≠ 0 ∨ p r ≠ 0) : ∃ C, ∀ (r : ℝ), c < r → a r = C * u r
```

Hypotheses:

- `ha : PhyslibColdAtoms.Scattering.RadialSolution W c a a'`
- `hu : PhyslibColdAtoms.Scattering.RadialSolution W c u p`
- `hw : ∀ (r : ℝ), c < r → a r * p r - a' r * u r = 0`
- `hne : ∀ (r : ℝ), c < r → u r ≠ 0 ∨ p r ≠ 0`

## A standing wave is not an outgoing one

### `PhyslibColdAtoms.Scattering.eq_zero_of_outgoing`

If `Z u(r) e^{-ikr}` has a limit for a real `u` that is a free wave far away, then `Z = 0`.

```lean
theorem PhyslibColdAtoms.Scattering.eq_zero_of_outgoing {l : ℕ} {k A B : ℝ} (hk : 0 < k) {u : ℝ → ℝ}
  {Z G : ℂ}
  (hu :
    Filter.Tendsto
      (fun r =>
        u r -
          (A * PhyslibColdAtoms.Scattering.freeS l (k * r) +
            B * PhyslibColdAtoms.Scattering.freeC l (k * r)))
      Filter.atTop (nhds 0))
  (hAB : A ≠ 0 ∨ B ≠ 0)
  (h :
    Filter.Tendsto (fun r => Z * ↑(u r) * Complex.exp (-(Complex.I * ↑(k * r)))) Filter.atTop
      (nhds G)) :
  Z = 0
```

Hypotheses:

- `hk : 0 < k`
- `hu : Filter.Tendsto (fun r => u r - (A * PhyslibColdAtoms.Scattering.freeS l (k * r) + B * PhyslibColdAtoms.Scattering.freeC l (k * r))) Filter.atTop (nhds 0)`
- `hAB : A ≠ 0 ∨ B ≠ 0`
- `h : Filter.Tendsto (fun r => Z * ↑(u r) * Complex.exp (-(Complex.I * ↑(k * r)))) Filter.atTop (nhds G)`
