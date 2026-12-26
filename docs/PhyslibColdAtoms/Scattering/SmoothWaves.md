# Smooth waves that reach far out

Module `PhyslibColdAtoms.Scattering.SmoothWaves`, source [`PhyslibColdAtoms/Scattering/SmoothWaves.lean`](../../../PhyslibColdAtoms/Scattering/SmoothWaves.lean).

## Overview

The energy of two atoms is given on smooth functions that are zero except on a bounded region beyond the core. Here it is
extended to smooth waves that reach far out, if the wave, its slopes and its curvature are square integrable and it is
zero near the core: cut off at larger and larger distances they come close to the whole wave together with their energy.

## Key results

* `laplacian_product` : the curvature of a product.
* `tendsto_toLp_of_eventually_eq` : functions that reach their limit at every place, below a square-integrable bound.
* `LongTail.resolvent_smooth` : **the inverse of the energy undoes `-Δ + U` on such a wave**.

## A. Products

### `PhyslibColdAtoms.Scattering.fderiv_product`

```lean
theorem PhyslibColdAtoms.Scattering.fderiv_product {f g : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hf : ContDiff ℝ (↑⊤) f) (hg : ContDiff ℝ (↑⊤) g) (x v : PhyslibColdAtoms.Scattering.Space3) :
  (fderiv ℝ (fun y => f y * g y) x) v = f x * (fderiv ℝ g x) v + (fderiv ℝ f x) v * g x
```

Hypotheses:

- `hf : ContDiff ℝ (↑⊤) f`
- `hg : ContDiff ℝ (↑⊤) g`

### `PhyslibColdAtoms.Scattering.laplacian_product`

**The curvature of a product.**

```lean
theorem PhyslibColdAtoms.Scattering.laplacian_product {f g : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hf : ContDiff ℝ (↑⊤) f) (hg : ContDiff ℝ (↑⊤) g) (x : PhyslibColdAtoms.Scattering.Space3) :
  Laplacian.laplacian (fun y => f y * g y) x =
    f x * Laplacian.laplacian g x +
        2 *
          ∑ i,
            (fderiv ℝ f x) (PhyslibColdAtoms.Scattering.axis i) *
              (fderiv ℝ g x) (PhyslibColdAtoms.Scattering.axis i) +
      Laplacian.laplacian f x * g x
```

Hypotheses:

- `hf : ContDiff ℝ (↑⊤) f`
- `hg : ContDiff ℝ (↑⊤) g`

### `PhyslibColdAtoms.Scattering.along_scaled`

A function of a scaled place.

```lean
theorem PhyslibColdAtoms.Scattering.along_scaled {f : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hf : ContDiff ℝ (↑⊤) f) (a : ℝ) (x v : PhyslibColdAtoms.Scattering.Space3) :
  (fderiv ℝ (fun y => f (a • y)) x) v = ↑a * (fderiv ℝ f (a • x)) v
```

Hypotheses:

- `hf : ContDiff ℝ (↑⊤) f`

### `PhyslibColdAtoms.Scattering.laplacian_scaled`

```lean
theorem PhyslibColdAtoms.Scattering.laplacian_scaled {f : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hf : ContDiff ℝ (↑⊤) f) (a : ℝ) (x : PhyslibColdAtoms.Scattering.Space3) :
  Laplacian.laplacian (fun y => f (a • y)) x = ↑a ^ 2 * Laplacian.laplacian f (a • x)
```

Hypotheses:

- `hf : ContDiff ℝ (↑⊤) f`

## B. Cutting a wave off far out

### `PhyslibColdAtoms.Scattering.farBump`

One up to the distance `1`, zero beyond `2`, and smooth.

```lean
def PhyslibColdAtoms.Scattering.farBump : ContDiffBump 0
```

Definition:

```lean
noncomputable def farBump : ContDiffBump (0 : Space3) := ⟨1, 2, one_pos, one_lt_two⟩
```

### `PhyslibColdAtoms.Scattering.farCut`

One up to the distance `n + 1` and zero beyond twice that.

```lean
def PhyslibColdAtoms.Scattering.farCut (n : ℕ) (x : PhyslibColdAtoms.Scattering.Space3) : ℂ
```

Definition:

```lean
noncomputable def farCut (n : ℕ) (x : Space3) : ℂ := (farBump (((n : ℝ) + 1)⁻¹ • x) : ℝ)
```

### `PhyslibColdAtoms.Scattering.smooth_farCut`

```lean
theorem PhyslibColdAtoms.Scattering.smooth_farCut (n : ℕ) :
  ContDiff ℝ (↑⊤) (PhyslibColdAtoms.Scattering.farCut n)
```

### `PhyslibColdAtoms.Scattering.farCut_facts`

```lean
theorem PhyslibColdAtoms.Scattering.farCut_facts (n : ℕ) (x : PhyslibColdAtoms.Scattering.Space3) :
  ‖PhyslibColdAtoms.Scattering.farCut n x - 1‖ ≤ 1 ∧ ‖PhyslibColdAtoms.Scattering.farCut n x‖ ≤ 1
```

### `PhyslibColdAtoms.Scattering.compact_farCut`

```lean
theorem PhyslibColdAtoms.Scattering.compact_farCut (n : ℕ) :
  HasCompactSupport (PhyslibColdAtoms.Scattering.farCut n)
```

### `PhyslibColdAtoms.Scattering.farCut_eq_one`

Around every place it is one in the end.

```lean
theorem PhyslibColdAtoms.Scattering.farCut_eq_one (x : PhyslibColdAtoms.Scattering.Space3) :
  ∀ᶠ (n : ℕ) in Filter.atTop, PhyslibColdAtoms.Scattering.farCut n =ᶠ[nhds x] fun x => 1
```

### `PhyslibColdAtoms.Scattering.exists_farCut_bound`

One bound for its slopes and its curvature.

```lean
theorem PhyslibColdAtoms.Scattering.exists_farCut_bound :
  ∃ B,
    0 ≤ B ∧
      ∀ (n : ℕ) (x : PhyslibColdAtoms.Scattering.Space3),
        (∀ (i : Fin 3),
            ‖(fderiv ℝ (PhyslibColdAtoms.Scattering.farCut n) x)
                  (PhyslibColdAtoms.Scattering.axis i)‖ ≤
              B) ∧
          ‖Laplacian.laplacian (PhyslibColdAtoms.Scattering.farCut n) x‖ ≤ B
```

## C. Limits in the mean square

### `PhyslibColdAtoms.Scattering.norm_toLp_sq_measure`

```lean
theorem PhyslibColdAtoms.Scattering.norm_toLp_sq_measure
  {μ : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3}
  {f : PhyslibColdAtoms.Scattering.Space3 → ℂ} (hf : MeasureTheory.MemLp f 2 μ) :
  ‖MeasureTheory.MemLp.toLp f hf‖ ^ 2 = ∫ (x : PhyslibColdAtoms.Scattering.Space3), ‖f x‖ ^ 2 ∂μ
```

Hypotheses:

- `hf : MeasureTheory.MemLp f 2 μ`

### `PhyslibColdAtoms.Scattering.tendsto_toLp_of_eventually_eq`

Functions that reach their limit at every place, below a square-integrable bound, come close to it in the mean square.

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_toLp_of_eventually_eq
  {μ : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3}
  {f : ℕ → PhyslibColdAtoms.Scattering.Space3 → ℂ} {g : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  {G : PhyslibColdAtoms.Scattering.Space3 → ℝ} (hf : ∀ (n : ℕ), MeasureTheory.MemLp (f n) 2 μ)
  (hg : MeasureTheory.MemLp g 2 μ) (hG : MeasureTheory.MemLp G 2 μ)
  (hb : ∀ (n : ℕ) (x : PhyslibColdAtoms.Scattering.Space3), ‖f n x - g x‖ ≤ G x)
  (he : ∀ (x : PhyslibColdAtoms.Scattering.Space3), ∀ᶠ (n : ℕ) in Filter.atTop, f n x = g x) :
  Filter.Tendsto (fun n => MeasureTheory.MemLp.toLp (f n) ⋯) Filter.atTop
    (nhds (MeasureTheory.MemLp.toLp g hg))
```

Hypotheses:

- `hf : ∀ (n : ℕ), MeasureTheory.MemLp (f n) 2 μ`
- `hg : MeasureTheory.MemLp g 2 μ`
- `hG : MeasureTheory.MemLp G 2 μ`
- `hb : ∀ (n : ℕ) (x : PhyslibColdAtoms.Scattering.Space3), ‖f n x - g x‖ ≤ G x`
- `he : ∀ (x : PhyslibColdAtoms.Scattering.Space3), ∀ᶠ (n : ℕ) in Filter.atTop, f n x = g x`

## D. The energy of a wave that reaches far out

### `PhyslibColdAtoms.Scattering.memLp_beyond`

```lean
theorem PhyslibColdAtoms.Scattering.memLp_beyond {f : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hf : MeasureTheory.MemLp f 2 MeasureTheory.volume) (c : ℝ) :
  MeasureTheory.MemLp f 2 (PhyslibColdAtoms.Scattering.beyondCore c)
```

Hypotheses:

- `hf : MeasureTheory.MemLp f 2 MeasureTheory.volume`

### `PhyslibColdAtoms.Scattering.energyOf_product`

The energy of a product.

```lean
theorem PhyslibColdAtoms.Scattering.energyOf_product (W : ℝ → ℝ)
  {f g : PhyslibColdAtoms.Scattering.Space3 → ℂ} (hf : ContDiff ℝ (↑⊤) f) (hg : ContDiff ℝ (↑⊤) g)
  (x : PhyslibColdAtoms.Scattering.Space3) :
  PhyslibColdAtoms.Scattering.energyOf W (fun y => f y * g y) x =
    f x * PhyslibColdAtoms.Scattering.energyOf W g x -
        2 *
          ∑ i,
            (fderiv ℝ f x) (PhyslibColdAtoms.Scattering.axis i) *
              (fderiv ℝ g x) (PhyslibColdAtoms.Scattering.axis i) -
      Laplacian.laplacian f x * g x
```

Hypotheses:

- `hf : ContDiff ℝ (↑⊤) f`
- `hg : ContDiff ℝ (↑⊤) g`

### `PhyslibColdAtoms.Scattering.memLp_energyOf_smooth`

```lean
theorem PhyslibColdAtoms.Scattering.memLp_energyOf_smooth {W : ℝ → ℝ} {M c : ℝ}
  (hW : PhyslibColdAtoms.Scattering.BoundedBy W M) {w : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (m0 : MeasureTheory.MemLp w 2 MeasureTheory.volume)
  (m2 : MeasureTheory.MemLp (Laplacian.laplacian w) 2 MeasureTheory.volume) :
  MeasureTheory.MemLp (PhyslibColdAtoms.Scattering.energyOf W w) 2
    (PhyslibColdAtoms.Scattering.beyondCore c)
```

Hypotheses:

- `hW : PhyslibColdAtoms.Scattering.BoundedBy W M`
- `m0 : MeasureTheory.MemLp w 2 MeasureTheory.volume`
- `m2 : MeasureTheory.MemLp (Laplacian.laplacian w) 2 MeasureTheory.volume`

### `PhyslibColdAtoms.Scattering.LongTail.resolvent_smooth`

**The inverse of the energy undoes `-Δ + U`** on a smooth wave that is zero near the core, if the wave, its slopes and its
curvature are square integrable.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.resolvent_smooth (L : PhyslibColdAtoms.Scattering.LongTail)
  {w : PhyslibColdAtoms.Scattering.Space3 → ℂ} (hw : ContDiff ℝ (↑⊤) w)
  (hs : tsupport w ⊆ {x | L.core < ‖x‖}) (m0 : MeasureTheory.MemLp w 2 MeasureTheory.volume)
  (m1 :
    ∀ (i : Fin 3),
      MeasureTheory.MemLp (fun x => (fderiv ℝ w x) (PhyslibColdAtoms.Scattering.axis i)) 2
        MeasureTheory.volume)
  (m2 : MeasureTheory.MemLp (Laplacian.laplacian w) 2 MeasureTheory.volume) :
  MeasureTheory.MemLp.toLp w ⋯ =
    L.energyOn.resolvent
      (MeasureTheory.MemLp.toLp (PhyslibColdAtoms.Scattering.energyOf L.lifted w) ⋯)
```

Hypotheses:

- `hw : ContDiff ℝ (↑⊤) w`
- `hs : tsupport w ⊆ {x | L.core < ‖x‖}`
- `m0 : MeasureTheory.MemLp w 2 MeasureTheory.volume`
- `m1 : ∀ (i : Fin 3), MeasureTheory.MemLp (fun x => (fderiv ℝ w x) (PhyslibColdAtoms.Scattering.axis i)) 2 MeasureTheory.volume`
- `m2 : MeasureTheory.MemLp (Laplacian.laplacian w) 2 MeasureTheory.volume`
