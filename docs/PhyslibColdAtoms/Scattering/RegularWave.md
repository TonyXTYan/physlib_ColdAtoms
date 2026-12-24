# The radial equation with angular momentum

Module `PhyslibColdAtoms.Scattering.RegularWave`, source [`PhyslibColdAtoms/Scattering/RegularWave.lean`](../../../PhyslibColdAtoms/Scattering/RegularWave.lean).

## Overview

For two atoms with `l` units of relative angular momentum the relative wave is `r^l v(r)` times a
function of the direction, and `v` obeys `v'' + (2l + 2)/r v' = W v`, that is `(rᵈv')' = rᵈ W v` with
`d = 2l + 2`. The usual radial function is `u = r^{l+1} v` with `u'' = (l(l+1)/r² + W)u`; the
centrifugal term has no bound at the origin, but `v` is as tame there as an s-wave. This file solves
the equation for `v` in the integrated form

`v(r) = f₀(r) + ∫_c^r t⁻ᵈ ∫_c^t sᵈ W(s) v(s) ds dt`,

for every power `d`, a measurable and bounded `W` and `r ≥ c ≥ 0`. The function `f₀` holds the
initial data: `f₀ = 1` for the regular wave without a core, and `f₀ = ∫_c^r t⁻ᵈ dt` for a wave that
vanishes at a core. The p-wave has `d = 4`.

## Key results

* `regWave`, `regWave_eq` : **existence**, by the series of repeated integrals.
* `regWave_unique` : **uniqueness** among continuous functions.
* `exists_regWave_sub_le` : the wave and `r⁴v'` depend continuously on `W`.

## A. One integration of the equation

### `PhyslibColdAtoms.Scattering.gained`

`∫_c^r sᵈ W v ds`, the change of `rᵈv'`.

```lean
def PhyslibColdAtoms.Scattering.gained (d : ℕ) (W v : ℝ → ℝ) (c r : ℝ) : ℝ
```

Definition:

```lean
noncomputable def gained (d : ℕ) (W v : ℝ → ℝ) (c r : ℝ) : ℝ := ∫ s in c..r, s ^ d * (W s * v s)
```

### `PhyslibColdAtoms.Scattering.gainSlope`

`t⁻ᵈ ∫_c^t sᵈ W v ds` for `t ≥ c`, and zero before.

```lean
def PhyslibColdAtoms.Scattering.gainSlope (d : ℕ) (W v : ℝ → ℝ) (c t : ℝ) : ℝ
```

Definition:

```lean
noncomputable def gainSlope (d : ℕ) (W v : ℝ → ℝ) (c t : ℝ) : ℝ :=
  gained d W v c (max t c) / max t c ^ d
```

### `PhyslibColdAtoms.Scattering.intervalIntegrable_gained`

```lean
theorem PhyslibColdAtoms.Scattering.intervalIntegrable_gained {W v : ℝ → ℝ} {M : ℝ} {d : ℕ}
  (hW : PhyslibColdAtoms.Scattering.BoundedBy W M) (hv : Continuous v) (a b : ℝ) :
  IntervalIntegrable (fun s => s ^ d * (W s * v s)) MeasureTheory.volume a b
```

Hypotheses:

- `hW : PhyslibColdAtoms.Scattering.BoundedBy W M`
- `hv : Continuous v`

### `PhyslibColdAtoms.Scattering.continuous_gained`

```lean
theorem PhyslibColdAtoms.Scattering.continuous_gained {W v : ℝ → ℝ} {M : ℝ} {d : ℕ}
  (hW : PhyslibColdAtoms.Scattering.BoundedBy W M) (hv : Continuous v) (c : ℝ) :
  Continuous (PhyslibColdAtoms.Scattering.gained d W v c)
```

Hypotheses:

- `hW : PhyslibColdAtoms.Scattering.BoundedBy W M`
- `hv : Continuous v`

### `PhyslibColdAtoms.Scattering.gained_self`

```lean
theorem PhyslibColdAtoms.Scattering.gained_self {d : ℕ} (W v : ℝ → ℝ) (c : ℝ) :
  PhyslibColdAtoms.Scattering.gained d W v c c = 0
```

### `PhyslibColdAtoms.Scattering.gainSlope_of_le`

```lean
theorem PhyslibColdAtoms.Scattering.gainSlope_of_le {d : ℕ} (W v : ℝ → ℝ) {c t : ℝ} (ht : t ≤ c) :
  PhyslibColdAtoms.Scattering.gainSlope d W v c t = 0
```

Hypotheses:

- `ht : t ≤ c`

### `PhyslibColdAtoms.Scattering.gainSlope_of_ge`

```lean
theorem PhyslibColdAtoms.Scattering.gainSlope_of_ge {d : ℕ} (W v : ℝ → ℝ) {c t : ℝ} (ht : c ≤ t) :
  PhyslibColdAtoms.Scattering.gainSlope d W v c t =
    PhyslibColdAtoms.Scattering.gained d W v c t / t ^ d
```

Hypotheses:

- `ht : c ≤ t`

### `PhyslibColdAtoms.Scattering.abs_gained_sub_le`

How the gain changes with the potential and the wave.

```lean
theorem PhyslibColdAtoms.Scattering.abs_gained_sub_le {W₁ W₂ v₁ v₂ : ℝ → ℝ} {M c : ℝ} {d : ℕ}
  (hW₁ : PhyslibColdAtoms.Scattering.BoundedBy W₁ M)
  (hW₂ : PhyslibColdAtoms.Scattering.BoundedBy W₂ M) {η : ℝ} (hη : ∀ (s : ℝ), |W₁ s - W₂ s| ≤ η)
  (h₁ : Continuous v₁) (h₂ : Continuous v₂) (hc : 0 ≤ c) {t : ℝ} (ht : c ≤ t) :
  |PhyslibColdAtoms.Scattering.gained d W₁ v₁ c t -
        PhyslibColdAtoms.Scattering.gained d W₂ v₂ c t| ≤
    (∫ (s : ℝ) in c..t, M * |v₁ s - v₂ s| + η * |v₂ s|) * t ^ d
```

Hypotheses:

- `hW₁ : PhyslibColdAtoms.Scattering.BoundedBy W₁ M`
- `hW₂ : PhyslibColdAtoms.Scattering.BoundedBy W₂ M`
- `hη : ∀ (s : ℝ), |W₁ s - W₂ s| ≤ η`
- `h₁ : Continuous v₁`
- `h₂ : Continuous v₂`
- `hc : 0 ≤ c`
- `ht : c ≤ t`

### `PhyslibColdAtoms.Scattering.abs_gainSlope_sub_le`

```lean
theorem PhyslibColdAtoms.Scattering.abs_gainSlope_sub_le {W₁ W₂ v₁ v₂ : ℝ → ℝ} {M c : ℝ} {d : ℕ}
  (hW₁ : PhyslibColdAtoms.Scattering.BoundedBy W₁ M)
  (hW₂ : PhyslibColdAtoms.Scattering.BoundedBy W₂ M) {η : ℝ} (hη : ∀ (s : ℝ), |W₁ s - W₂ s| ≤ η)
  (h₁ : Continuous v₁) (h₂ : Continuous v₂) (hc : 0 ≤ c) {t : ℝ} (ht : c ≤ t) :
  |PhyslibColdAtoms.Scattering.gainSlope d W₁ v₁ c t -
        PhyslibColdAtoms.Scattering.gainSlope d W₂ v₂ c t| ≤
    ∫ (s : ℝ) in c..t, M * |v₁ s - v₂ s| + η * |v₂ s|
```

Hypotheses:

- `hW₁ : PhyslibColdAtoms.Scattering.BoundedBy W₁ M`
- `hW₂ : PhyslibColdAtoms.Scattering.BoundedBy W₂ M`
- `hη : ∀ (s : ℝ), |W₁ s - W₂ s| ≤ η`
- `h₁ : Continuous v₁`
- `h₂ : Continuous v₂`
- `hc : 0 ≤ c`
- `ht : c ≤ t`

### `PhyslibColdAtoms.Scattering.abs_gainSlope_le`

```lean
theorem PhyslibColdAtoms.Scattering.abs_gainSlope_le {W v : ℝ → ℝ} {M c : ℝ} {d : ℕ}
  (hW : PhyslibColdAtoms.Scattering.BoundedBy W M) (hv : Continuous v) (hc : 0 ≤ c) {t : ℝ}
  (ht : c ≤ t) : |PhyslibColdAtoms.Scattering.gainSlope d W v c t| ≤ ∫ (s : ℝ) in c..t, M * |v s|
```

Hypotheses:

- `hW : PhyslibColdAtoms.Scattering.BoundedBy W M`
- `hv : Continuous v`
- `hc : 0 ≤ c`
- `ht : c ≤ t`

### `PhyslibColdAtoms.Scattering.continuous_gainSlope`

```lean
theorem PhyslibColdAtoms.Scattering.continuous_gainSlope {W v : ℝ → ℝ} {M c : ℝ} {d : ℕ}
  (hW : PhyslibColdAtoms.Scattering.BoundedBy W M) (hv : Continuous v) (hc : 0 ≤ c) :
  Continuous (PhyslibColdAtoms.Scattering.gainSlope d W v c)
```

Hypotheses:

- `hW : PhyslibColdAtoms.Scattering.BoundedBy W M`
- `hv : Continuous v`
- `hc : 0 ≤ c`

## B. Existence

### `PhyslibColdAtoms.Scattering.regTerm`

Terms of the wave: `f₀`, then repeated integrals.

```lean
def PhyslibColdAtoms.Scattering.regTerm (d : ℕ) (W : ℝ → ℝ) (c : ℝ) (f₀ : ℝ → ℝ) : ℕ → ℝ → ℝ
```

Definition:

```lean
noncomputable def regTerm (d : ℕ) (W : ℝ → ℝ) (c : ℝ) (f₀ : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f₀
  | n + 1 => fun r => ∫ t in c..r, gainSlope d W (regTerm d W c f₀ n) c t
```

### `PhyslibColdAtoms.Scattering.regWave`

The solution with the initial data `f₀`.

```lean
def PhyslibColdAtoms.Scattering.regWave (d : ℕ) (W : ℝ → ℝ) (c : ℝ) (f₀ : ℝ → ℝ) (r : ℝ) : ℝ
```

Definition:

```lean
noncomputable def regWave (d : ℕ) (W : ℝ → ℝ) (c : ℝ) (f₀ : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∑' n, regTerm d W c f₀ n r
```

### `PhyslibColdAtoms.Scattering.continuous_regTerm`

```lean
theorem PhyslibColdAtoms.Scattering.continuous_regTerm {W f₀ : ℝ → ℝ} {M c : ℝ} {d : ℕ}
  (hW : PhyslibColdAtoms.Scattering.BoundedBy W M) (hf₀ : Continuous f₀) (hc : 0 ≤ c) (n : ℕ) :
  Continuous (PhyslibColdAtoms.Scattering.regTerm d W c f₀ n)
```

Hypotheses:

- `hW : PhyslibColdAtoms.Scattering.BoundedBy W M`
- `hf₀ : Continuous f₀`
- `hc : 0 ≤ c`

### `PhyslibColdAtoms.Scattering.integral_sub_pow`

```lean
theorem PhyslibColdAtoms.Scattering.integral_sub_pow (c r : ℝ) (k : ℕ) :
  ∫ (t : ℝ) in c..r, (t - c) ^ k = (r - c) ^ (k + 1) / (↑k + 1)
```

### `PhyslibColdAtoms.Scattering.regTerm_succ_of_le`

```lean
theorem PhyslibColdAtoms.Scattering.regTerm_succ_of_le {W f₀ : ℝ → ℝ} {c : ℝ} {d : ℕ} {r : ℝ} (hr : r ≤ c)
  (n : ℕ) : PhyslibColdAtoms.Scattering.regTerm d W c f₀ (n + 1) r = 0
```

Hypotheses:

- `hr : r ≤ c`

### `PhyslibColdAtoms.Scattering.abs_regTerm_le`

```lean
theorem PhyslibColdAtoms.Scattering.abs_regTerm_le {W f₀ : ℝ → ℝ} {M c : ℝ} {d : ℕ}
  (hW : PhyslibColdAtoms.Scattering.BoundedBy W M) (hf₀ : Continuous f₀) (hc : 0 ≤ c) {B L : ℝ}
  (hB : ∀ r ∈ Set.Icc c L, |f₀ r| ≤ B) (n : ℕ) (r : ℝ) :
  r ∈ Set.Icc c L →
    |PhyslibColdAtoms.Scattering.regTerm d W c f₀ n r| ≤
      B * M ^ n / ↑n.factorial * (r - c) ^ (2 * n)
```

Hypotheses:

- `hW : PhyslibColdAtoms.Scattering.BoundedBy W M`
- `hf₀ : Continuous f₀`
- `hc : 0 ≤ c`
- `hB : ∀ r ∈ Set.Icc c L, |f₀ r| ≤ B`
- `r ∈ Set.Icc c L`

### `PhyslibColdAtoms.Scattering.exists_regTerm_bound`

Bounds of all terms on `|r - c| ≤ L`.

```lean
theorem PhyslibColdAtoms.Scattering.exists_regTerm_bound {W f₀ : ℝ → ℝ} {M c : ℝ} {d : ℕ}
  (hW : PhyslibColdAtoms.Scattering.BoundedBy W M) (hf₀ : Continuous f₀) (hc : 0 ≤ c) (L : ℝ) :
  ∃ B,
    0 ≤ B ∧
      ∀ (n : ℕ) (r : ℝ),
        |r - c| ≤ L →
          |PhyslibColdAtoms.Scattering.regTerm d W c f₀ n r| ≤ B * ((M * L ^ 2) ^ n / ↑n.factorial)
```

Hypotheses:

- `hW : PhyslibColdAtoms.Scattering.BoundedBy W M`
- `hf₀ : Continuous f₀`
- `hc : 0 ≤ c`

### `PhyslibColdAtoms.Scattering.summable_regBound`

```lean
theorem PhyslibColdAtoms.Scattering.summable_regBound (B x : ℝ) :
  Summable fun n => B * (x ^ n / ↑n.factorial)
```

### `PhyslibColdAtoms.Scattering.hasSum_regTerm`

```lean
theorem PhyslibColdAtoms.Scattering.hasSum_regTerm {W f₀ : ℝ → ℝ} {M c : ℝ} {d : ℕ}
  (hW : PhyslibColdAtoms.Scattering.BoundedBy W M) (hf₀ : Continuous f₀) (hc : 0 ≤ c) (r : ℝ) :
  HasSum (fun n => PhyslibColdAtoms.Scattering.regTerm d W c f₀ n r)
    (PhyslibColdAtoms.Scattering.regWave d W c f₀ r)
```

Hypotheses:

- `hW : PhyslibColdAtoms.Scattering.BoundedBy W M`
- `hf₀ : Continuous f₀`
- `hc : 0 ≤ c`

### `PhyslibColdAtoms.Scattering.continuous_regWave`

```lean
theorem PhyslibColdAtoms.Scattering.continuous_regWave {W f₀ : ℝ → ℝ} {M c : ℝ} {d : ℕ}
  (hW : PhyslibColdAtoms.Scattering.BoundedBy W M) (hf₀ : Continuous f₀) (hc : 0 ≤ c) :
  Continuous (PhyslibColdAtoms.Scattering.regWave d W c f₀)
```

Hypotheses:

- `hW : PhyslibColdAtoms.Scattering.BoundedBy W M`
- `hf₀ : Continuous f₀`
- `hc : 0 ≤ c`

### `PhyslibColdAtoms.Scattering.hasSum_gainSlope`

```lean
theorem PhyslibColdAtoms.Scattering.hasSum_gainSlope {W f₀ : ℝ → ℝ} {M c : ℝ} {d : ℕ}
  (hW : PhyslibColdAtoms.Scattering.BoundedBy W M) (hf₀ : Continuous f₀) (hc : 0 ≤ c) (t : ℝ) :
  HasSum
    (fun n =>
      PhyslibColdAtoms.Scattering.gainSlope d W (PhyslibColdAtoms.Scattering.regTerm d W c f₀ n) c
        t)
    (PhyslibColdAtoms.Scattering.gainSlope d W (PhyslibColdAtoms.Scattering.regWave d W c f₀) c t)
```

Hypotheses:

- `hW : PhyslibColdAtoms.Scattering.BoundedBy W M`
- `hf₀ : Continuous f₀`
- `hc : 0 ≤ c`

### `PhyslibColdAtoms.Scattering.regWave_eq`

**Existence.** `regWave d W c f₀` solves the integrated equation.

```lean
theorem PhyslibColdAtoms.Scattering.regWave_eq {W f₀ : ℝ → ℝ} {M c : ℝ} {d : ℕ}
  (hW : PhyslibColdAtoms.Scattering.BoundedBy W M) (hf₀ : Continuous f₀) (hc : 0 ≤ c) (r : ℝ) :
  PhyslibColdAtoms.Scattering.regWave d W c f₀ r =
    f₀ r +
      ∫ (t : ℝ) in c..r,
        PhyslibColdAtoms.Scattering.gainSlope d W (PhyslibColdAtoms.Scattering.regWave d W c f₀) c t
```

Hypotheses:

- `hW : PhyslibColdAtoms.Scattering.BoundedBy W M`
- `hf₀ : Continuous f₀`
- `hc : 0 ≤ c`

## C. Uniqueness and dependence on the potential

### `PhyslibColdAtoms.Scattering.abs_sub_le_of_regular`

Two solutions with the same initial data for potentials that differ by at most `η` differ by at
most `(L-c)²ηN e^{(L-c)²M}` on `[c, L]`, where `N` bounds the second one.

```lean
theorem PhyslibColdAtoms.Scattering.abs_sub_le_of_regular {W₁ W₂ v₁ v₂ f₀ : ℝ → ℝ} {M c : ℝ} {d : ℕ}
  (hW₁ : PhyslibColdAtoms.Scattering.BoundedBy W₁ M)
  (hW₂ : PhyslibColdAtoms.Scattering.BoundedBy W₂ M) {η : ℝ} (hη : ∀ (s : ℝ), |W₁ s - W₂ s| ≤ η)
  (h₁ : Continuous v₁) (h₂ : Continuous v₂) (hc : 0 ≤ c)
  (e₁ :
    ∀ (r : ℝ),
      c ≤ r → v₁ r = f₀ r + ∫ (t : ℝ) in c..r, PhyslibColdAtoms.Scattering.gainSlope d W₁ v₁ c t)
  (e₂ :
    ∀ (r : ℝ),
      c ≤ r → v₂ r = f₀ r + ∫ (t : ℝ) in c..r, PhyslibColdAtoms.Scattering.gainSlope d W₂ v₂ c t)
  {L N : ℝ} (hN : ∀ r ∈ Set.Icc c L, |v₂ r| ≤ N) {r : ℝ} (hr : r ∈ Set.Icc c L) :
  |v₁ r - v₂ r| ≤ (L - c) ^ 2 * (η * N) * Real.exp ((L - c) * M * (r - c))
```

Hypotheses:

- `hW₁ : PhyslibColdAtoms.Scattering.BoundedBy W₁ M`
- `hW₂ : PhyslibColdAtoms.Scattering.BoundedBy W₂ M`
- `hη : ∀ (s : ℝ), |W₁ s - W₂ s| ≤ η`
- `h₁ : Continuous v₁`
- `h₂ : Continuous v₂`
- `hc : 0 ≤ c`
- `e₁ : ∀ (r : ℝ), c ≤ r → v₁ r = f₀ r + ∫ (t : ℝ) in c..r, PhyslibColdAtoms.Scattering.gainSlope d W₁ v₁ c t`
- `e₂ : ∀ (r : ℝ), c ≤ r → v₂ r = f₀ r + ∫ (t : ℝ) in c..r, PhyslibColdAtoms.Scattering.gainSlope d W₂ v₂ c t`
- `hN : ∀ r ∈ Set.Icc c L, |v₂ r| ≤ N`
- `hr : r ∈ Set.Icc c L`

### `PhyslibColdAtoms.Scattering.regWave_unique`

**Uniqueness**: the integrated equation has only one continuous solution for `r ≥ c`.

```lean
theorem PhyslibColdAtoms.Scattering.regWave_unique {W v f₀ : ℝ → ℝ} {M c : ℝ} {d : ℕ}
  (hW : PhyslibColdAtoms.Scattering.BoundedBy W M) (hf₀ : Continuous f₀) (hc : 0 ≤ c)
  (hv : Continuous v)
  (h :
    ∀ (r : ℝ),
      c ≤ r → v r = f₀ r + ∫ (t : ℝ) in c..r, PhyslibColdAtoms.Scattering.gainSlope d W v c t)
  {r : ℝ} (hr : c ≤ r) : v r = PhyslibColdAtoms.Scattering.regWave d W c f₀ r
```

Hypotheses:

- `hW : PhyslibColdAtoms.Scattering.BoundedBy W M`
- `hf₀ : Continuous f₀`
- `hc : 0 ≤ c`
- `hv : Continuous v`
- `h : ∀ (r : ℝ), c ≤ r → v r = f₀ r + ∫ (t : ℝ) in c..r, PhyslibColdAtoms.Scattering.gainSlope d W v c t`
- `hr : c ≤ r`

### `PhyslibColdAtoms.Scattering.exists_regWave_sub_le`

**Continuous dependence on the potential**: at a fixed `r`, wave and gain change by at most a
constant times `η` when `W` changes by `η`. The constant depends on `W₂`, `M`, `c`, `r`, `f₀`.

```lean
theorem PhyslibColdAtoms.Scattering.exists_regWave_sub_le {W₂ f₀ : ℝ → ℝ} {M c : ℝ} {d : ℕ}
  (hW₂ : PhyslibColdAtoms.Scattering.BoundedBy W₂ M) (hf₀ : Continuous f₀) (hc : 0 ≤ c) {r : ℝ}
  (hr : c ≤ r) :
  ∃ C,
    0 ≤ C ∧
      ∀ (W₁ : ℝ → ℝ) (η : ℝ),
        PhyslibColdAtoms.Scattering.BoundedBy W₁ M →
          (∀ (s : ℝ), |W₁ s - W₂ s| ≤ η) →
            |PhyslibColdAtoms.Scattering.regWave d W₁ c f₀ r -
                    PhyslibColdAtoms.Scattering.regWave d W₂ c f₀ r| ≤
                η * C ∧
              |PhyslibColdAtoms.Scattering.gained d W₁
                      (PhyslibColdAtoms.Scattering.regWave d W₁ c f₀) c r -
                    PhyslibColdAtoms.Scattering.gained d W₂
                      (PhyslibColdAtoms.Scattering.regWave d W₂ c f₀) c r| ≤
                η * C
```

Hypotheses:

- `hW₂ : PhyslibColdAtoms.Scattering.BoundedBy W₂ M`
- `hf₀ : Continuous f₀`
- `hc : 0 ≤ c`
- `hr : c ≤ r`
