# The potential far out times a function of `kr`

Module `PhyslibColdAtoms.Scattering.TailKernel`, source [`PhyslibColdAtoms/Scattering/TailKernel.lean`](../../../PhyslibColdAtoms/Scattering/TailKernel.lean).

## Overview

Along the tail the free waves enter as `U(r) q(kr)`, where `q` is a product of two of them. Each slope in `k` brings a factor
`r`, and with `|U| ≤ D/r⁶` two of them leave an integrable function.

## Key results

* `kern` : a function as an element of the integrable functions beyond `a`.
* `kernel_slopes` : **`U(r) q(kr)` is a smooth function of `k`** with values in the integrable functions, with the bound `QD/a⁵`
  and the scale `a`.

### `PhyslibColdAtoms.Scattering.kern`

A function as an element of the integrable functions beyond `a`.

```lean
def PhyslibColdAtoms.Scattering.kern (a : ℝ) (F : ℝ → ℝ) :
  ↥(MeasureTheory.Lp ℝ 1 (MeasureTheory.volume.restrict (Set.Ioi a)))
```

Definition:

```lean
noncomputable def kern (a : ℝ) (F : ℝ → ℝ) : Lp ℝ 1 (volume.restrict (Ioi a)) :=
  open Classical in if h : Integrable F (volume.restrict (Ioi a)) then h.toL1 F else 0
```

### `PhyslibColdAtoms.Scattering.kern_eq`

```lean
theorem PhyslibColdAtoms.Scattering.kern_eq {a : ℝ} {F : ℝ → ℝ}
  (h : MeasureTheory.IntegrableOn F (Set.Ioi a) MeasureTheory.volume) :
  PhyslibColdAtoms.Scattering.kern a F = MeasureTheory.Integrable.toL1 F ⋯
```

Hypotheses:

- `h : MeasureTheory.IntegrableOn F (Set.Ioi a) MeasureTheory.volume`

### `PhyslibColdAtoms.Scattering.kern_coe`

```lean
theorem PhyslibColdAtoms.Scattering.kern_coe {a : ℝ} {F : ℝ → ℝ}
  (h : MeasureTheory.IntegrableOn F (Set.Ioi a) MeasureTheory.volume) :
  ∀ᵐ (s : ℝ) ∂MeasureTheory.volume.restrict (Set.Ioi a),
    ↑↑(PhyslibColdAtoms.Scattering.kern a F) s = F s
```

Hypotheses:

- `h : MeasureTheory.IntegrableOn F (Set.Ioi a) MeasureTheory.volume`

### `PhyslibColdAtoms.Scattering.norm_kern_le`

```lean
theorem PhyslibColdAtoms.Scattering.norm_kern_le {a : ℝ} {F G : ℝ → ℝ}
  (h : MeasureTheory.IntegrableOn F (Set.Ioi a) MeasureTheory.volume)
  (hG : MeasureTheory.IntegrableOn G (Set.Ioi a) MeasureTheory.volume)
  (hFG : ∀ (s : ℝ), a < s → |F s| ≤ G s) :
  ‖PhyslibColdAtoms.Scattering.kern a F‖ ≤ ∫ (s : ℝ) in Set.Ioi a, G s
```

Hypotheses:

- `h : MeasureTheory.IntegrableOn F (Set.Ioi a) MeasureTheory.volume`
- `hG : MeasureTheory.IntegrableOn G (Set.Ioi a) MeasureTheory.volume`
- `hFG : ∀ (s : ℝ), a < s → |F s| ≤ G s`

### `PhyslibColdAtoms.Scattering.piece`

The potential times a power of the distance times a function of `kr`.

```lean
def PhyslibColdAtoms.Scattering.piece (U : ℝ → ℝ) (j : ℕ) (f : ℝ → ℝ) (k s : ℝ) : ℝ
```

Definition:

```lean
def piece (U : ℝ → ℝ) (j : ℕ) (f : ℝ → ℝ) (k s : ℝ) : ℝ := U s * s ^ j * f (k * s)
```

### `PhyslibColdAtoms.Scattering.integral_pow_div_six`

`∫_a^∞ s^j/s⁶ ds ≤ a^j/a⁵`.

```lean
theorem PhyslibColdAtoms.Scattering.integral_pow_div_six {a : ℝ} (ha : 0 < a) {j : ℕ} (hj : j ≤ 3) :
  MeasureTheory.IntegrableOn (fun s => s ^ j / s ^ 6) (Set.Ioi a) MeasureTheory.volume ∧
    ∫ (s : ℝ) in Set.Ioi a, s ^ j / s ^ 6 ≤ a ^ j / a ^ 5
```

Hypotheses:

- `ha : 0 < a`
- `hj : j ≤ 3`

### `PhyslibColdAtoms.Scattering.piece_le`

```lean
theorem PhyslibColdAtoms.Scattering.piece_le {a D : ℝ} {U : ℝ → ℝ} (ha : 0 < a)
  (hD : ∀ (s : ℝ), a < s → |U s| ≤ D / s ^ 6) {j : ℕ} {f : ℝ → ℝ} {Q k : ℝ}
  (hf : ∀ (x : ℝ), k * a < x → |f x| ≤ Q) (hk : 0 < k) {s : ℝ} (hs : a < s) :
  |PhyslibColdAtoms.Scattering.piece U j f k s| ≤ Q * D * (s ^ j / s ^ 6)
```

Hypotheses:

- `ha : 0 < a`
- `hD : ∀ (s : ℝ), a < s → |U s| ≤ D / s ^ 6`
- `hf : ∀ (x : ℝ), k * a < x → |f x| ≤ Q`
- `hk : 0 < k`
- `hs : a < s`

### `PhyslibColdAtoms.Scattering.integrable_piece`

```lean
theorem PhyslibColdAtoms.Scattering.integrable_piece {a D : ℝ} {U : ℝ → ℝ} (hU : Measurable U) (ha : 0 < a)
  (hD : ∀ (s : ℝ), a < s → |U s| ≤ D / s ^ 6) {j : ℕ} (hj : j ≤ 3) {f : ℝ → ℝ} {Q k : ℝ}
  (hf : ∀ (x : ℝ), k * a < x → |f x| ≤ Q) (hk : 0 < k) (hc : ContinuousOn f (Set.Ioi 0)) :
  MeasureTheory.IntegrableOn (PhyslibColdAtoms.Scattering.piece U j f k) (Set.Ioi a)
    MeasureTheory.volume
```

Hypotheses:

- `hU : Measurable U`
- `ha : 0 < a`
- `hD : ∀ (s : ℝ), a < s → |U s| ≤ D / s ^ 6`
- `hj : j ≤ 3`
- `hf : ∀ (x : ℝ), k * a < x → |f x| ≤ Q`
- `hk : 0 < k`
- `hc : ContinuousOn f (Set.Ioi 0)`

### `PhyslibColdAtoms.Scattering.hasDerivAt_kern_piece`

**The slope in `k`**: one more power of the distance, and the slope of the function.

```lean
theorem PhyslibColdAtoms.Scattering.hasDerivAt_kern_piece {a D x₀ : ℝ} {U : ℝ → ℝ} (hU : Measurable U)
  (ha : 0 < a) (hD : ∀ (s : ℝ), a < s → |U s| ≤ D / s ^ 6) {j : ℕ} (hj : j ≤ 1) {f f' f'' : ℝ → ℝ}
  {Q : ℝ} (h1 : ∀ (x : ℝ), 0 < x → HasDerivAt f (f' x) x)
  (h2 : ∀ (x : ℝ), 0 < x → HasDerivAt f' (f'' x) x) (hx₀ : 0 < x₀)
  (b0 : ∀ (x : ℝ), x₀ < x → |f x| ≤ Q) (b1 : ∀ (x : ℝ), x₀ < x → |f' x| ≤ Q)
  (b2 : ∀ (x : ℝ), x₀ < x → |f'' x| ≤ Q) {k : ℝ} (hk : x₀ / a < k) :
  HasDerivAt
    (fun k => PhyslibColdAtoms.Scattering.kern a (PhyslibColdAtoms.Scattering.piece U j f k))
    (PhyslibColdAtoms.Scattering.kern a (PhyslibColdAtoms.Scattering.piece U (j + 1) f' k)) k
```

Hypotheses:

- `hU : Measurable U`
- `ha : 0 < a`
- `hD : ∀ (s : ℝ), a < s → |U s| ≤ D / s ^ 6`
- `hj : j ≤ 1`
- `h1 : ∀ (x : ℝ), 0 < x → HasDerivAt f (f' x) x`
- `h2 : ∀ (x : ℝ), 0 < x → HasDerivAt f' (f'' x) x`
- `hx₀ : 0 < x₀`
- `b0 : ∀ (x : ℝ), x₀ < x → |f x| ≤ Q`
- `b1 : ∀ (x : ℝ), x₀ < x → |f' x| ≤ Q`
- `b2 : ∀ (x : ℝ), x₀ < x → |f'' x| ≤ Q`
- `hk : x₀ / a < k`

### `PhyslibColdAtoms.Scattering.continuousOn_kern_piece`

The function with two powers of the distance is continuous in `k`.

```lean
theorem PhyslibColdAtoms.Scattering.continuousOn_kern_piece {a D x₀ : ℝ} {U : ℝ → ℝ} (hU : Measurable U)
  (ha : 0 < a) (hD : ∀ (s : ℝ), a < s → |U s| ≤ D / s ^ 6) {f f' : ℝ → ℝ} {Q : ℝ}
  (h1 : ∀ (x : ℝ), 0 < x → HasDerivAt f (f' x) x) (hx₀ : 0 < x₀)
  (b0 : ∀ (x : ℝ), x₀ < x → |f x| ≤ Q) (b1 : ∀ (x : ℝ), x₀ < x → |f' x| ≤ Q) :
  ContinuousOn
    (fun k => PhyslibColdAtoms.Scattering.kern a (PhyslibColdAtoms.Scattering.piece U 2 f k))
    (Set.Ioi (x₀ / a))
```

Hypotheses:

- `hU : Measurable U`
- `ha : 0 < a`
- `hD : ∀ (s : ℝ), a < s → |U s| ≤ D / s ^ 6`
- `h1 : ∀ (x : ℝ), 0 < x → HasDerivAt f (f' x) x`
- `hx₀ : 0 < x₀`
- `b0 : ∀ (x : ℝ), x₀ < x → |f x| ≤ Q`
- `b1 : ∀ (x : ℝ), x₀ < x → |f' x| ≤ Q`

### `PhyslibColdAtoms.Scattering.kernel_slopes`

**The potential times a function of `kr`** depends smoothly on `k`. The bounds of `q` and its slopes beyond `x₀ < k₀a` give
the smoothness, and those beyond `k₀a` the size.

```lean
theorem PhyslibColdAtoms.Scattering.kernel_slopes {a D x₀ k₀ : ℝ} {U : ℝ → ℝ} (hU : Measurable U)
  (ha : 0 < a) (hD : ∀ (s : ℝ), a < s → |U s| ≤ D / s ^ 6) {q q₁ q₂ q₃ : ℝ → ℝ} {Q Q₀ : ℝ}
  (h1 : ∀ (x : ℝ), 0 < x → HasDerivAt q (q₁ x) x) (h2 : ∀ (x : ℝ), 0 < x → HasDerivAt q₁ (q₂ x) x)
  (h3 : ∀ (x : ℝ), 0 < x → HasDerivAt q₂ (q₃ x) x) (hx₀ : 0 < x₀) (hk₀ : x₀ < k₀ * a)
  (b : ∀ (x : ℝ), x₀ < x → |q x| ≤ Q ∧ |q₁ x| ≤ Q ∧ |q₂ x| ≤ Q ∧ |q₃ x| ≤ Q)
  (b' : ∀ (x : ℝ), k₀ * a < x → |q x| ≤ Q₀ ∧ |q₁ x| ≤ Q₀ ∧ |q₂ x| ≤ Q₀) :
  PhyslibColdAtoms.Scattering.SlopesLe
    (fun k => PhyslibColdAtoms.Scattering.kern a (PhyslibColdAtoms.Scattering.piece U 0 q k)) k₀
    (Q₀ * D / a ^ 5) a
```

Hypotheses:

- `hU : Measurable U`
- `ha : 0 < a`
- `hD : ∀ (s : ℝ), a < s → |U s| ≤ D / s ^ 6`
- `h1 : ∀ (x : ℝ), 0 < x → HasDerivAt q (q₁ x) x`
- `h2 : ∀ (x : ℝ), 0 < x → HasDerivAt q₁ (q₂ x) x`
- `h3 : ∀ (x : ℝ), 0 < x → HasDerivAt q₂ (q₃ x) x`
- `hx₀ : 0 < x₀`
- `hk₀ : x₀ < k₀ * a`
- `b : ∀ (x : ℝ), x₀ < x → |q x| ≤ Q ∧ |q₁ x| ≤ Q ∧ |q₂ x| ≤ Q ∧ |q₃ x| ≤ Q`
- `b' : ∀ (x : ℝ), k₀ * a < x → |q x| ≤ Q₀ ∧ |q₁ x| ≤ Q₀ ∧ |q₂ x| ≤ Q₀`
