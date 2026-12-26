# Functions with two bounded slopes

Module `PhyslibColdAtoms.Scattering.TwoSlopes`, source [`PhyslibColdAtoms/Scattering/TwoSlopes.lean`](../../../PhyslibColdAtoms/Scattering/TwoSlopes.lean).

## Overview

A function of the wave number changes over some length. If `b` bounds it at one point and `bL`, `bL²` bound its two slopes
there, the same holds for sums, products and inverses of such functions, with other numbers `b` and the same `L`.

## Key results

* `SlopesLe` : the bounds `b`, `bL` and `bL²`.
* `SlopesLe.bilin`, `SlopesLe.add`, `SlopesLe.inv` : products, sums and inverses.

### `PhyslibColdAtoms.Scattering.SlopesLe`

**Two bounded slopes at a point**: `b`, `bL` and `bL²` bound the function and its two slopes.

```lean
structure PhyslibColdAtoms.Scattering.SlopesLe.{u_1} {F : Type u_1} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (f : ℝ → F) (k₀ b L : ℝ) : Prop
```

Definition:

```lean
structure SlopesLe (f : ℝ → F) (k₀ b L : ℝ) : Prop where
  smooth : ContDiffAt ℝ 2 f k₀
  size : ‖f k₀‖ ≤ b
  slope : ‖deriv f k₀‖ ≤ b * L
  slope₂ : ‖deriv (deriv f) k₀‖ ≤ b * L ^ 2
```

### `PhyslibColdAtoms.Scattering.eventually_hasDerivAt`

```lean
theorem PhyslibColdAtoms.Scattering.eventually_hasDerivAt.{u_1} {F : Type u_1} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {k₀ : ℝ} {f : ℝ → F} (hf : ContDiffAt ℝ 2 f k₀) :
  (∀ᶠ (k : ℝ) in nhds k₀, HasDerivAt f (deriv f k) k) ∧ HasDerivAt (deriv f) (deriv (deriv f) k₀) k₀
```

Hypotheses:

- `hf : ContDiffAt ℝ 2 f k₀`

### `PhyslibColdAtoms.Scattering.deriv_eq_of_eventually`

The two slopes from any formula for them.

```lean
theorem PhyslibColdAtoms.Scattering.deriv_eq_of_eventually.{u_1} {F : Type u_1} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {k₀ : ℝ} {f g : ℝ → F} {h : F}
  (h1 : ∀ᶠ (k : ℝ) in nhds k₀, HasDerivAt f (g k) k) (h2 : HasDerivAt g h k₀) :
  deriv f k₀ = g k₀ ∧ deriv (deriv f) k₀ = h
```

Hypotheses:

- `h1 : ∀ᶠ (k : ℝ) in nhds k₀, HasDerivAt f (g k) k`
- `h2 : HasDerivAt g h k₀`

### `PhyslibColdAtoms.Scattering.SlopesLe.nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.SlopesLe.nonneg.{u_1} {F : Type u_1} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {k₀ b L : ℝ} {f : ℝ → F} (hf : PhyslibColdAtoms.Scattering.SlopesLe f k₀ b L) :
  0 ≤ b
```

Hypotheses:

- `hf : PhyslibColdAtoms.Scattering.SlopesLe f k₀ b L`

### `PhyslibColdAtoms.Scattering.SlopesLe.congr`

```lean
theorem PhyslibColdAtoms.Scattering.SlopesLe.congr.{u_1} {F : Type u_1} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {k₀ b L : ℝ} {f f' : ℝ → F} (hf : PhyslibColdAtoms.Scattering.SlopesLe f k₀ b L)
  (h : f' =ᶠ[nhds k₀] f) : PhyslibColdAtoms.Scattering.SlopesLe f' k₀ b L
```

Hypotheses:

- `hf : PhyslibColdAtoms.Scattering.SlopesLe f k₀ b L`
- `h : f' =ᶠ[nhds k₀] f`

### `PhyslibColdAtoms.Scattering.SlopesLe.mono`

```lean
theorem PhyslibColdAtoms.Scattering.SlopesLe.mono.{u_1} {F : Type u_1} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {k₀ b L : ℝ} {f : ℝ → F} (hf : PhyslibColdAtoms.Scattering.SlopesLe f k₀ b L)
  (hL : 0 ≤ L) {b' : ℝ} (h : b ≤ b') : PhyslibColdAtoms.Scattering.SlopesLe f k₀ b' L
```

Hypotheses:

- `hf : PhyslibColdAtoms.Scattering.SlopesLe f k₀ b L`
- `hL : 0 ≤ L`
- `h : b ≤ b'`

### `PhyslibColdAtoms.Scattering.SlopesLe.mono_scale`

```lean
theorem PhyslibColdAtoms.Scattering.SlopesLe.mono_scale.{u_1} {F : Type u_1} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {k₀ b L : ℝ} {f : ℝ → F} (hf : PhyslibColdAtoms.Scattering.SlopesLe f k₀ b L)
  (hL : 0 ≤ L) {L' : ℝ} (h : L ≤ L') : PhyslibColdAtoms.Scattering.SlopesLe f k₀ b L'
```

Hypotheses:

- `hf : PhyslibColdAtoms.Scattering.SlopesLe f k₀ b L`
- `hL : 0 ≤ L`
- `h : L ≤ L'`

### `PhyslibColdAtoms.Scattering.SlopesLe.const`

```lean
theorem PhyslibColdAtoms.Scattering.SlopesLe.const.{u_1} {F : Type u_1} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {L : ℝ} (x : F) (k₀ : ℝ) (hL : 0 ≤ L) :
  PhyslibColdAtoms.Scattering.SlopesLe (fun x_1 => x) k₀ ‖x‖ L
```

Hypotheses:

- `hL : 0 ≤ L`

### `PhyslibColdAtoms.Scattering.SlopesLe.of_hasDerivAt`

From a formula for the slopes.

```lean
theorem PhyslibColdAtoms.Scattering.SlopesLe.of_hasDerivAt.{u_1} {F : Type u_1} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {k₀ b L : ℝ} {f h : ℝ → F} {h' : F} (hf : ContDiffAt ℝ 2 f k₀)
  (h1 : ∀ᶠ (k : ℝ) in nhds k₀, HasDerivAt f (h k) k) (h2 : HasDerivAt h h' k₀) (b0 : ‖f k₀‖ ≤ b)
  (b1 : ‖h k₀‖ ≤ b * L) (b2 : ‖h'‖ ≤ b * L ^ 2) : PhyslibColdAtoms.Scattering.SlopesLe f k₀ b L
```

Hypotheses:

- `hf : ContDiffAt ℝ 2 f k₀`
- `h1 : ∀ᶠ (k : ℝ) in nhds k₀, HasDerivAt f (h k) k`
- `h2 : HasDerivAt h h' k₀`
- `b0 : ‖f k₀‖ ≤ b`
- `b1 : ‖h k₀‖ ≤ b * L`
- `b2 : ‖h'‖ ≤ b * L ^ 2`

### `PhyslibColdAtoms.Scattering.SlopesLe.add`

```lean
theorem PhyslibColdAtoms.Scattering.SlopesLe.add.{u_1} {F : Type u_1} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {k₀ b c L : ℝ} {f f' : ℝ → F}
  (hf : PhyslibColdAtoms.Scattering.SlopesLe f k₀ b L)
  (hg : PhyslibColdAtoms.Scattering.SlopesLe f' k₀ c L) :
  PhyslibColdAtoms.Scattering.SlopesLe (fun k => f k + f' k) k₀ (b + c) L
```

Hypotheses:

- `hf : PhyslibColdAtoms.Scattering.SlopesLe f k₀ b L`
- `hg : PhyslibColdAtoms.Scattering.SlopesLe f' k₀ c L`

### `PhyslibColdAtoms.Scattering.SlopesLe.bilin_formula`

Bounds for `B(f, g)` and its slopes, for a bilinear map.

```lean
theorem PhyslibColdAtoms.Scattering.SlopesLe.bilin_formula.{u_1, u_2, u_3} {F : Type u_1} {G : Type u_2}
  {H : Type u_3} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {k₀ : ℝ} {f : ℝ → F} {g : ℝ → G} (B : F →L[ℝ] G →L[ℝ] H)
  (hf : ContDiffAt ℝ 2 f k₀) (hg : ContDiffAt ℝ 2 g k₀) :
  deriv (fun k => (B (f k)) (g k)) k₀ = (B (deriv f k₀)) (g k₀) + (B (f k₀)) (deriv g k₀) ∧
    deriv (deriv fun k => (B (f k)) (g k)) k₀ =
      (B (deriv (deriv f) k₀)) (g k₀) + (B (deriv f k₀)) (deriv g k₀) +
        ((B (deriv f k₀)) (deriv g k₀) + (B (f k₀)) (deriv (deriv g) k₀))
```

Hypotheses:

- `hf : ContDiffAt ℝ 2 f k₀`
- `hg : ContDiffAt ℝ 2 g k₀`

### `PhyslibColdAtoms.Scattering.SlopesLe.contDiffAt_bilin`

```lean
theorem PhyslibColdAtoms.Scattering.SlopesLe.contDiffAt_bilin.{u_1, u_2, u_3} {F : Type u_1} {G : Type u_2}
  {H : Type u_3} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {k₀ : ℝ} {f : ℝ → F} {g : ℝ → G} (B : F →L[ℝ] G →L[ℝ] H)
  (hf : ContDiffAt ℝ 2 f k₀) (hg : ContDiffAt ℝ 2 g k₀) :
  ContDiffAt ℝ 2 (fun k => (B (f k)) (g k)) k₀
```

Hypotheses:

- `hf : ContDiffAt ℝ 2 f k₀`
- `hg : ContDiffAt ℝ 2 g k₀`

### `PhyslibColdAtoms.Scattering.SlopesLe.bilin`

**Products.**

```lean
theorem PhyslibColdAtoms.Scattering.SlopesLe.bilin.{u_1, u_2, u_3} {F : Type u_1} {G : Type u_2}
  {H : Type u_3} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {k₀ b c L : ℝ} {f : ℝ → F} {g : ℝ → G}
  (B : F →L[ℝ] G →L[ℝ] H) (hB : ∀ (x : F) (y : G), ‖(B x) y‖ ≤ ‖x‖ * ‖y‖) (hL : 0 ≤ L)
  (hf : PhyslibColdAtoms.Scattering.SlopesLe f k₀ b L)
  (hg : PhyslibColdAtoms.Scattering.SlopesLe g k₀ c L) :
  PhyslibColdAtoms.Scattering.SlopesLe (fun k => (B (f k)) (g k)) k₀ (4 * (b * c)) L
```

Hypotheses:

- `hB : ∀ (x : F) (y : G), ‖(B x) y‖ ≤ ‖x‖ * ‖y‖`
- `hL : 0 ≤ L`
- `hf : PhyslibColdAtoms.Scattering.SlopesLe f k₀ b L`
- `hg : PhyslibColdAtoms.Scattering.SlopesLe g k₀ c L`

### `PhyslibColdAtoms.Scattering.SlopesLe.smul`

```lean
theorem PhyslibColdAtoms.Scattering.SlopesLe.smul.{u_2} {G : Type u_2} [NormedAddCommGroup G]
  [NormedSpace ℝ G] {k₀ b c L : ℝ} {g : ℝ → G} {f : ℝ → ℝ} (hL : 0 ≤ L)
  (hf : PhyslibColdAtoms.Scattering.SlopesLe f k₀ b L)
  (hg : PhyslibColdAtoms.Scattering.SlopesLe g k₀ c L) :
  PhyslibColdAtoms.Scattering.SlopesLe (fun k => f k • g k) k₀ (4 * (b * c)) L
```

Hypotheses:

- `hL : 0 ≤ L`
- `hf : PhyslibColdAtoms.Scattering.SlopesLe f k₀ b L`
- `hg : PhyslibColdAtoms.Scattering.SlopesLe g k₀ c L`

### `PhyslibColdAtoms.Scattering.SlopesLe.mul`

```lean
theorem PhyslibColdAtoms.Scattering.SlopesLe.mul.{u_4} {k₀ b c L : ℝ} {A : Type u_4} [NormedRing A]
  [NormedAlgebra ℝ A] {f g : ℝ → A} (hL : 0 ≤ L)
  (hf : PhyslibColdAtoms.Scattering.SlopesLe f k₀ b L)
  (hg : PhyslibColdAtoms.Scattering.SlopesLe g k₀ c L) :
  PhyslibColdAtoms.Scattering.SlopesLe (fun k => f k * g k) k₀ (4 * (b * c)) L
```

Hypotheses:

- `hL : 0 ≤ L`
- `hf : PhyslibColdAtoms.Scattering.SlopesLe f k₀ b L`
- `hg : PhyslibColdAtoms.Scattering.SlopesLe g k₀ c L`

### `PhyslibColdAtoms.Scattering.SlopesLe.clm`

Through a linear map.

```lean
theorem PhyslibColdAtoms.Scattering.SlopesLe.clm.{u_1, u_2} {F : Type u_1} {G : Type u_2}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {k₀ b L : ℝ}
  {f : ℝ → F} (T : F →L[ℝ] G) {C : ℝ} (hC : 0 ≤ C) (hT : ∀ (x : F), ‖T x‖ ≤ C * ‖x‖)
  (hf : PhyslibColdAtoms.Scattering.SlopesLe f k₀ b L) :
  PhyslibColdAtoms.Scattering.SlopesLe (fun k => T (f k)) k₀ (C * b) L
```

Hypotheses:

- `hC : 0 ≤ C`
- `hT : ∀ (x : F), ‖T x‖ ≤ C * ‖x‖`
- `hf : PhyslibColdAtoms.Scattering.SlopesLe f k₀ b L`

### `PhyslibColdAtoms.Scattering.SlopesLe.inv`

**Inverses.**

```lean
theorem PhyslibColdAtoms.Scattering.SlopesLe.inv {k₀ b L : ℝ} {f : ℝ → ℂ} (hL : 0 ≤ L)
  (hf : PhyslibColdAtoms.Scattering.SlopesLe f k₀ b L) (h2 : 1 / 2 ≤ ‖f k₀‖) :
  PhyslibColdAtoms.Scattering.SlopesLe (fun k => (f k)⁻¹) k₀ (2 + 4 * b + 16 * b ^ 2) L
```

Hypotheses:

- `hL : 0 ≤ L`
- `hf : PhyslibColdAtoms.Scattering.SlopesLe f k₀ b L`
- `h2 : 1 / 2 ≤ ‖f k₀‖`

### `PhyslibColdAtoms.Scattering.contDiffAt_two`

Two slopes that are continuous make a function smooth of second order.

```lean
theorem PhyslibColdAtoms.Scattering.contDiffAt_two.{u_1} {F : Type u_1} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {k₀ : ℝ} {f g h : ℝ → F} {s : Set ℝ} (hs : IsOpen s) (hk : k₀ ∈ s)
  (h1 : ∀ k ∈ s, HasDerivAt f (g k) k) (h2 : ∀ k ∈ s, HasDerivAt g (h k) k)
  (h3 : ContinuousOn h s) : ContDiffAt ℝ 2 f k₀
```

Hypotheses:

- `hs : IsOpen s`
- `hk : k₀ ∈ s`
- `h1 : ∀ k ∈ s, HasDerivAt f (g k) k`
- `h2 : ∀ k ∈ s, HasDerivAt g (h k) k`
- `h3 : ContinuousOn h s`

### `PhyslibColdAtoms.Scattering.norm_sub_tangent_le`

A function with a bounded second slope is close to its tangent.

```lean
theorem PhyslibColdAtoms.Scattering.norm_sub_tangent_le.{u_1} {F : Type u_1} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {f g h : ℝ → F} {s : Set ℝ} (hs : Convex ℝ s)
  (h1 : ∀ k ∈ s, HasDerivAt f (g k) k) (h2 : ∀ k ∈ s, HasDerivAt g (h k) k) {C : ℝ}
  (hC : ∀ k ∈ s, ‖h k‖ ≤ C) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
  ‖f y - f x - (y - x) • g x‖ ≤ C * (y - x) ^ 2
```

Hypotheses:

- `hs : Convex ℝ s`
- `h1 : ∀ k ∈ s, HasDerivAt f (g k) k`
- `h2 : ∀ k ∈ s, HasDerivAt g (h k) k`
- `hC : ∀ k ∈ s, ‖h k‖ ≤ C`
- `hx : x ∈ s`
- `hy : y ∈ s`
