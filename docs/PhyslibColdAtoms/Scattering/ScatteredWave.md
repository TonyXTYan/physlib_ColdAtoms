# What a collision adds to a wave, to all orders in the interaction

Module `PhyslibColdAtoms.Scattering.ScatteredWave`, source [`PhyslibColdAtoms/Scattering/ScatteredWave.lean`](../../../PhyslibColdAtoms/Scattering/ScatteredWave.lean).

## Overview

A wave starts as `φ` and moves freely by the unitary maps `U t`. An interaction `V` is switched on.
In the interaction picture, with the free motion taken out, the wave `c t` obeys

`iħ ċ = U(t)⁻¹ V U(t) c`, `c 0 = φ`,

and `c t - φ` is the **scattered wave**. Nothing here depends on the space: `φ` can be any wave
packet, and the number of modes is not limited.

## Key results

* `exists_isWave`, `IsWave.unique` : for a bounded `V` the wave exists at all times and is unique.
* `IsWave.norm_eq` : its norm does not change.
* `IsWave.norm_sub_le` : **the scattered wave is at most what the interaction does to the free
  wave**, `‖c t - φ‖ ≤ (1/ħ)∫₀ᵗ ‖V U(s) φ‖ ds`. This holds to all orders, however strong `V` is.
* `IsWave.norm_symmetry_sub_le` : if a map `R`, like a rotation, commutes with the free motion and
  the interaction, the scattered wave is symmetric under `R` up to
  `(1/ħ)∫₀ᵗ ‖V U(s)(Rφ - φ)‖ ds`. So only that part of the free wave counts that is not symmetric
  itself **and** meets the interaction.
* `IsWave.symmetry_eq` : if the interaction does not see `R` at all (`V R = V`), as a contact term
  does not see a rotation, **the scattered wave is exactly symmetric**, whatever the packet was.

## A. A bound for the norm of a solution

### `PhyslibColdAtoms.Scattering.norm_le_integral_of_inner_le`

If `Re⟨f, f'⟩ ≤ g‖f‖`, the norm of `f` grows by at most `∫g`.

```lean
theorem PhyslibColdAtoms.Scattering.norm_le_integral_of_inner_le.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {f f' : ℝ → E} {g : ℝ → ℝ} (hf : ∀ (t : ℝ), HasDerivAt f (f' t) t)
  (hg : Continuous g) (hg0 : ∀ (t : ℝ), 0 ≤ g t) (h0 : f 0 = 0)
  (h : ∀ (t : ℝ), RCLike.re (inner ℂ (f t) (f' t)) ≤ g t * ‖f t‖) {t : ℝ} (ht : 0 ≤ t) :
  ‖f t‖ ≤ ∫ (s : ℝ) in 0..t, g s
```

Hypotheses:

- `hf : ∀ (t : ℝ), HasDerivAt f (f' t) t`
- `hg : Continuous g`
- `hg0 : ∀ (t : ℝ), 0 ≤ g t`
- `h0 : f 0 = 0`
- `h : ∀ (t : ℝ), RCLike.re (inner ℂ (f t) (f' t)) ≤ g t * ‖f t‖`
- `ht : 0 ≤ t`

## B. The wave

### `PhyslibColdAtoms.Scattering.IsWave`

The wave `c`, with the free motion `U` taken out, that starts as `φ` and feels the interaction
`V`.

```lean
structure PhyslibColdAtoms.Scattering.IsWave.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (ħ : ℝ) (U : ℝ → E ≃ₗᵢ[ℂ] E) (V : E →L[ℂ] E) (φ : E) (c : ℝ → E) : Prop
```

Definition:

```lean
structure IsWave (ħ : ℝ) (U : ℝ → E ≃ₗᵢ[ℂ] E) (V : E →L[ℂ] E) (φ : E) (c : ℝ → E) : Prop where
  start : c 0 = φ
  hasDerivAt : ∀ t, HasDerivAt c (-(Complex.I / ħ) • (U t).symm (V (U t (c t)))) t
```

### `PhyslibColdAtoms.Scattering.IsWave.sub`

```lean
theorem PhyslibColdAtoms.Scattering.IsWave.sub.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {ħ : ℝ} {U : ℝ → E ≃ₗᵢ[ℂ] E} {V : E →L[ℂ] E} {φ φ' : E} {c c' : ℝ → E}
  (h : PhyslibColdAtoms.Scattering.IsWave ħ U V φ c)
  (h' : PhyslibColdAtoms.Scattering.IsWave ħ U V φ' c') :
  PhyslibColdAtoms.Scattering.IsWave ħ U V (φ - φ') fun t => c t - c' t
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsWave ħ U V φ c`
- `h' : PhyslibColdAtoms.Scattering.IsWave ħ U V φ' c'`

### `PhyslibColdAtoms.Scattering.IsWave.map`

A map that commutes with the free motion and the interaction takes waves to waves.

```lean
theorem PhyslibColdAtoms.Scattering.IsWave.map.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {ħ : ℝ} {U : ℝ → E ≃ₗᵢ[ℂ] E} {V : E →L[ℂ] E} {φ : E} {c : ℝ → E}
  (h : PhyslibColdAtoms.Scattering.IsWave ħ U V φ c) (R : E →L[ℂ] E)
  (hU : ∀ (t : ℝ) (x : E), R ((U t).symm x) = (U t).symm (R x))
  (hU' : ∀ (t : ℝ) (x : E), R ((U t) x) = (U t) (R x)) (hV : ∀ (x : E), R (V x) = V (R x)) :
  PhyslibColdAtoms.Scattering.IsWave ħ U V (R φ) fun t => R (c t)
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsWave ħ U V φ c`
- `hU : ∀ (t : ℝ) (x : E), R ((U t).symm x) = (U t).symm (R x)`
- `hU' : ∀ (t : ℝ) (x : E), R ((U t) x) = (U t) (R x)`
- `hV : ∀ (x : E), R (V x) = V (R x)`

### `PhyslibColdAtoms.Scattering.IsWave.re_inner_self`

The interaction alone does not change the norm: `Re⟨x, -(i/ħ)Ax⟩ = 0`.

```lean
theorem PhyslibColdAtoms.Scattering.IsWave.re_inner_self.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {V : E →L[ℂ] E} (hV : (↑V).IsSymmetric) (ħ : ℝ) (W : E ≃ₗᵢ[ℂ] E) (x : E) :
  RCLike.re (inner ℂ x (-(Complex.I / ↑ħ) • W.symm (V (W x)))) = 0
```

Hypotheses:

- `hV : (↑V).IsSymmetric`

### `PhyslibColdAtoms.Scattering.IsWave.norm_eq`

**The norm does not change.**

```lean
theorem PhyslibColdAtoms.Scattering.IsWave.norm_eq.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {ħ : ℝ} {U : ℝ → E ≃ₗᵢ[ℂ] E} {V : E →L[ℂ] E} {φ : E} {c : ℝ → E}
  (h : PhyslibColdAtoms.Scattering.IsWave ħ U V φ c) (hV : (↑V).IsSymmetric) (t : ℝ) : ‖c t‖ = ‖φ‖
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsWave ħ U V φ c`
- `hV : (↑V).IsSymmetric`

### `PhyslibColdAtoms.Scattering.IsWave.unique`

**There is only one wave** for each start.

```lean
theorem PhyslibColdAtoms.Scattering.IsWave.unique.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {ħ : ℝ} {U : ℝ → E ≃ₗᵢ[ℂ] E} {V : E →L[ℂ] E} {φ : E} {c c' : ℝ → E}
  (h : PhyslibColdAtoms.Scattering.IsWave ħ U V φ c)
  (h' : PhyslibColdAtoms.Scattering.IsWave ħ U V φ c') (hV : (↑V).IsSymmetric) : c = c'
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsWave ħ U V φ c`
- `h' : PhyslibColdAtoms.Scattering.IsWave ħ U V φ c'`
- `hV : (↑V).IsSymmetric`

### `PhyslibColdAtoms.Scattering.IsWave.norm_sub_le`

**The scattered wave is at most what the interaction does to the free wave**, to all orders:
`‖c t - φ‖ ≤ (1/ħ)∫₀ᵗ ‖V U(s)φ‖ ds`.

```lean
theorem PhyslibColdAtoms.Scattering.IsWave.norm_sub_le.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {ħ : ℝ} {U : ℝ → E ≃ₗᵢ[ℂ] E} {V : E →L[ℂ] E} {φ : E} {c : ℝ → E}
  (h : PhyslibColdAtoms.Scattering.IsWave ħ U V φ c) (hV : (↑V).IsSymmetric) (hħ : 0 < ħ)
  (hU : ∀ (x : E), Continuous fun t => (U t) x) {t : ℝ} (ht : 0 ≤ t) :
  ‖c t - φ‖ ≤ (∫ (s : ℝ) in 0..t, ‖V ((U s) φ)‖) / ħ
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsWave ħ U V φ c`
- `hV : (↑V).IsSymmetric`
- `hħ : 0 < ħ`
- `hU : ∀ (x : E), Continuous fun t => (U t) x`
- `ht : 0 ≤ t`

### `PhyslibColdAtoms.Scattering.IsWave.norm_symmetry_sub_le`

**A symmetry of the interaction makes the scattered wave symmetric**, up to what the interaction
does to the part of the free wave that is not symmetric.

```lean
theorem PhyslibColdAtoms.Scattering.IsWave.norm_symmetry_sub_le.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {ħ : ℝ} {U : ℝ → E ≃ₗᵢ[ℂ] E} {V : E →L[ℂ] E} {φ : E} {c : ℝ → E}
  (h : PhyslibColdAtoms.Scattering.IsWave ħ U V φ c) (hV : (↑V).IsSymmetric) (hħ : 0 < ħ)
  (hU : ∀ (x : E), Continuous fun t => (U t) x) (R : E →L[ℂ] E)
  (hR : ∀ (t : ℝ) (x : E), R ((U t) x) = (U t) (R x)) (hRV : ∀ (x : E), R (V x) = V (R x)) {t : ℝ}
  (ht : 0 ≤ t) : ‖R (c t - φ) - (c t - φ)‖ ≤ (∫ (s : ℝ) in 0..t, ‖V ((U s) (R φ - φ))‖) / ħ
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsWave ħ U V φ c`
- `hV : (↑V).IsSymmetric`
- `hħ : 0 < ħ`
- `hU : ∀ (x : E), Continuous fun t => (U t) x`
- `hR : ∀ (t : ℝ) (x : E), R ((U t) x) = (U t) (R x)`
- `hRV : ∀ (x : E), R (V x) = V (R x)`
- `ht : 0 ≤ t`

### `PhyslibColdAtoms.Scattering.IsWave.symmetry_eq`

**If the interaction does not see `R`, the scattered wave is exactly symmetric under `R`**, for
every wave packet and to all orders.

```lean
theorem PhyslibColdAtoms.Scattering.IsWave.symmetry_eq.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {ħ : ℝ} {U : ℝ → E ≃ₗᵢ[ℂ] E} {V : E →L[ℂ] E} {φ : E} {c : ℝ → E}
  (h : PhyslibColdAtoms.Scattering.IsWave ħ U V φ c) (hV : (↑V).IsSymmetric) (hħ : 0 < ħ)
  (hU : ∀ (x : E), Continuous fun t => (U t) x) (R : E →L[ℂ] E)
  (hR : ∀ (t : ℝ) (x : E), R ((U t) x) = (U t) (R x)) (hRV : ∀ (x : E), R (V x) = V x)
  (hVR : ∀ (x : E), V (R x) = V x) {t : ℝ} (ht : 0 ≤ t) : R (c t - φ) = c t - φ
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsWave ħ U V φ c`
- `hV : (↑V).IsSymmetric`
- `hħ : 0 < ħ`
- `hU : ∀ (x : E), Continuous fun t => (U t) x`
- `hR : ∀ (t : ℝ) (x : E), R ((U t) x) = (U t) (R x)`
- `hRV : ∀ (x : E), R (V x) = V x`
- `hVR : ∀ (x : E), V (R x) = V x`
- `ht : 0 ≤ t`

## C. The wave exists

### `PhyslibColdAtoms.Scattering.orderTerm`

The terms of the series in powers of the interaction.

```lean
def PhyslibColdAtoms.Scattering.orderTerm.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (A : ℝ → E →L[ℂ] E) (φ : E) : ℕ → ℝ → E
```

Definition:

```lean
noncomputable def orderTerm (A : ℝ → E →L[ℂ] E) (φ : E) : ℕ → ℝ → E
  | 0 => fun _ => φ
  | n + 1 => fun t => ∫ s in (0 : ℝ)..t, A s (orderTerm A φ n s)
```

### `PhyslibColdAtoms.Scattering.continuous_apply_path`

A family of bounded maps that is continuous on each vector is continuous along continuous
paths.

```lean
theorem PhyslibColdAtoms.Scattering.continuous_apply_path.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {A : ℝ → E →L[ℂ] E} {K : ℝ} (hA : ∀ (x : E), Continuous fun t => (A t) x)
  (hK : ∀ (t : ℝ) (x : E), ‖(A t) x‖ ≤ K * ‖x‖) {f : ℝ → E} (hf : Continuous f) :
  Continuous fun t => (A t) (f t)
```

Hypotheses:

- `hA : ∀ (x : E), Continuous fun t => (A t) x`
- `hK : ∀ (t : ℝ) (x : E), ‖(A t) x‖ ≤ K * ‖x‖`
- `hf : Continuous f`

### `PhyslibColdAtoms.Scattering.continuous_orderTerm`

```lean
theorem PhyslibColdAtoms.Scattering.continuous_orderTerm.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {A : ℝ → E →L[ℂ] E} {K : ℝ} (hA : ∀ (x : E), Continuous fun t => (A t) x)
  (hK : ∀ (t : ℝ) (x : E), ‖(A t) x‖ ≤ K * ‖x‖) (φ : E) (n : ℕ) :
  Continuous (PhyslibColdAtoms.Scattering.orderTerm A φ n)
```

Hypotheses:

- `hA : ∀ (x : E), Continuous fun t => (A t) x`
- `hK : ∀ (t : ℝ) (x : E), ‖(A t) x‖ ≤ K * ‖x‖`

### `PhyslibColdAtoms.Scattering.hasDerivAt_orderTerm`

```lean
theorem PhyslibColdAtoms.Scattering.hasDerivAt_orderTerm.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] {A : ℝ → E →L[ℂ] E} {K : ℝ}
  (hA : ∀ (x : E), Continuous fun t => (A t) x) (hK : ∀ (t : ℝ) (x : E), ‖(A t) x‖ ≤ K * ‖x‖)
  (φ : E) (n : ℕ) (t : ℝ) :
  HasDerivAt (PhyslibColdAtoms.Scattering.orderTerm A φ (n + 1))
    ((A t) (PhyslibColdAtoms.Scattering.orderTerm A φ n t)) t
```

Hypotheses:

- `[CompleteSpace E]`
- `hA : ∀ (x : E), Continuous fun t => (A t) x`
- `hK : ∀ (t : ℝ) (x : E), ‖(A t) x‖ ≤ K * ‖x‖`

### `PhyslibColdAtoms.Scattering.norm_orderTerm_le`

```lean
theorem PhyslibColdAtoms.Scattering.norm_orderTerm_le.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {A : ℝ → E →L[ℂ] E} {K : ℝ} (hK0 : 0 ≤ K)
  (hK : ∀ (t : ℝ) (x : E), ‖(A t) x‖ ≤ K * ‖x‖) (φ : E) (n : ℕ) (t : ℝ) :
  ‖PhyslibColdAtoms.Scattering.orderTerm A φ n t‖ ≤ ‖φ‖ * ((K * |t|) ^ n / ↑n.factorial)
```

Hypotheses:

- `hK0 : 0 ≤ K`
- `hK : ∀ (t : ℝ) (x : E), ‖(A t) x‖ ≤ K * ‖x‖`

### `PhyslibColdAtoms.Scattering.exists_linear_solution`

A linear equation `ċ = A(t)c` with bounded maps that are continuous on each vector has a
solution at all times.

```lean
theorem PhyslibColdAtoms.Scattering.exists_linear_solution.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] {A : ℝ → E →L[ℂ] E} {K : ℝ}
  (hA : ∀ (x : E), Continuous fun t => (A t) x) (hK0 : 0 ≤ K)
  (hK : ∀ (t : ℝ) (x : E), ‖(A t) x‖ ≤ K * ‖x‖) (φ : E) :
  ∃ c, c 0 = φ ∧ ∀ (t : ℝ), HasDerivAt c ((A t) (c t)) t
```

Hypotheses:

- `[CompleteSpace E]`
- `hA : ∀ (x : E), Continuous fun t => (A t) x`
- `hK0 : 0 ≤ K`
- `hK : ∀ (t : ℝ) (x : E), ‖(A t) x‖ ≤ K * ‖x‖`

### `PhyslibColdAtoms.Scattering.exists_isWave`

**The wave exists**, at all times and for every start.

```lean
theorem PhyslibColdAtoms.Scattering.exists_isWave.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {U : ℝ → E ≃ₗᵢ[ℂ] E} [CompleteSpace E] (ħ : ℝ)
  (hU : ∀ (x : E), Continuous fun t => (U t) x) (V : E →L[ℂ] E) (φ : E) :
  ∃ c, PhyslibColdAtoms.Scattering.IsWave ħ U V φ c
```

Hypotheses:

- `[CompleteSpace E]`
- `hU : ∀ (x : E), Continuous fun t => (U t) x`
