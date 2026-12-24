# When the higher waves grow at the edge

Module `PhyslibColdAtoms.Scattering.EdgeGrowth`, source [`PhyslibColdAtoms/Scattering/EdgeGrowth.lean`](../../../PhyslibColdAtoms/Scattering/EdgeGrowth.lean).

## Overview

`PartialWaves` bounds every wave that grows at the edge of the potential. Here this condition is
reduced to **one wave at zero energy**, by Sturm's comparison: of two waves, the one with the larger
`l(l+1)/r² + U - k²` bends more strongly away from the axis. So as long as the lower wave has no
zero, the higher one has none either, and it grows faster.

The centrifugal term `l(l+1)/r²` of a higher wave outweighs the energy `k²` for `kr ≤ 1`, so the
s-wave at zero energy decides about every `l ≥ 1`. For it the condition is `0 ≤ a < R`, a statement
on the scattering length alone.

## Key results

* `RadialFrom.compare` : Sturm's comparison for measurable potentials, from a core or the origin.
* `ShortRange.growsAtEdge_of_scatteringLength` : **if the zero-energy s-wave has no zero up to the
  range and `0 ≤ a < R`, every wave with `l ≥ 1` grows at the edge** for `kR ≤ 1`.
* `ShortRange.growsAtEdge_of_scatteringVolume` : for a negative scattering length: if the
  zero-energy p-wave has no zero up to the range and `-R³/6 ≤ V_p < R³/3`, every `l ≥ 2` does.
* `ShortRange.growsAtEdge_of_nonneg`, `hardSphere_growsAtEdge` : always for a repulsive potential.

## Hypotheses

The first criterion asks for a zero-energy s-wave without a zero and for `0 ≤ a < R`, so it does not
cover a negative or a large scattering length. `ShortRange.growsAtEdge_of_wave` starts the comparison
at any `l` and any energy at which the wave has no zero, for example at the p-wave. For waves that do
have zeros the bounds of `PartialWaves` still hold, but each has to be checked at the edge.

## A. Sturm's comparison

### `PhyslibColdAtoms.Scattering.absolutelyContinuous_of_hasDerivAt`

A function with a continuous slope is absolutely continuous.

```lean
theorem PhyslibColdAtoms.Scattering.absolutelyContinuous_of_hasDerivAt {f f' : ℝ → ℝ} {a b : ℝ}
  (h : ∀ x ∈ Set.uIcc a b, HasDerivAt f (f' x) x) (hc : ContinuousOn f' (Set.uIcc a b)) :
  AbsolutelyContinuousOnInterval f a b
```

Hypotheses:

- `h : ∀ x ∈ Set.uIcc a b, HasDerivAt f (f' x) x`
- `hc : ContinuousOn f' (Set.uIcc a b)`

### `PhyslibColdAtoms.Scattering.RadialFrom`

A wave `u'' = W u` on `(c, R]` that starts at `c` with the value zero, is positive at first and
has a slope that stays finite there. `W` need not be bounded at `c`.

```lean
structure PhyslibColdAtoms.Scattering.RadialFrom (W u p : ℝ → ℝ) (c R : ℝ) : Prop
```

Definition:

```lean
structure RadialFrom (W u p : ℝ → ℝ) (c R : ℝ) : Prop where
  hasDerivAt : ∀ r ∈ Ioc c R, HasDerivAt u (p r) r
  ac : ∀ a ∈ Ioc c R, AbsolutelyContinuousOnInterval p a R
  eq : ∀ᵐ r, r ∈ Ioc c R → HasDerivAt p (W r * u r) r
  start : Tendsto u (𝓝[>] c) (𝓝 0)
  slope : ∃ P, Tendsto p (𝓝[>] c) (𝓝 P)
  pos : ∀ᶠ r in 𝓝[>] c, 0 < u r
```

### `PhyslibColdAtoms.Scattering.RadialFrom.continuousOn`

```lean
theorem PhyslibColdAtoms.Scattering.RadialFrom.continuousOn {W₁ u₁ p₁ : ℝ → ℝ} {c R : ℝ}
  (h : PhyslibColdAtoms.Scattering.RadialFrom W₁ u₁ p₁ c R) : ContinuousOn u₁ (Set.Ioc c R)
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.RadialFrom W₁ u₁ p₁ c R`

### `PhyslibColdAtoms.Scattering.RadialFrom.wronskian_mono`

The combination `u₁u₂' - u₂u₁'` grows where `(W₂ - W₁)u₁u₂ ≥ 0`.

```lean
theorem PhyslibColdAtoms.Scattering.RadialFrom.wronskian_mono {W₁ W₂ u₁ p₁ u₂ p₂ : ℝ → ℝ} {c R : ℝ}
  (h₁ : PhyslibColdAtoms.Scattering.RadialFrom W₁ u₁ p₁ c R)
  (h₂ : PhyslibColdAtoms.Scattering.RadialFrom W₂ u₂ p₂ c R) {a b : ℝ} (ha : a ∈ Set.Ioc c R)
  (hab : a ≤ b) (hb : b ≤ R) (hW : ∀ r ∈ Set.Ioo a b, 0 ≤ (W₂ r - W₁ r) * (u₁ r * u₂ r)) :
  u₁ a * p₂ a - u₂ a * p₁ a ≤ u₁ b * p₂ b - u₂ b * p₁ b
```

Hypotheses:

- `h₁ : PhyslibColdAtoms.Scattering.RadialFrom W₁ u₁ p₁ c R`
- `h₂ : PhyslibColdAtoms.Scattering.RadialFrom W₂ u₂ p₂ c R`
- `ha : a ∈ Set.Ioc c R`
- `hab : a ≤ b`
- `hb : b ≤ R`
- `hW : ∀ r ∈ Set.Ioo a b, 0 ≤ (W₂ r - W₁ r) * (u₁ r * u₂ r)`

### `PhyslibColdAtoms.Scattering.RadialFrom.tendsto_wronskian`

It is zero at the start.

```lean
theorem PhyslibColdAtoms.Scattering.RadialFrom.tendsto_wronskian {W₁ W₂ u₁ p₁ u₂ p₂ : ℝ → ℝ} {c R : ℝ}
  (h₁ : PhyslibColdAtoms.Scattering.RadialFrom W₁ u₁ p₁ c R)
  (h₂ : PhyslibColdAtoms.Scattering.RadialFrom W₂ u₂ p₂ c R) :
  Filter.Tendsto (fun r => u₁ r * p₂ r - u₂ r * p₁ r) (nhdsWithin c (Set.Ioi c)) (nhds 0)
```

Hypotheses:

- `h₁ : PhyslibColdAtoms.Scattering.RadialFrom W₁ u₁ p₁ c R`
- `h₂ : PhyslibColdAtoms.Scattering.RadialFrom W₂ u₂ p₂ c R`

### `PhyslibColdAtoms.Scattering.RadialFrom.wronskian_nonneg`

If the combination grows on all of `(c, b]` it is not negative at `b`.

```lean
theorem PhyslibColdAtoms.Scattering.RadialFrom.wronskian_nonneg {W₁ W₂ u₁ p₁ u₂ p₂ : ℝ → ℝ} {c R : ℝ}
  (h₁ : PhyslibColdAtoms.Scattering.RadialFrom W₁ u₁ p₁ c R)
  (h₂ : PhyslibColdAtoms.Scattering.RadialFrom W₂ u₂ p₂ c R) {b : ℝ} (hb : b ∈ Set.Ioc c R)
  (hW : ∀ r ∈ Set.Ioo c b, 0 ≤ (W₂ r - W₁ r) * (u₁ r * u₂ r)) : 0 ≤ u₁ b * p₂ b - u₂ b * p₁ b
```

Hypotheses:

- `h₁ : PhyslibColdAtoms.Scattering.RadialFrom W₁ u₁ p₁ c R`
- `h₂ : PhyslibColdAtoms.Scattering.RadialFrom W₂ u₂ p₂ c R`
- `hb : b ∈ Set.Ioc c R`
- `hW : ∀ r ∈ Set.Ioo c b, 0 ≤ (W₂ r - W₁ r) * (u₁ r * u₂ r)`

### `PhyslibColdAtoms.Scattering.RadialFrom.compare`

**Sturm's comparison.** If `W₁ ≤ W₂` and the first wave has no zero in `(c, R]`, the second one
has none either, and its slope is larger relative to its value.

```lean
theorem PhyslibColdAtoms.Scattering.RadialFrom.compare {W₁ W₂ u₁ p₁ u₂ p₂ : ℝ → ℝ} {c R : ℝ}
  (h₁ : PhyslibColdAtoms.Scattering.RadialFrom W₁ u₁ p₁ c R)
  (h₂ : PhyslibColdAtoms.Scattering.RadialFrom W₂ u₂ p₂ c R) (hW : ∀ r ∈ Set.Ioc c R, W₁ r ≤ W₂ r)
  (hu : ∀ r ∈ Set.Ioc c R, 0 < u₁ r) (r : ℝ) :
  r ∈ Set.Ioc c R → 0 < u₂ r ∧ u₂ r * p₁ r ≤ u₁ r * p₂ r
```

Hypotheses:

- `h₁ : PhyslibColdAtoms.Scattering.RadialFrom W₁ u₁ p₁ c R`
- `h₂ : PhyslibColdAtoms.Scattering.RadialFrom W₂ u₂ p₂ c R`
- `hW : ∀ r ∈ Set.Ioc c R, W₁ r ≤ W₂ r`
- `hu : ∀ r ∈ Set.Ioc c R, 0 < u₁ r`
- `r ∈ Set.Ioc c R`

## B. The waves of a short-range potential

### `PhyslibColdAtoms.Scattering.ShortRange.radialFrom_u`

The s-wave `S.u` in this form.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.radialFrom_u (S : PhyslibColdAtoms.Scattering.ShortRange)
  (k : ℝ) : PhyslibColdAtoms.Scattering.RadialFrom (S.coeff k) (S.u k) (S.p k) S.core S.range
```

### `PhyslibColdAtoms.Scattering.ShortRange.ac_flux`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.ac_flux (S : PhyslibColdAtoms.Scattering.ShortRange) (d : ℕ)
  (k : ℝ) : AbsolutelyContinuousOnInterval (S.flux d k) S.core S.range
```

### `PhyslibColdAtoms.Scattering.ShortRange.ac_inv_pow`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.ac_inv_pow (n : ℕ) {a b : ℝ}
  (h : ∀ x ∈ Set.uIcc a b, x ≠ 0) : AbsolutelyContinuousOnInterval (fun r => (r ^ n)⁻¹) a b
```

Hypotheses:

- `h : ∀ x ∈ Set.uIcc a b, x ≠ 0`

### `PhyslibColdAtoms.Scattering.ShortRange.ac_radialSlope`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.ac_radialSlope (S : PhyslibColdAtoms.Scattering.ShortRange)
  (l : ℕ) (k : ℝ) {a : ℝ} (ha : a ∈ Set.Ioc S.core S.range) :
  AbsolutelyContinuousOnInterval (S.radialSlope l k) a S.range
```

Hypotheses:

- `ha : a ∈ Set.Ioc S.core S.range`

### `PhyslibColdAtoms.Scattering.ShortRange.radialFrom_radial`

The partial wave `l` in this form.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.radialFrom_radial
  (S : PhyslibColdAtoms.Scattering.ShortRange) (l : ℕ) (k : ℝ) :
  PhyslibColdAtoms.Scattering.RadialFrom (fun r => ↑l * (↑l + 1) / r ^ 2 + S.coeff k r)
    (S.radial l k) (S.radialSlope l k) S.core S.range
```

## C. Criteria

### `PhyslibColdAtoms.Scattering.ShortRange.growsAtEdge_of_compare`

**From any wave without a zero to a higher one.** Let `u₁'' = W₁ u₁` be positive on `(c, R]`
with `u₁(R) ≤ R u₁'(R)`. If `W₁ ≤ l(l+1)/r² + U - k²`, the wave `l` is positive too and grows at the
edge.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.growsAtEdge_of_compare
  (S : PhyslibColdAtoms.Scattering.ShortRange) {W₁ u₁ p₁ : ℝ → ℝ}
  (h₁ : PhyslibColdAtoms.Scattering.RadialFrom W₁ u₁ p₁ S.core S.range) (hc : S.core < S.range)
  (hu : ∀ r ∈ Set.Ioc S.core S.range, 0 < u₁ r) (he : u₁ S.range ≤ S.range * p₁ S.range) {l : ℕ}
  {k : ℝ} (hW : ∀ r ∈ Set.Ioc S.core S.range, W₁ r ≤ ↑l * (↑l + 1) / r ^ 2 + S.coeff k r) :
  (∀ r ∈ Set.Ioc S.core S.range, 0 < S.radial l k r) ∧
    S.radial l k S.range ≤ S.range * S.radialSlope l k S.range
```

Hypotheses:

- `h₁ : PhyslibColdAtoms.Scattering.RadialFrom W₁ u₁ p₁ S.core S.range`
- `hc : S.core < S.range`
- `hu : ∀ r ∈ Set.Ioc S.core S.range, 0 < u₁ r`
- `he : u₁ S.range ≤ S.range * p₁ S.range`
- `hW : ∀ r ∈ Set.Ioc S.core S.range, W₁ r ≤ ↑l * (↑l + 1) / r ^ 2 + S.coeff k r`

### `PhyslibColdAtoms.Scattering.ShortRange.growsAtEdge_of_pos`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.growsAtEdge_of_pos
  {S : PhyslibColdAtoms.Scattering.ShortRange} {l : ℕ} {k : ℝ} (h0 : 0 ≤ S.radial l k S.range)
  (h : S.radial l k S.range ≤ S.range * S.radialSlope l k S.range) : S.GrowsAtEdge l k
```

Hypotheses:

- `h0 : 0 ≤ S.radial l k S.range`
- `h : S.radial l k S.range ≤ S.range * S.radialSlope l k S.range`

### `PhyslibColdAtoms.Scattering.ShortRange.growsAtEdge_of_wave`

**From the wave `m` at wave number `k₀` to every `l ≥ m` at `k ≤ k₀`**: one energy and one
angular momentum are enough.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.growsAtEdge_of_wave
  (S : PhyslibColdAtoms.Scattering.ShortRange) (hc : S.core < S.range) {m l : ℕ} (hml : m ≤ l)
  {k₀ k : ℝ} (hk : k ^ 2 ≤ k₀ ^ 2) (hu : ∀ r ∈ Set.Ioc S.core S.range, 0 < S.radial m k₀ r)
  (he : S.radial m k₀ S.range ≤ S.range * S.radialSlope m k₀ S.range) : S.GrowsAtEdge l k
```

Hypotheses:

- `hc : S.core < S.range`
- `hml : m ≤ l`
- `hk : k ^ 2 ≤ k₀ ^ 2`
- `hu : ∀ r ∈ Set.Ioc S.core S.range, 0 < S.radial m k₀ r`
- `he : S.radial m k₀ S.range ≤ S.range * S.radialSlope m k₀ S.range`

### `PhyslibColdAtoms.Scattering.ShortRange.growsAtEdge_of_sWave`

**The zero-energy s-wave decides about all higher waves.** If it has no zero up to the range and
`u(R) ≤ R u'(R)` there, every wave with `l ≥ 1` grows at the edge for `kR ≤ 1`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.growsAtEdge_of_sWave
  (S : PhyslibColdAtoms.Scattering.ShortRange) (hc : S.core < S.range)
  (hu : ∀ r ∈ Set.Ioc S.core S.range, 0 < S.u 0 r) (he : S.u 0 S.range ≤ S.range * S.p 0 S.range)
  {l : ℕ} (hl : 1 ≤ l) {k : ℝ} (hk : 0 ≤ k) (hkR : k * S.range ≤ 1) : S.GrowsAtEdge l k
```

Hypotheses:

- `hc : S.core < S.range`
- `hu : ∀ r ∈ Set.Ioc S.core S.range, 0 < S.u 0 r`
- `he : S.u 0 S.range ≤ S.range * S.p 0 S.range`
- `hl : 1 ≤ l`
- `hk : 0 ≤ k`
- `hkR : k * S.range ≤ 1`

### `PhyslibColdAtoms.Scattering.ShortRange.growsAtEdge_of_scatteringLength`

**The scattering length decides about all higher waves.** If the zero-energy s-wave has no zero
up to the range and `0 ≤ a < R`, every wave with `l ≥ 1` grows at the edge for `kR ≤ 1`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.growsAtEdge_of_scatteringLength
  (S : PhyslibColdAtoms.Scattering.ShortRange) (hc : S.core < S.range)
  (hu : ∀ r ∈ Set.Ioc S.core S.range, 0 < S.u 0 r) (ha : 0 ≤ S.scatteringLength)
  (ha' : S.scatteringLength < S.range) {l : ℕ} (hl : 1 ≤ l) {k : ℝ} (hk : 0 ≤ k)
  (hkR : k * S.range ≤ 1) : S.GrowsAtEdge l k
```

Hypotheses:

- `hc : S.core < S.range`
- `hu : ∀ r ∈ Set.Ioc S.core S.range, 0 < S.u 0 r`
- `ha : 0 ≤ S.scatteringLength`
- `ha' : S.scatteringLength < S.range`
- `hl : 1 ≤ l`
- `hk : 0 ≤ k`
- `hkR : k * S.range ≤ 1`

### `PhyslibColdAtoms.Scattering.ShortRange.growsAtEdge_of_scatteringVolume`

**The scattering volume decides about the waves beyond the p-wave**, whatever the scattering
length. If the zero-energy p-wave has no zero up to the range and `-R³/6 ≤ V_p < R³/3`, every wave
with `l ≥ 2` grows at the edge for `kR ≤ 1`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.growsAtEdge_of_scatteringVolume
  (S : PhyslibColdAtoms.Scattering.ShortRange) (hc : S.core < S.range)
  (hu : ∀ r ∈ Set.Ioc S.core S.range, 0 < S.pWave 0 r) (hA : S.pFar ≠ 0)
  (hV : -(S.range ^ 3 / 6) ≤ S.scatteringVolume) (hV' : S.scatteringVolume < S.range ^ 3 / 3)
  {l : ℕ} (hl : 2 ≤ l) {k : ℝ} (hk : 0 ≤ k) (hkR : k * S.range ≤ 1) : S.GrowsAtEdge l k
```

Hypotheses:

- `hc : S.core < S.range`
- `hu : ∀ r ∈ Set.Ioc S.core S.range, 0 < S.pWave 0 r`
- `hA : S.pFar ≠ 0`
- `hV : -(S.range ^ 3 / 6) ≤ S.scatteringVolume`
- `hV' : S.scatteringVolume < S.range ^ 3 / 3`
- `hl : 2 ≤ l`
- `hk : 0 ≤ k`
- `hkR : k * S.range ≤ 1`

### `PhyslibColdAtoms.Scattering.ShortRange.growsAtEdge_of_nonneg`

**A repulsive potential always qualifies**, with or without a hard core.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.growsAtEdge_of_nonneg
  (S : PhyslibColdAtoms.Scattering.ShortRange) (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) {l : ℕ}
  (hl : 1 ≤ l) {k : ℝ} (hk : 0 ≤ k) (hkR : k * S.range ≤ 1) : S.GrowsAtEdge l k
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hl : 1 ≤ l`
- `hk : 0 ≤ k`
- `hkR : k * S.range ≤ 1`

### `PhyslibColdAtoms.Scattering.hardSphere_growsAtEdge`

Hard spheres qualify at every `kR ≤ 1`.

```lean
theorem PhyslibColdAtoms.Scattering.hardSphere_growsAtEdge {R : ℝ} (hR : 0 ≤ R) {l : ℕ} (hl : 1 ≤ l) {k : ℝ}
  (hk : 0 ≤ k) (hkR : k * R ≤ 1) : (PhyslibColdAtoms.Scattering.hardSphere R hR).GrowsAtEdge l k
```

Hypotheses:

- `hR : 0 ≤ R`
- `hl : 1 ≤ l`
- `hk : 0 ≤ k`
- `hkR : k * R ≤ 1`
