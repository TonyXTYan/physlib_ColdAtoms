# Waves with nodes: two energies decide about all in between

Module `PhyslibColdAtoms.Scattering.NodeCount`, source [`PhyslibColdAtoms/Scattering/NodeCount.lean`](../../../PhyslibColdAtoms/Scattering/NodeCount.lean).

## Overview

The bounds on the higher partial waves need each wave to grow at the edge, `R u'(R)/u(R) ≥ 1`, for
all wave numbers up to some `κ`. `EdgeGrowth` shows this from one wave without a zero. In a potential
with many bound states the low waves have zeros. Here a wave with zeros is settled by its values at
two energies: if it has as many zeros up to `R` at `κ` as at zero energy, none has come in through
`R` in between, and the growth at `κ` carries over to every smaller `k`.

The tool is Sturm's separation theorem: between two zeros of the wave at a lower energy lies one at
any higher energy, so with the energy all zeros move inwards.

## Key results

* `ShortRange.exists_zero_between` : **Sturm's separation theorem** for the radial waves, with the
  core as the zeroth zero.
* `ShortRange.finite_nodes` : a wave has finitely many zeros up to `R`.
* `ShortRange.ncard_nodes_mono` : their number does not fall with the energy.
* `ShortRange.growsAtEdge_of_nodes` : **the condition for all `0 ≤ k ≤ κ` from two energies**.
* `SixTail.of_nodes` : finitely many waves at two energies give all hypotheses of `TailAllWaves`: the
  waves below some `m` by their zeros, and the wave `m` without a zero for all higher ones.

### `PhyslibColdAtoms.Scattering.exists_sign`

A continuous function without a zero on an interval has one sign there.

```lean
theorem PhyslibColdAtoms.Scattering.exists_sign {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Set.Ioo a b))
  (h0 : ∀ r ∈ Set.Ioo a b, f r ≠ 0) : ∃ σ, σ ^ 2 = 1 ∧ ∀ r ∈ Set.Ioo a b, 0 < σ * f r
```

Hypotheses:

- `hf : ContinuousOn f (Set.Ioo a b)`
- `h0 : ∀ r ∈ Set.Ioo a b, f r ≠ 0`

### `PhyslibColdAtoms.Scattering.ShortRange.nodes`

The zeros of the wave `l` between the core and the range, the range included.

```lean
def PhyslibColdAtoms.Scattering.ShortRange.nodes (S : PhyslibColdAtoms.Scattering.ShortRange) (l : ℕ)
  (k : ℝ) : Set ℝ
```

Definition:

```lean
def nodes (k : ℝ) : Set ℝ := {r ∈ Ioc S.core S.range | S.radial l k r = 0}
```

## A. The combination `u₁u₂' - u₂u₁'` of two energies

### `PhyslibColdAtoms.Scattering.ShortRange.wronskian_sub`

It changes by `-(k'² - k²) ∫ u₁u₂`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.wronskian_sub {S : PhyslibColdAtoms.Scattering.ShortRange}
  {l : ℕ} {k k' a b : ℝ} (ha : S.core < a) (hab : a ≤ b) (hb : b ≤ S.range) :
  S.radial l k b * S.radialSlope l k' b - S.radial l k' b * S.radialSlope l k b -
      (S.radial l k a * S.radialSlope l k' a - S.radial l k' a * S.radialSlope l k a) =
    (k ^ 2 - k' ^ 2) * ∫ (r : ℝ) in a..b, S.radial l k r * S.radial l k' r
```

Hypotheses:

- `ha : S.core < a`
- `hab : a ≤ b`
- `hb : b ≤ S.range`

### `PhyslibColdAtoms.Scattering.ShortRange.wronskian_neg`

**The sign of the combination** at `b`, if both waves keep their sign on `(a, b)` and the one of
the lower energy starts from a zero at `a`, or `a` is the core.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.wronskian_neg {S : PhyslibColdAtoms.Scattering.ShortRange}
  {l : ℕ} {k k' : ℝ} (hk : k ^ 2 < k' ^ 2) {a b σ τ : ℝ} (hab : a < b) (hb : b ≤ S.range)
  (ha : a = S.core ∨ S.core < a ∧ S.radial l k a = 0)
  (h₁ : ∀ r ∈ Set.Ioo a b, 0 < σ * S.radial l k r)
  (h₂ : ∀ r ∈ Set.Ioo a b, 0 < τ * S.radial l k' r) :
  σ * τ * (S.radial l k b * S.radialSlope l k' b - S.radial l k' b * S.radialSlope l k b) < 0
```

Hypotheses:

- `hk : k ^ 2 < k' ^ 2`
- `hab : a < b`
- `hb : b ≤ S.range`
- `ha : a = S.core ∨ S.core < a ∧ S.radial l k a = 0`
- `h₁ : ∀ r ∈ Set.Ioo a b, 0 < σ * S.radial l k r`
- `h₂ : ∀ r ∈ Set.Ioo a b, 0 < τ * S.radial l k' r`

## B. Sturm's separation theorem

### `PhyslibColdAtoms.Scattering.ShortRange.exists_pos_near`

The wave is positive close to the core.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.exists_pos_near {S : PhyslibColdAtoms.Scattering.ShortRange}
  {l : ℕ} (hc : S.core < S.range) (k : ℝ) :
  ∃ x, S.core < x ∧ x < S.range ∧ ∀ r ∈ Set.Ioc S.core x, 0 < S.radial l k r
```

Hypotheses:

- `hc : S.core < S.range`

### `PhyslibColdAtoms.Scattering.ShortRange.exists_zero_between`

**Sturm's separation theorem.** Between two zeros of the wave at `k`, or between the core and a
zero, the wave at any higher energy has a zero.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.exists_zero_between
  {S : PhyslibColdAtoms.Scattering.ShortRange} {l : ℕ} {k k' : ℝ} (hk : k ^ 2 < k' ^ 2) {a b : ℝ}
  (hab : a < b) (hb : b ∈ S.nodes l k) (ha : a = S.core ∨ a ∈ S.nodes l k) :
  ∃ t ∈ Set.Ioo a b, S.radial l k' t = 0
```

Hypotheses:

- `hk : k ^ 2 < k' ^ 2`
- `hab : a < b`
- `hb : b ∈ S.nodes l k`
- `ha : a = S.core ∨ a ∈ S.nodes l k`

## C. Counting zeros

### `PhyslibColdAtoms.Scattering.ShortRange.finite_nodes`

**A wave has finitely many zeros** up to the range.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.finite_nodes {S : PhyslibColdAtoms.Scattering.ShortRange}
  {l : ℕ} (hc : S.core < S.range) (k : ℝ) : (S.nodes l k).Finite
```

Hypotheses:

- `hc : S.core < S.range`

### `PhyslibColdAtoms.Scattering.ShortRange.exists_nodes_before`

To zeros of the wave at `k` belong as many at a higher energy, each before one of them.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.exists_nodes_before
  {S : PhyslibColdAtoms.Scattering.ShortRange} {l : ℕ} {k k' : ℝ} (hk : k ^ 2 < k' ^ 2)
  (F : Finset ℝ) (hF : ↑F ⊆ S.nodes l k) :
  ∃ G, ↑G ⊆ S.nodes l k' ∧ G.card = F.card ∧ ∀ g ∈ G, ∃ f ∈ F, g < f
```

Hypotheses:

- `hk : k ^ 2 < k' ^ 2`
- `hF : ↑F ⊆ S.nodes l k`

### `PhyslibColdAtoms.Scattering.ShortRange.exists_nodes_before'`

The same for all zeros.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.exists_nodes_before'
  {S : PhyslibColdAtoms.Scattering.ShortRange} {l : ℕ} {k k' : ℝ} (hc : S.core < S.range)
  (hk : k ^ 2 < k' ^ 2) :
  ∃ G ⊆ S.nodes l k', G.ncard = (S.nodes l k).ncard ∧ ∀ g ∈ G, ∃ f ∈ S.nodes l k, g < f
```

Hypotheses:

- `hc : S.core < S.range`
- `hk : k ^ 2 < k' ^ 2`

### `PhyslibColdAtoms.Scattering.ShortRange.ncard_nodes_mono`

**The number of zeros up to the range does not fall with the energy.**

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.ncard_nodes_mono {S : PhyslibColdAtoms.Scattering.ShortRange}
  {l : ℕ} {k k' : ℝ} (hc : S.core < S.range) (hk : k ^ 2 ≤ k' ^ 2) (h0 : 0 ≤ k) (h0' : 0 ≤ k') :
  (S.nodes l k).ncard ≤ (S.nodes l k').ncard
```

Hypotheses:

- `hc : S.core < S.range`
- `hk : k ^ 2 ≤ k' ^ 2`
- `h0 : 0 ≤ k`
- `h0' : 0 ≤ k'`

## D. Growth at the edge

### `PhyslibColdAtoms.Scattering.ShortRange.growsAtEdge_of_nodes`

**Two energies decide about all in between.** Let the wave `l` have as many zeros up to the
range at `κ` as at zero energy, none of them at the range itself. If it grows at the edge at `κ`, it
does so for all `0 ≤ k ≤ κ`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.growsAtEdge_of_nodes
  {S : PhyslibColdAtoms.Scattering.ShortRange} {l : ℕ} (hc : S.core < S.range) {κ : ℝ}
  (h0 : S.radial l 0 S.range ≠ 0) (hκ : S.radial l κ S.range ≠ 0)
  (hn : (S.nodes l κ).ncard = (S.nodes l 0).ncard) (hg : S.GrowsAtEdge l κ) {k : ℝ} (hk : 0 ≤ k)
  (hkκ : k ≤ κ) : S.GrowsAtEdge l k
```

Hypotheses:

- `hc : S.core < S.range`
- `h0 : S.radial l 0 S.range ≠ 0`
- `hκ : S.radial l κ S.range ≠ 0`
- `hn : (S.nodes l κ).ncard = (S.nodes l 0).ncard`
- `hg : S.GrowsAtEdge l κ`
- `hk : 0 ≤ k`
- `hkκ : k ≤ κ`

## E. With a `1/r⁶` tail

### `PhyslibColdAtoms.Scattering.LongTail.nodes`

The zeros of the wave `l` between the core and `R`.

```lean
def PhyslibColdAtoms.Scattering.LongTail.nodes (L : PhyslibColdAtoms.Scattering.LongTail) (l : ℕ)
  (k R : ℝ) : Set ℝ
```

Definition:

```lean
def LongTail.nodes (L : LongTail) (l : ℕ) (k R : ℝ) : Set ℝ :=
  {r ∈ Ioc L.core R | L.radial l k r = 0}
```

### `PhyslibColdAtoms.Scattering.LongTail.nodes_eq_cut`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.nodes_eq_cut {L : PhyslibColdAtoms.Scattering.LongTail} {R : ℝ}
  (hR : L.core ≤ R) (l : ℕ) (k : ℝ) : L.nodes l k R = (L.cut R hR).nodes l k
```

Hypotheses:

- `hR : L.core ≤ R`

### `PhyslibColdAtoms.Scattering.SixTail.of_nodes`

**Finitely many waves at two energies.** The wave `m` has no zero up to `R` at the wave number
`κ`. Each wave `1 ≤ l < m` has as many zeros up to `R` at `κ` as at zero energy, none of them at `R`.
All these waves have `R u'(R)/u(R) ≥ 1` at `κ`. Then every wave `l ≥ 1` grows at `R` for all
`0 ≤ k ≤ κ`.

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.of_nodes {L : PhyslibColdAtoms.Scattering.LongTail} {D R κ : ℝ}
  (hc : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hw : 4 * D ≤ R ^ 4) (hκ : 0 < κ)
  (hκR : κ * R ≤ 1) {m : ℕ} (hm : ∀ r ∈ Set.Ioc L.core R, 0 < L.radial m κ r)
  (hg : ∀ (l : ℕ), 1 ≤ l → l ≤ m → L.radial l κ R ^ 2 ≤ L.radial l κ R * (R * L.radialSlope l κ R))
  (hlow :
    ∀ (l : ℕ),
      1 ≤ l →
        l < m →
          L.radial l 0 R ≠ 0 ∧ L.radial l κ R ≠ 0 ∧ (L.nodes l κ R).ncard = (L.nodes l 0 R).ncard)
  (hm1 : 1 ≤ m) : PhyslibColdAtoms.Scattering.SixTail L D R κ
```

Hypotheses:

- `hc : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hw : 4 * D ≤ R ^ 4`
- `hκ : 0 < κ`
- `hκR : κ * R ≤ 1`
- `hm : ∀ r ∈ Set.Ioc L.core R, 0 < L.radial m κ r`
- `hg : ∀ (l : ℕ), 1 ≤ l → l ≤ m → L.radial l κ R ^ 2 ≤ L.radial l κ R * (R * L.radialSlope l κ R)`
- `hlow : ∀ (l : ℕ), 1 ≤ l → l < m → L.radial l 0 R ≠ 0 ∧ L.radial l κ R ≠ 0 ∧ (L.nodes l κ R).ncard = (L.nodes l 0 R).ncard`
- `hm1 : 1 ≤ m`
