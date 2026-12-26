# Couplings between states with very different energies do little

Module `PhyslibColdAtoms.Scattering.FarCouplings`, source [`PhyslibColdAtoms/Scattering/FarCouplings.lean`](../../../PhyslibColdAtoms/Scattering/FarCouplings.lean).

## Overview

A light wave `cos(ωs)` has a part that turns with the atom and a part that turns against it, at about `2ω`. In the frame of the first part the second one couples states whose energies are `2ω` apart. This file bounds what such a coupling does, whatever
else goes on: a part of the order `b/G` of the amplitude at the ends, and of the order `b²/G` per time in between, for couplings `b` over an energy gap `G`.

## Key results

* `sway` : the small fast motion that the couplings add.
* `far_couplings` : **the amplitudes with and without these couplings differ by at most `farOff`**.

## Hypotheses

A finite number of states, and bounded couplings that change in time with a bounded slope.

### `PhyslibColdAtoms.Scattering.farOff`

**How much couplings `b` over a gap `G` do in the time `T`**, as a part of the amplitude. `b'` bounds the slope of the couplings, and `a` how fast everything else changes the state.

```lean
def PhyslibColdAtoms.Scattering.farOff (a b b' G T : ℝ) : ℝ
```

Definition:

```lean
noncomputable def farOff (a b b' G T : ℝ) : ℝ := (2 * b + T * ((2 * a + b) * b + b')) / G
```

### `PhyslibColdAtoms.Scattering.farOff_nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.farOff_nonneg {a b b' G T : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (b0' : 0 ≤ b')
  (hG : 0 < G) (T0 : 0 ≤ T) : 0 ≤ PhyslibColdAtoms.Scattering.farOff a b b' G T
```

Hypotheses:

- `a0 : 0 ≤ a`
- `b0 : 0 ≤ b`
- `b0' : 0 ≤ b'`
- `hG : 0 < G`
- `T0 : 0 ≤ T`

### `PhyslibColdAtoms.Scattering.phased`

The couplings with the free phases of the states.

```lean
def PhyslibColdAtoms.Scattering.phased.{u_1} {ι : Type u_1} (E : ι → ℝ) (c : ι → ι → ℂ) (s : ℝ)
  (i j : ι) : ℂ
```

Definition:

```lean
noncomputable def phased (E : ι → ℝ) (c : ι → ι → ℂ) (s : ℝ) (i j : ι) : ℂ := c i j * ph (s * (E i - E j))
```

### `PhyslibColdAtoms.Scattering.sway`

**The small fast motion** that couplings between states with different energies add to the amplitudes `y`.

```lean
def PhyslibColdAtoms.Scattering.sway.{u_1} {ι : Type u_1} [Fintype ι] (E : ι → ℝ) (c : ι → ι → ℂ)
  (s : ℝ) (y : ι → ℂ) (i : ι) : ℂ
```

Definition:

```lean
noncomputable def sway (E : ι → ℝ) (c : ι → ι → ℂ) (s : ℝ) (y : ι → ℂ) (i : ι) : ℂ := -∑ j, c i j * ((E i - E j)⁻¹ : ℝ) * ph (s * (E i - E j)) * y j
```

### `PhyslibColdAtoms.Scattering.norm_sway_le`

```lean
theorem PhyslibColdAtoms.Scattering.norm_sway_le.{u_1} {ι : Type u_1} [Fintype ι] {E : ι → ℝ}
  {c : ι → ι → ℂ} {b G : ℝ} (h : PhyslibColdAtoms.Scattering.Band c b) (hG : 0 < G)
  (gap : ∀ (i j : ι), c i j ≠ 0 → G ≤ |E i - E j|) (s : ℝ) (y : ι → ℂ) :
  ‖PhyslibColdAtoms.Scattering.vec (PhyslibColdAtoms.Scattering.sway E c s y)‖ ≤
    b / G * ‖PhyslibColdAtoms.Scattering.vec y‖
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Band c b`
- `hG : 0 < G`
- `gap : ∀ (i j : ι), c i j ≠ 0 → G ≤ |E i - E j|`

### `PhyslibColdAtoms.Scattering.hasDerivWithinAt_sway`

The slope of this motion in time: the couplings themselves, and a small rest.

```lean
theorem PhyslibColdAtoms.Scattering.hasDerivWithinAt_sway.{u_1} {ι : Type u_1} [Fintype ι] {E : ι → ℝ}
  {c c' : ℝ → ι → ι → ℂ} {y : ℝ → ι → ℂ} {y' : ι → ℂ} {s : ℝ}
  (dc : ∀ (i j : ι), HasDerivAt (fun s => c s i j) (c' s i j) s)
  (gap : ∀ (i j : ι), c s i j ≠ 0 → E i ≠ E j) (dy : HasDerivWithinAt y y' (Set.Ici s) s) :
  HasDerivWithinAt (fun s => PhyslibColdAtoms.Scattering.sway E (c s) s (y s))
    (PhyslibColdAtoms.Scattering.through (PhyslibColdAtoms.Scattering.phased E (c s) s) (y s) +
      (PhyslibColdAtoms.Scattering.sway E (c' s) s (y s) +
        PhyslibColdAtoms.Scattering.sway E (c s) s y'))
    (Set.Ici s) s
```

Hypotheses:

- `dc : ∀ (i j : ι), HasDerivAt (fun s => c s i j) (c' s i j) s`
- `gap : ∀ (i j : ι), c s i j ≠ 0 → E i ≠ E j`
- `dy : HasDerivWithinAt y y' (Set.Ici s) s`

### `PhyslibColdAtoms.Scattering.far_couplings`

**Couplings between states with very different energies do little.** `g` solves an equation of motion with the couplings `K`, and `f` the one with the further couplings `c` between states whose energies differ by at least `G`. Both start alike. Then they stay
together up to `farOff`.

```lean
theorem PhyslibColdAtoms.Scattering.far_couplings.{u_1} {ι : Type u_1} [Fintype ι] {E : ι → ℝ}
  {c c' K : ℝ → ι → ι → ℂ} {a b b' G s₀ s₁ : ℝ} (hs : s₀ ≤ s₁) (hG : 0 < G) (b0 : 0 ≤ b)
  (b0' : 0 ≤ b') (a0 : 0 ≤ a) (dc : ∀ (s : ℝ) (i j : ι), HasDerivAt (fun s => c s i j) (c' s i j) s)
  (band : ∀ s ∈ Set.Icc s₀ s₁, PhyslibColdAtoms.Scattering.Band (c s) b)
  (band' : ∀ s ∈ Set.Icc s₀ s₁, PhyslibColdAtoms.Scattering.Band (c' s) b')
  (gap : ∀ (s : ℝ) (i j : ι), c s i j ≠ 0 → G ≤ |E i - E j|)
  (gap' : ∀ (s : ℝ) (i j : ι), c' s i j ≠ 0 → G ≤ |E i - E j|)
  (sc : ∀ (s : ℝ) (i j : ι), (starRingEnd ℂ) (c s i j) = c s j i)
  (sK : ∀ (s : ℝ) (i j : ι), (starRingEnd ℂ) (K s i j) = K s j i)
  (hK :
    ∀ s ∈ Set.Ico s₀ s₁,
      ∀ (x : ι → ℂ),
        ‖PhyslibColdAtoms.Scattering.vec (PhyslibColdAtoms.Scattering.through (K s) x)‖ ≤
          a * ‖PhyslibColdAtoms.Scattering.vec x‖)
  {f g : ℝ → ι → ℂ} (cf : ContinuousOn f (Set.Icc s₀ s₁)) (cg : ContinuousOn g (Set.Icc s₀ s₁))
  (df :
    ∀ s ∈ Set.Ico s₀ s₁,
      HasDerivWithinAt f
        (PhyslibColdAtoms.Scattering.through (K s) (f s) +
          PhyslibColdAtoms.Scattering.through (PhyslibColdAtoms.Scattering.phased E (c s) s) (f s))
        (Set.Ici s) s)
  (dg :
    ∀ s ∈ Set.Ico s₀ s₁,
      HasDerivWithinAt g (PhyslibColdAtoms.Scattering.through (K s) (g s)) (Set.Ici s) s)
  (start : f s₀ = g s₀) (small : ∀ s ∈ Set.Icc s₀ s₁, ‖PhyslibColdAtoms.Scattering.vec (g s)‖ ≤ 1) :
  ‖PhyslibColdAtoms.Scattering.vec (f s₁) - PhyslibColdAtoms.Scattering.vec (g s₁)‖ ≤
    PhyslibColdAtoms.Scattering.farOff a b b' G (s₁ - s₀)
```

Hypotheses:

- `hs : s₀ ≤ s₁`
- `hG : 0 < G`
- `b0 : 0 ≤ b`
- `b0' : 0 ≤ b'`
- `a0 : 0 ≤ a`
- `dc : ∀ (s : ℝ) (i j : ι), HasDerivAt (fun s => c s i j) (c' s i j) s`
- `band : ∀ s ∈ Set.Icc s₀ s₁, PhyslibColdAtoms.Scattering.Band (c s) b`
- `band' : ∀ s ∈ Set.Icc s₀ s₁, PhyslibColdAtoms.Scattering.Band (c' s) b'`
- `gap : ∀ (s : ℝ) (i j : ι), c s i j ≠ 0 → G ≤ |E i - E j|`
- `gap' : ∀ (s : ℝ) (i j : ι), c' s i j ≠ 0 → G ≤ |E i - E j|`
- `sc : ∀ (s : ℝ) (i j : ι), (starRingEnd ℂ) (c s i j) = c s j i`
- `sK : ∀ (s : ℝ) (i j : ι), (starRingEnd ℂ) (K s i j) = K s j i`
- `hK : ∀ s ∈ Set.Ico s₀ s₁, ∀ (x : ι → ℂ), ‖PhyslibColdAtoms.Scattering.vec (PhyslibColdAtoms.Scattering.through (K s) x)‖ ≤ a * ‖PhyslibColdAtoms.Scattering.vec x‖`
- `cf : ContinuousOn f (Set.Icc s₀ s₁)`
- `cg : ContinuousOn g (Set.Icc s₀ s₁)`
- `df : ∀ s ∈ Set.Ico s₀ s₁, HasDerivWithinAt f (PhyslibColdAtoms.Scattering.through (K s) (f s) + PhyslibColdAtoms.Scattering.through (PhyslibColdAtoms.Scattering.phased E (c s) s) (f s)) (Set.Ici s) s`
- `dg : ∀ s ∈ Set.Ico s₀ s₁, HasDerivWithinAt g (PhyslibColdAtoms.Scattering.through (K s) (g s)) (Set.Ici s) s`
- `start : f s₀ = g s₀`
- `small : ∀ s ∈ Set.Icc s₀ s₁, ‖PhyslibColdAtoms.Scattering.vec (g s)‖ ≤ 1`
