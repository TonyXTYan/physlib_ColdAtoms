# The energy of a trapped gas from below

Module `PhyslibColdAtoms.DiluteGas.TrapLower`, source [`PhyslibColdAtoms/DiluteGas/TrapLower.lean`](../../../PhyslibColdAtoms/DiluteGas/TrapLower.lean).

## Overview

`N` atoms are in a trap of the size `L = λN`, so that `Na/L` stays fixed while `N` grows. Let `φ` be the
wave of the condensate, a positive solution of `-Δφ + wφ + 2cφ³ = νφ` with `∫φ² = 1` and `c = 4πa/λ`, all in
units of `ħ²/2m`. This file proves that every wave of the gas has at least the energy

  `(N/L²) (ν - c∫φ⁴ - ε)`

for every `ε > 0`, once `N` is large enough.

## Idea

`trapped_ge` is used with cells of side `ℓ`, `ℓ³ = K L³/N`. A cell then holds about `K φ²` atoms, a large
number, while `ℓ/L → 0`, so that `φ` hardly changes in it. With `k = K φ²` in each cell the pairs give
`2cφ²` at each atom, which cancels the same term in the potential that is left, and `-c∫φ⁴` in all.

## Key results

* `exists_group_bound` : small groups in a large cell.
* `IsCondensate` : the wave of the condensate. `GroundState` proves that there is one.
* `trap_lower` : **the bound above.**
* `trap_lower_far` : the same with half of the kinetic energy, relative to the condensate, of the atoms that are far
  from all others on top.

## References

* E. H. Lieb, R. Seiringer, J. Yngvason, Phys. Rev. A 61, 043602 (2000).

## A. Small groups in a large cell

### `PhyslibColdAtoms.DiluteGas.exists_group_bound`

In a large enough cell, every group of at most `p` atoms has nearly the energy of its pairs. Half of the
kinetic energy is not needed where an atom is farther from all others than a small share `r` of the side.

```lean
theorem PhyslibColdAtoms.DiluteGas.exists_group_bound {S : PhyslibColdAtoms.Scattering.ShortRange}
  (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) (p : ℕ) {θ σ : ℝ} (hθ : 0 < θ) (hσ : 0 < σ) :
  ∃ r > 0,
    r < σ ∧
      ∃ ℓ₀ > 0,
        ∀ ℓ ≥ ℓ₀,
          ∀ (N : ℕ) (A : Finset (Fin N)),
            A.card ≤ p →
              ∀ (Y : (↥A → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ),
                PhyslibColdAtoms.DiluteGas.IsWave S Y →
                  4 * Real.pi * S.scatteringLength / ℓ ^ 3 * (1 - θ) * (↑A.card * (↑A.card - 1)) *
                      ∫ (Z : ↥A → PhyslibColdAtoms.ManyAtoms.Pos 3) in
                        PhyslibColdAtoms.DiluteGas.boxes (↥A) ℓ, ‖Y Z‖ ^ 2 ≤
                    ∫ (Z : ↥A → PhyslibColdAtoms.ManyAtoms.Pos 3) in
                      PhyslibColdAtoms.DiluteGas.boxes (↥A) ℓ,
                      ∑ i, PhyslibColdAtoms.DiluteGas.partDensity S (1 / 2) (r * ℓ) Y i Z
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hθ : 0 < θ`
- `hσ : 0 < σ`

## B. A sum over cells is an integral

### `PhyslibColdAtoms.DiluteGas.sum_cells_le`

A function that is constant on each cell and there below `f` has a smaller integral.

```lean
theorem PhyslibColdAtoms.DiluteGas.sum_cells_le {ℓ : ℝ} (hℓ : 0 < ℓ) {M : ℕ}
  (s₀ : PhyslibColdAtoms.ManyAtoms.Pos 3) {f : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hf : MeasureTheory.Integrable f MeasureTheory.volume)
  (h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ f x) {v : (Fin 3 → Fin M) → ℝ}
  (hv :
    ∀ (z : Fin 3 → Fin M) (x : PhyslibColdAtoms.ManyAtoms.Pos 3),
      x - (PhyslibColdAtoms.DiluteGas.corner ℓ z - s₀) ∈ PhyslibColdAtoms.DiluteGas.cube ℓ →
        v z ≤ f x) :
  ℓ ^ 3 * ∑ z, v z ≤ ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), f x
```

Hypotheses:

- `hℓ : 0 < ℓ`
- `hf : MeasureTheory.Integrable f MeasureTheory.volume`
- `h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ f x`
- `hv : ∀ (z : Fin 3 → Fin M) (x : PhyslibColdAtoms.ManyAtoms.Pos 3), x - (PhyslibColdAtoms.DiluteGas.corner ℓ z - s₀) ∈ PhyslibColdAtoms.DiluteGas.cube ℓ → v z ≤ f x`

## C. The condensate

### `PhyslibColdAtoms.DiluteGas.IsCondensate`

`φ` is the wave of a condensate in the potential `w`, with the coupling `c`, in units of `ħ²/2m`:
a positive solution of `-Δφ + wφ + 2cφ³ = νφ` with `∫φ² = 1` that vanishes at infinity.

```lean
structure PhyslibColdAtoms.DiluteGas.IsCondensate (w : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ) (c ν : ℝ)
  (φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ) : Prop
```

Definition:

```lean
structure IsCondensate (w : Pos 3 → ℝ) (c ν : ℝ) (φ : Pos 3 → ℝ) : Prop where
  smooth : ContDiff ℝ 2 φ
  potential : Continuous w
  pos : ∀ x, 0 < φ x
  eqn : ∀ x, -lapR φ x + w x * φ x + 2 * c * φ x ^ 3 = ν * φ x
  norm : ∫ x, φ x ^ 2 = 1
  decay : Tendsto φ (cocompact (Pos 3)) (𝓝 0)
```

### `PhyslibColdAtoms.DiluteGas.IsCondensate.eqn_div`

```lean
theorem PhyslibColdAtoms.DiluteGas.IsCondensate.eqn_div {w : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} {c ν : ℝ}
  {φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} (h : PhyslibColdAtoms.DiluteGas.IsCondensate w c ν φ)
  (x : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  w x - PhyslibColdAtoms.DiluteGas.lapR φ x / φ x = ν - 2 * c * φ x ^ 2
```

Hypotheses:

- `h : PhyslibColdAtoms.DiluteGas.IsCondensate w c ν φ`

### `PhyslibColdAtoms.DiluteGas.IsCondensate.exists_bound`

```lean
theorem PhyslibColdAtoms.DiluteGas.IsCondensate.exists_bound {w : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  {c ν : ℝ} {φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (h : PhyslibColdAtoms.DiluteGas.IsCondensate w c ν φ) :
  ∃ B, 0 < B ∧ ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x ≤ B
```

Hypotheses:

- `h : PhyslibColdAtoms.DiluteGas.IsCondensate w c ν φ`

### `PhyslibColdAtoms.DiluteGas.IsCondensate.integrable_sq`

```lean
theorem PhyslibColdAtoms.DiluteGas.IsCondensate.integrable_sq {w : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  {c ν : ℝ} {φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (h : PhyslibColdAtoms.DiluteGas.IsCondensate w c ν φ) :
  MeasureTheory.Integrable (fun x => φ x ^ 2) MeasureTheory.volume
```

Hypotheses:

- `h : PhyslibColdAtoms.DiluteGas.IsCondensate w c ν φ`

### `PhyslibColdAtoms.DiluteGas.IsCondensate.integrable_four`

```lean
theorem PhyslibColdAtoms.DiluteGas.IsCondensate.integrable_four {w : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  {c ν : ℝ} {φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (h : PhyslibColdAtoms.DiluteGas.IsCondensate w c ν φ) :
  MeasureTheory.Integrable (fun x => φ x ^ 4) MeasureTheory.volume
```

Hypotheses:

- `h : PhyslibColdAtoms.DiluteGas.IsCondensate w c ν φ`

### `PhyslibColdAtoms.DiluteGas.IsCondensate.exists_modulus`

`φ²` is uniformly continuous.

```lean
theorem PhyslibColdAtoms.DiluteGas.IsCondensate.exists_modulus {w : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  {c ν : ℝ} {φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (h : PhyslibColdAtoms.DiluteGas.IsCondensate w c ν φ) {ω : ℝ} (hω : 0 < ω) :
  ∃ ρ > 0, ∀ (x y : PhyslibColdAtoms.ManyAtoms.Pos 3), ‖x - y‖ ≤ ρ → |φ x ^ 2 - φ y ^ 2| ≤ ω
```

Hypotheses:

- `h : PhyslibColdAtoms.DiluteGas.IsCondensate w c ν φ`
- `hω : 0 < ω`

### `PhyslibColdAtoms.DiluteGas.fderiv_stretch`

The derivative of a stretched function.

```lean
theorem PhyslibColdAtoms.DiluteGas.fderiv_stretch {g : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hg : Differentiable ℝ g) (k r : ℝ) (x v : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  (fderiv ℝ (fun y => k * g (r • y)) x) v = k * r * (fderiv ℝ g (r • x)) v
```

Hypotheses:

- `hg : Differentiable ℝ g`

### `PhyslibColdAtoms.DiluteGas.lapR_stretch`

`ΔΦ` of a stretched function.

```lean
theorem PhyslibColdAtoms.DiluteGas.lapR_stretch {φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hφ : ContDiff ℝ 2 φ) (k r : ℝ) (x : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.DiluteGas.lapR (fun y => k * φ (r • y)) x =
    r ^ 2 * (k * PhyslibColdAtoms.DiluteGas.lapR φ (r • x))
```

Hypotheses:

- `hφ : ContDiff ℝ 2 φ`

### `PhyslibColdAtoms.DiluteGas.IsCondensate.eqn_stretch`

The equation of the condensate, for the trap that is stretched by the factor `L`.

```lean
theorem PhyslibColdAtoms.DiluteGas.IsCondensate.eqn_stretch {w : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  {c ν : ℝ} {φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (h : PhyslibColdAtoms.DiluteGas.IsCondensate w c ν φ) {k : ℝ} (hk : k ≠ 0) (r : ℝ)
  (x : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  r ^ 2 * w (r • x) - PhyslibColdAtoms.DiluteGas.lapR (fun y => k * φ (r • y)) x / (k * φ (r • x)) =
    r ^ 2 * (ν - 2 * c * φ (r • x) ^ 2)
```

Hypotheses:

- `h : PhyslibColdAtoms.DiluteGas.IsCondensate w c ν φ`
- `hk : k ≠ 0`

### `PhyslibColdAtoms.DiluteGas.integral_stretch`

The integral of a stretched function.

```lean
theorem PhyslibColdAtoms.DiluteGas.integral_stretch (g : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ) {L : ℝ}
  (hL : 0 < L) :
  ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), g (L⁻¹ • x) =
    L ^ 3 * ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), g x
```

Hypotheses:

- `hL : 0 < L`

## D. The bound from below

### `PhyslibColdAtoms.DiluteGas.ratio_pow_ge`

The weights in a cell with a density well above its variation.

```lean
theorem PhyslibColdAtoms.DiluteGas.ratio_pow_ge {t ω g : ℝ} {p : ℕ} (ht : 0 < t) (ht1 : t ≤ 1) (hp : 1 ≤ p)
  (hω : 0 < ω) (hω2 : 2 * ω * ↑p = t ^ 2) (hg : t ≤ g - ω) : 1 - t ≤ ((g - ω) / (g + ω)) ^ p
```

Hypotheses:

- `ht : 0 < t`
- `ht1 : t ≤ 1`
- `hp : 1 ≤ p`
- `hω : 0 < ω`
- `hω2 : 2 * ω * ↑p = t ^ 2`
- `hg : t ≤ g - ω`

### `PhyslibColdAtoms.DiluteGas.cell_potential_ge`

The potential that is left and the pairs, in a cell with a density `f` near `g`.

```lean
theorem PhyslibColdAtoms.DiluteGas.cell_potential_ge {t ω g f c ν G : ℝ} (ht : 0 < t) (ht1 : t ≤ 1 / 2)
  (hω : 0 < ω) (hc : 0 ≤ c) (hg : g ≤ G) (hf : f ≤ g + ω) (hgt : t ≤ g - ω) :
  ν - (4 * c * (t * G + ω) + 2 * c * (t + 2 * ω) + c * t) ≤
    ν - 2 * c * f + t * c * (1 - t) * (1 - t) * (2 * (1 / t * (g - ω)) - 1)
```

Hypotheses:

- `ht : 0 < t`
- `ht1 : t ≤ 1 / 2`
- `hω : 0 < ω`
- `hc : 0 ≤ c`
- `hg : g ≤ G`
- `hf : f ≤ g + ω`
- `hgt : t ≤ g - ω`

### `PhyslibColdAtoms.DiluteGas.cell_potential_ge'`

The same in a cell with a low density.

```lean
theorem PhyslibColdAtoms.DiluteGas.cell_potential_ge' {t ω g f c ν G : ℝ} (ht : 0 < t) (ht1 : t ≤ 1 / 2)
  (hω : 0 < ω) (hc : 0 ≤ c) (hG : 0 ≤ G) (hf : f ≤ g + ω) (hgt : g - ω < t) :
  ν - (4 * c * (t * G + ω) + 2 * c * (t + 2 * ω) + c * t) ≤
    ν - 2 * c * f + t * c * (1 - t) * (1 - t) * (2 * 0 - 1)
```

Hypotheses:

- `ht : 0 < t`
- `ht1 : t ≤ 1 / 2`
- `hω : 0 < ω`
- `hc : 0 ≤ c`
- `hG : 0 ≤ G`
- `hf : f ≤ g + ω`
- `hgt : g - ω < t`

### `PhyslibColdAtoms.DiluteGas.trap_lower_step`

The bound for cells of side `ℓ` with `t ℓ³ = L³/N`, before the limit.

```lean
theorem PhyslibColdAtoms.DiluteGas.trap_lower_step {S : PhyslibColdAtoms.Scattering.ShortRange}
  (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) {c : ℝ} (hc0 : 0 ≤ c)
  {w φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} {ν : ℝ}
  (h : PhyslibColdAtoms.DiluteGas.IsCondensate w c ν φ) {t ω B ℓ L R : ℝ} (ht0 : 0 < t)
  (ht2 : t ≤ 1 / 2) (hω0 : 0 < ω) (hφB2 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x ^ 2 ≤ B ^ 2)
  {p N : ℕ} (hp : 0 < p) (hωp : 2 * ω * ↑p = t ^ 2) (hpB : 2 * (1 / t * B ^ 2) ≤ ↑p) (hL0 : 0 < L)
  (hℓ0 : 0 < ℓ) (hℓN : t * ℓ ^ 3 * ↑N = L ^ 3)
  (hβ1 : 4 * Real.pi * S.scatteringLength / ℓ ^ 3 = t * c * L⁻¹ ^ 2)
  (hmod : ∀ (x y : PhyslibColdAtoms.ManyAtoms.Pos 3), ‖x - y‖ ≤ L⁻¹ * ℓ → |φ x ^ 2 - φ y ^ 2| ≤ ω)
  (hgroup :
    ∀ (A : Finset (Fin N)),
      A.card ≤ p →
        ∀ (Y : (↥A → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ),
          PhyslibColdAtoms.DiluteGas.IsWave S Y →
            4 * Real.pi * S.scatteringLength / ℓ ^ 3 * (1 - t) * (↑A.card * (↑A.card - 1)) *
                ∫ (Z : ↥A → PhyslibColdAtoms.ManyAtoms.Pos 3) in
                  PhyslibColdAtoms.DiluteGas.boxes (↥A) ℓ, ‖Y Z‖ ^ 2 ≤
              ∫ (Z : ↥A → PhyslibColdAtoms.ManyAtoms.Pos 3) in
                PhyslibColdAtoms.DiluteGas.boxes (↥A) ℓ,
                ∑ i, PhyslibColdAtoms.DiluteGas.partDensity S (1 / 2) R Y i Z)
  {Ψ : (Fin N → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ} (hΨ : PhyslibColdAtoms.DiluteGas.IsWave S Ψ)
  (hcs : HasCompactSupport Ψ) :
  (↑N *
          ((ν - c * ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x ^ 4) -
            (4 * c * (t * B ^ 2 + ω) + 2 * c * (t + 2 * ω) + c * t)) *
        ∫ (X : Fin N → PhyslibColdAtoms.ManyAtoms.Pos 3), ‖Ψ X‖ ^ 2) +
      L ^ 2 *
        (1 / 2 *
          ∫ (X : Fin N → PhyslibColdAtoms.ManyAtoms.Pos 3),
            PhyslibColdAtoms.DiluteGas.allIn (fun x => φ (L⁻¹ • x)) X ^ 2 *
              PhyslibColdAtoms.DiluteGas.farDensity R
                (PhyslibColdAtoms.DiluteGas.quot (fun x => φ (L⁻¹ • x)) Ψ) X) ≤
    L ^ 2 *
      ∫ (X : Fin N → PhyslibColdAtoms.ManyAtoms.Pos 3),
        ∑ i, (PhyslibColdAtoms.DiluteGas.atomDensity S Ψ i X + L⁻¹ ^ 2 * w (L⁻¹ • X i) * ‖Ψ X‖ ^ 2)
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hc0 : 0 ≤ c`
- `h : PhyslibColdAtoms.DiluteGas.IsCondensate w c ν φ`
- `ht0 : 0 < t`
- `ht2 : t ≤ 1 / 2`
- `hω0 : 0 < ω`
- `hφB2 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x ^ 2 ≤ B ^ 2`
- `hp : 0 < p`
- `hωp : 2 * ω * ↑p = t ^ 2`
- `hpB : 2 * (1 / t * B ^ 2) ≤ ↑p`
- `hL0 : 0 < L`
- `hℓ0 : 0 < ℓ`
- `hℓN : t * ℓ ^ 3 * ↑N = L ^ 3`
- `hβ1 : 4 * Real.pi * S.scatteringLength / ℓ ^ 3 = t * c * L⁻¹ ^ 2`
- `hmod : ∀ (x y : PhyslibColdAtoms.ManyAtoms.Pos 3), ‖x - y‖ ≤ L⁻¹ * ℓ → |φ x ^ 2 - φ y ^ 2| ≤ ω`
- `hgroup : ∀ (A : Finset (Fin N)), A.card ≤ p → ∀ (Y : (↥A → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ), PhyslibColdAtoms.DiluteGas.IsWave S Y → 4 * Real.pi * S.scatteringLength / ℓ ^ 3 * (1 - t) * (↑A.card * (↑A.card - 1)) * ∫ (Z : ↥A → PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.boxes (↥A) ℓ, ‖Y Z‖ ^ 2 ≤ ∫ (Z : ↥A → PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.boxes (↥A) ℓ, ∑ i, PhyslibColdAtoms.DiluteGas.partDensity S (1 / 2) R Y i Z`
- `hΨ : PhyslibColdAtoms.DiluteGas.IsWave S Ψ`
- `hcs : HasCompactSupport Ψ`

### `PhyslibColdAtoms.DiluteGas.balls_le`

The balls about all atoms with a radius that is a small share of the side of a cell fill a small part
of the trap.

```lean
theorem PhyslibColdAtoms.DiluteGas.balls_le {r η t N lam ℓ : ℝ} (h0 : 0 < r) (h1 : r < 1) (h2 : r < η * t)
  (ht : 0 < t) (hN : 0 ≤ N) (hlam : 0 ≤ lam) (hℓ : ℓ ^ 3 = 1 / t * lam ^ 3 * N ^ 2) :
  N * (r * ℓ) ^ 3 ≤ η * (lam * N) ^ 3
```

Hypotheses:

- `h0 : 0 < r`
- `h1 : r < 1`
- `h2 : r < η * t`
- `ht : 0 < t`
- `hN : 0 ≤ N`
- `hlam : 0 ≤ lam`
- `hℓ : ℓ ^ 3 = 1 / t * lam ^ 3 * N ^ 2`

### `PhyslibColdAtoms.DiluteGas.trap_lower_far`

**The energy of a trapped gas from below, and what is left over.** Half of the kinetic energy that the
atoms have, relative to the condensate, when they are farther than `R` from all others comes on top of the
bound. The balls of radius `R` about all atoms fill as small a part `η` of the trap as one likes. The trap has the size `L = λN`, so that `Na/L = a/λ` is fixed.
Then every wave of the gas has at least the energy `N (ν - c∫φ⁴ - ε)`, in units of `ħ²/2mL²`, once there are
enough atoms.

```lean
theorem PhyslibColdAtoms.DiluteGas.trap_lower_far {S : PhyslibColdAtoms.Scattering.ShortRange}
  (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) {lam : ℝ} (hlam : 0 < lam)
  {w φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} {ν : ℝ}
  (h : PhyslibColdAtoms.DiluteGas.IsCondensate w (4 * Real.pi * S.scatteringLength / lam) ν φ)
  {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
  ∃ N₀,
    ∀ N ≥ N₀,
      ∃ R > 0,
        ↑N * R ^ 3 ≤ η * (lam * ↑N) ^ 3 ∧
          ∀ (Ψ : (Fin N → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ),
            PhyslibColdAtoms.DiluteGas.IsWave S Ψ →
              HasCompactSupport Ψ →
                (↑N *
                        ((ν -
                            4 * Real.pi * S.scatteringLength / lam *
                              ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x ^ 4) -
                          ε) *
                      ∫ (X : Fin N → PhyslibColdAtoms.ManyAtoms.Pos 3), ‖Ψ X‖ ^ 2) +
                    (lam * ↑N) ^ 2 *
                      (1 / 2 *
                        ∫ (X : Fin N → PhyslibColdAtoms.ManyAtoms.Pos 3),
                          PhyslibColdAtoms.DiluteGas.allIn (fun x => φ ((lam * ↑N)⁻¹ • x)) X ^ 2 *
                            PhyslibColdAtoms.DiluteGas.farDensity R
                              (PhyslibColdAtoms.DiluteGas.quot (fun x => φ ((lam * ↑N)⁻¹ • x)) Ψ)
                              X) ≤
                  (lam * ↑N) ^ 2 *
                    ∫ (X : Fin N → PhyslibColdAtoms.ManyAtoms.Pos 3),
                      ∑ i,
                        (PhyslibColdAtoms.DiluteGas.atomDensity S Ψ i X +
                          (lam * ↑N)⁻¹ ^ 2 * w ((lam * ↑N)⁻¹ • X i) * ‖Ψ X‖ ^ 2)
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hlam : 0 < lam`
- `h : PhyslibColdAtoms.DiluteGas.IsCondensate w (4 * Real.pi * S.scatteringLength / lam) ν φ`
- `hε : 0 < ε`
- `hη : 0 < η`

### `PhyslibColdAtoms.DiluteGas.trap_lower`

**The energy of a trapped gas from below.** The trap has the size `L = λN`, so that `Na/L = a/λ` is fixed.
Then every wave of the gas has at least the energy `N (ν - c∫φ⁴ - ε)`, in units of `ħ²/2mL²`, once there are
enough atoms.

```lean
theorem PhyslibColdAtoms.DiluteGas.trap_lower {S : PhyslibColdAtoms.Scattering.ShortRange}
  (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) {lam : ℝ} (hlam : 0 < lam)
  {w φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} {ν : ℝ}
  (h : PhyslibColdAtoms.DiluteGas.IsCondensate w (4 * Real.pi * S.scatteringLength / lam) ν φ)
  {ε : ℝ} (hε : 0 < ε) :
  ∃ N₀,
    ∀ N ≥ N₀,
      ∀ (Ψ : (Fin N → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ),
        PhyslibColdAtoms.DiluteGas.IsWave S Ψ →
          HasCompactSupport Ψ →
            ↑N *
                  ((ν -
                      4 * Real.pi * S.scatteringLength / lam *
                        ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x ^ 4) -
                    ε) *
                ∫ (X : Fin N → PhyslibColdAtoms.ManyAtoms.Pos 3), ‖Ψ X‖ ^ 2 ≤
              (lam * ↑N) ^ 2 *
                ∫ (X : Fin N → PhyslibColdAtoms.ManyAtoms.Pos 3),
                  ∑ i,
                    (PhyslibColdAtoms.DiluteGas.atomDensity S Ψ i X +
                      (lam * ↑N)⁻¹ ^ 2 * w ((lam * ↑N)⁻¹ • X i) * ‖Ψ X‖ ^ 2)
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hlam : 0 < lam`
- `h : PhyslibColdAtoms.DiluteGas.IsCondensate w (4 * Real.pi * S.scatteringLength / lam) ν φ`
- `hε : 0 < ε`
