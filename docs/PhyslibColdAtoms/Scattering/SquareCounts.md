# `S` from mean counts and four vectors

Module `PhyslibColdAtoms.Scattering.SquareCounts`, source [`PhyslibColdAtoms/Scattering/SquareCounts.lean`](../../../PhyslibColdAtoms/Scattering/SquareCounts.lean).

## Overview

In each trial the correlation of the counts is almost the scalar product of two vectors, one for each atom and its laser phase. When `S` of these vectors is near `2√2` in each trial, so is `S` of the mean counts. This holds for
any distribution of the trials, because near the maximum each correlation has the right sign, so that lost pairs only help.

## Key results

* `mean_chsh_gt` : **`S` of the mean counts** from vectors in each trial.

## Hypotheses

The same distribution of the trials for all settings, and counts that have a mean.

### `PhyslibColdAtoms.Scattering.div_counts_ge`

A correlation of the counts is at least the one for all pairs, when it has the right sign.

```lean
theorem PhyslibColdAtoms.Scattering.div_counts_ge {c m T' : ℝ} (hc : 0 ≤ c) (hcm : c ≤ m) (hm : m ≤ T') :
  c / T' ≤ c / m
```

Hypotheses:

- `hc : 0 ≤ c`
- `hcm : c ≤ m`
- `hm : m ≤ T'`

### `PhyslibColdAtoms.Scattering.mean_chsh_gt`

**`S` of the mean counts.** `N φ₁ φ₂ ω i j` are the counts for the laser phases `φ₁`, `φ₂` in the trial `ω`, at most `T'` in all, and `T'` is close to `T`. `u φ₁ ω` and `v φ₂ ω` are vectors, one for each atom.

```lean
theorem PhyslibColdAtoms.Scattering.mean_chsh_gt.{u_1, u_2} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {Ω : Type u_2} [MeasurableSpace Ω] (ν : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure ν] {N : ℝ → ℝ → Ω → Fin 2 → Fin 2 → ℝ} {T T' «δ» : ℝ}
  (T0 : 0 < T) (δ0 : 0 < «δ») (δ1 : «δ» ≤ 1 / 5) (T1 : 0 < T') (hT : T' ≤ (1 + «δ» / 100) * T)
  (N0 : ∀ (φ₁ φ₂ : ℝ) (ω : Ω) (i j : Fin 2), 0 ≤ N φ₁ φ₂ ω i j)
  (tot : ∀ (φ₁ φ₂ : ℝ) (ω : Ω), N φ₁ φ₂ ω 0 0 + N φ₁ φ₂ ω 0 1 + N φ₁ φ₂ ω 1 0 + N φ₁ φ₂ ω 1 1 ≤ T')
  (meas :
    ∀ (φ₁ φ₂ : ℝ) (i j : Fin 2), MeasureTheory.AEStronglyMeasurable (fun ω => N φ₁ φ₂ ω i j) ν)
  {a₀ a₁ b₀ b₁ : ℝ} {u v : ℝ → Ω → V} (nu : ∀ (φ : ℝ) (ω : Ω), ‖u φ ω‖ ^ 2 ≤ T')
  (nv : ∀ (φ : ℝ) (ω : Ω), ‖v φ ω‖ ^ 2 ≤ T')
  (near :
    ∀ φ₁ ∈ {a₀, a₁},
      ∀ φ₂ ∈ {b₀, b₁},
        ∀ (ω : Ω),
          |PhyslibQuantumMechanics.Bell.corr (N φ₁ φ₂ ω) - inner ℝ (u φ₁ ω) (v φ₂ ω)| ≤
            «δ» / 48 * T)
  (best :
    ∀ (ω : Ω),
      (2 * √2 - 7 / 8 * «δ») * T ≤
        PhyslibColdAtoms.Scattering.vectorCHSH (u a₀ ω) (u a₁ ω) (v b₀ ω) (v b₁ ω)) :
  2 * √2 - «δ» <
    PhyslibColdAtoms.Scattering.countCHSH (fun φ₁ φ₂ i j => ∫ (ω : Ω), N φ₁ φ₂ ω i j ∂ν) a₀ a₁ b₀ b₁
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `T0 : 0 < T`
- `δ0 : 0 < «δ»`
- `δ1 : «δ» ≤ 1 / 5`
- `T1 : 0 < T'`
- `hT : T' ≤ (1 + «δ» / 100) * T`
- `N0 : ∀ (φ₁ φ₂ : ℝ) (ω : Ω) (i j : Fin 2), 0 ≤ N φ₁ φ₂ ω i j`
- `tot : ∀ (φ₁ φ₂ : ℝ) (ω : Ω), N φ₁ φ₂ ω 0 0 + N φ₁ φ₂ ω 0 1 + N φ₁ φ₂ ω 1 0 + N φ₁ φ₂ ω 1 1 ≤ T'`
- `meas : ∀ (φ₁ φ₂ : ℝ) (i j : Fin 2), MeasureTheory.AEStronglyMeasurable (fun ω => N φ₁ φ₂ ω i j) ν`
- `nu : ∀ (φ : ℝ) (ω : Ω), ‖u φ ω‖ ^ 2 ≤ T'`
- `nv : ∀ (φ : ℝ) (ω : Ω), ‖v φ ω‖ ^ 2 ≤ T'`
- `near : ∀ φ₁ ∈ {a₀, a₁}, ∀ φ₂ ∈ {b₀, b₁}, ∀ (ω : Ω), |PhyslibQuantumMechanics.Bell.corr (N φ₁ φ₂ ω) - inner ℝ (u φ₁ ω) (v φ₂ ω)| ≤ «δ» / 48 * T`
- `best : ∀ (ω : Ω), (2 * √2 - 7 / 8 * «δ») * T ≤ PhyslibColdAtoms.Scattering.vectorCHSH (u a₀ ω) (u a₁ ω) (v b₀ ω) (v b₁ ω)`
