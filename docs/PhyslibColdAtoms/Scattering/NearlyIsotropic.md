# Amplitudes that are nearly the same in every direction

Module `PhyslibColdAtoms.Scattering.NearlyIsotropic`, source [`PhyslibColdAtoms/Scattering/NearlyIsotropic.lean`](../../../PhyslibColdAtoms/Scattering/NearlyIsotropic.lean).

## Overview

At low energy the amplitude of two atoms is nearly a constant `f₀`. This file says what that gives,
whatever the potential: the contrast and the CHSH value of two directions on the collision halo from
`|f(n) - f₀| ≤ ε`, and the low-energy cross-sections from a third-order error beyond the s-wave and
the p-wave. `HigherWaves` and `TailAllWaves` supply these errors.

## Key results

* `visibility_ge_of_close`, `chsh_ge_of_close` : `𝒱 ≥ 1 - 2ε²/(|f₀| - ε)²` and `S = 2√2 𝒱`.
* `tendsto_chsh` : if the amplitude tends to the same number `≠ 0` in both directions, `S → 2√2`.
* `tendsto_crossSections_of_close` : `4πa²`, `8πa²` and `24πV²k⁴` for different atoms, identical
  bosons and identical fermions.

## Hypotheses

The finite-energy CHSH bound requires `ε < |f₀|` so the selected amplitudes are nonzero.
The formula compares any two directions. A Bell test uses two distinct momentum modes, ideal
local splitters and correlations conditioned on the selected coincidences.

### `PhyslibColdAtoms.Scattering.abs_inner_direction_le`

```lean
theorem PhyslibColdAtoms.Scattering.abs_inner_direction_le {e : PhyslibColdAtoms.Scattering.Space3}
  (he : ‖e‖ = 1) (n : ↑PhyslibColdAtoms.Scattering.Direction) : |inner ℝ (↑n) e| ≤ 1
```

Hypotheses:

- `he : ‖e‖ = 1`

### `PhyslibColdAtoms.Scattering.norm_pScattering_le`

```lean
theorem PhyslibColdAtoms.Scattering.norm_pScattering_le {e : PhyslibColdAtoms.Scattering.Space3}
  (he : ‖e‖ = 1) (f : ℂ) (n : ↑PhyslibColdAtoms.Scattering.Direction) :
  ‖PhyslibColdAtoms.Scattering.pScattering e f n‖ ≤ 3 * ‖f‖
```

Hypotheses:

- `he : ‖e‖ = 1`

## A. Two directions on the halo

### `PhyslibColdAtoms.Scattering.directionCHSH`

The CHSH value of the pairs in the directions `n` and `n'` (and their opposites) for the
amplitude `F`, for the laser phases that suit it.

```lean
def PhyslibColdAtoms.Scattering.directionCHSH (F : ↑PhyslibColdAtoms.Scattering.Direction → ℂ)
  (n n' : ↑PhyslibColdAtoms.Scattering.Direction) : ℝ
```

Definition:

```lean
noncomputable def directionCHSH (F : Direction → ℂ) (n n' : Direction) : ℝ :=
  bellS (fun φA φB => packetCorr (Measure.dirac ()) (fun _ => splitter φA) (fun _ => splitter φB)
      (fun _ => F n) fun _ => F n')
    (branchPhase (Measure.dirac ()) (fun _ => F n) fun _ => F n')
    (branchPhase (Measure.dirac ()) (fun _ => F n) (fun _ => F n') + Real.pi / 2)
    (3 * Real.pi / 4) (5 * Real.pi / 4)
```

### `PhyslibColdAtoms.Scattering.norm_pos_of_close`

```lean
theorem PhyslibColdAtoms.Scattering.norm_pos_of_close {F : ↑PhyslibColdAtoms.Scattering.Direction → ℂ}
  {f₀ : ℂ} {ε : ℝ} (hF : ∀ (n : ↑PhyslibColdAtoms.Scattering.Direction), ‖F n - f₀‖ ≤ ε)
  (hf : ε < ‖f₀‖) (n : ↑PhyslibColdAtoms.Scattering.Direction) : ‖f₀‖ - ε ≤ ‖F n‖ ∧ 0 < ‖F n‖
```

Hypotheses:

- `hF : ∀ (n : ↑PhyslibColdAtoms.Scattering.Direction), ‖F n - f₀‖ ≤ ε`
- `hf : ε < ‖f₀‖`

### `PhyslibColdAtoms.Scattering.branchWeight_pos_of_close`

```lean
theorem PhyslibColdAtoms.Scattering.branchWeight_pos_of_close
  {F : ↑PhyslibColdAtoms.Scattering.Direction → ℂ} {f₀ : ℂ} {ε : ℝ}
  (hF : ∀ (n : ↑PhyslibColdAtoms.Scattering.Direction), ‖F n - f₀‖ ≤ ε) (hf : ε < ‖f₀‖)
  (n n' : ↑PhyslibColdAtoms.Scattering.Direction) :
  0 <
    PhyslibColdAtoms.Scattering.branchWeight (MeasureTheory.Measure.dirac ()) (fun x => F n)
      fun x => F n'
```

Hypotheses:

- `hF : ∀ (n : ↑PhyslibColdAtoms.Scattering.Direction), ‖F n - f₀‖ ≤ ε`
- `hf : ε < ‖f₀‖`

### `PhyslibColdAtoms.Scattering.visibility_ge_of_close`

**The contrast of two directions on the halo**: at least `1 - 2ε²/(|f₀| - ε)²`.

```lean
theorem PhyslibColdAtoms.Scattering.visibility_ge_of_close {F : ↑PhyslibColdAtoms.Scattering.Direction → ℂ}
  {f₀ : ℂ} {ε : ℝ} (hF : ∀ (n : ↑PhyslibColdAtoms.Scattering.Direction), ‖F n - f₀‖ ≤ ε)
  (hf : ε < ‖f₀‖) (n n' : ↑PhyslibColdAtoms.Scattering.Direction) :
  1 - 2 * ε ^ 2 / (‖f₀‖ - ε) ^ 2 ≤
    PhyslibColdAtoms.Scattering.visibility (MeasureTheory.Measure.dirac ()) (fun x => F n) fun x =>
      F n'
```

Hypotheses:

- `hF : ∀ (n : ↑PhyslibColdAtoms.Scattering.Direction), ‖F n - f₀‖ ≤ ε`
- `hf : ε < ‖f₀‖`

### `PhyslibColdAtoms.Scattering.chsh_ge_of_close`

**The Bell test on the halo**: `S ≥ 2√2 (1 - 2ε²/(|f₀| - ε)²)` for any two directions.

```lean
theorem PhyslibColdAtoms.Scattering.chsh_ge_of_close {F : ↑PhyslibColdAtoms.Scattering.Direction → ℂ}
  {f₀ : ℂ} {ε : ℝ} (hF : ∀ (n : ↑PhyslibColdAtoms.Scattering.Direction), ‖F n - f₀‖ ≤ ε)
  (hf : ε < ‖f₀‖) (n n' : ↑PhyslibColdAtoms.Scattering.Direction) :
  2 * √2 * (1 - 2 * ε ^ 2 / (‖f₀‖ - ε) ^ 2) ≤ PhyslibColdAtoms.Scattering.directionCHSH F n n'
```

Hypotheses:

- `hF : ∀ (n : ↑PhyslibColdAtoms.Scattering.Direction), ‖F n - f₀‖ ≤ ε`
- `hf : ε < ‖f₀‖`

### `PhyslibColdAtoms.Scattering.tendsto_chsh`

If the amplitude tends to the same number `z ≠ 0` in both directions, `S → 2√2`.

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_chsh.{u_1} {ι : Type u_1} {lf : Filter ι}
  {F : ι → ↑PhyslibColdAtoms.Scattering.Direction → ℂ} {z : ℂ} (hz : z ≠ 0)
  {n n' : ↑PhyslibColdAtoms.Scattering.Direction} (h : Filter.Tendsto (fun k => F k n) lf (nhds z))
  (h' : Filter.Tendsto (fun k => F k n') lf (nhds z)) :
  Filter.Tendsto (fun k => PhyslibColdAtoms.Scattering.directionCHSH (F k) n n') lf (nhds (2 * √2))
```

Hypotheses:

- `hz : z ≠ 0`
- `h : Filter.Tendsto (fun k => F k n) lf (nhds z)`
- `h' : Filter.Tendsto (fun k => F k n') lf (nhds z)`

## B. Cross-sections

### `PhyslibColdAtoms.Scattering.abs_integral_normSq_sub_le`

How far two amplitudes that are close give different cross-sections.

```lean
theorem PhyslibColdAtoms.Scattering.abs_integral_normSq_sub_le
  {f g : ↑PhyslibColdAtoms.Scattering.Direction → ℂ} (cf : Continuous f) (cg : Continuous g)
  {M «δ» : ℝ} (hM : ∀ (n : ↑PhyslibColdAtoms.Scattering.Direction), ‖g n‖ ≤ M)
  (hδ : ∀ (n : ↑PhyslibColdAtoms.Scattering.Direction), ‖f n - g n‖ ≤ «δ») :
  |∫ (n : ↑PhyslibColdAtoms.Scattering.Direction),
          ‖f n‖ ^ 2 ∂PhyslibColdAtoms.Scattering.solidAngle -
        ∫ (n : ↑PhyslibColdAtoms.Scattering.Direction),
          ‖g n‖ ^ 2 ∂PhyslibColdAtoms.Scattering.solidAngle| ≤
    4 * Real.pi * («δ» * (2 * M + «δ»))
```

Hypotheses:

- `cf : Continuous f`
- `cg : Continuous g`
- `hM : ∀ (n : ↑PhyslibColdAtoms.Scattering.Direction), ‖g n‖ ≤ M`
- `hδ : ∀ (n : ↑PhyslibColdAtoms.Scattering.Direction), ‖f n - g n‖ ≤ «δ»`

### `PhyslibColdAtoms.Scattering.crossSection_fermions_le_of_close`

`σ ≤ 8πε²` for identical fermions, from the distance to any isotropic amplitude.

```lean
theorem PhyslibColdAtoms.Scattering.crossSection_fermions_le_of_close
  {F : ↑PhyslibColdAtoms.Scattering.Direction → ℂ} (cF : Continuous F) {f₀ : ℂ} {ε : ℝ}
  (hF : ∀ (n : ↑PhyslibColdAtoms.Scattering.Direction), ‖F n - f₀‖ ≤ ε) :
  PhyslibColdAtoms.Scattering.identicalCrossSection (-1) F ≤ 8 * Real.pi * ε ^ 2
```

Hypotheses:

- `cF : Continuous F`
- `hF : ∀ (n : ↑PhyslibColdAtoms.Scattering.Direction), ‖F n - f₀‖ ≤ ε`

### `PhyslibColdAtoms.Scattering.tendsto_pow_nhdsGT`

`kⁿ → 0` for `k → 0⁺`.

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_pow_nhdsGT {n : ℕ} (hn : n ≠ 0) :
  Filter.Tendsto (fun k => k ^ n) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)
```

Hypotheses:

- `hn : n ≠ 0`

### `PhyslibColdAtoms.Scattering.tendsto_norm_of_div_sq`

From `f/k² → z` to `|f| → 0`.

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_norm_of_div_sq {f : ℝ → ℂ} {z : ℂ}
  (h : Filter.Tendsto (fun k => f k / ↑k ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds z)) :
  Filter.Tendsto (fun k => ‖f k‖) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)
```

Hypotheses:

- `h : Filter.Tendsto (fun k => f k / ↑k ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds z)`

### `PhyslibColdAtoms.Scattering.tendsto_of_close`

Such an amplitude tends to `-a` in every direction.

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_of_close {e : PhyslibColdAtoms.Scattering.Space3} (he : ‖e‖ = 1)
  {F : ℝ → ↑PhyslibColdAtoms.Scattering.Direction → ℂ} {f₀ f₁ : ℝ → ℂ} {z w : ℂ} {C : ℝ}
  (h₀ : Filter.Tendsto f₀ (nhdsWithin 0 (Set.Ioi 0)) (nhds z))
  (h₁ : Filter.Tendsto (fun k => f₁ k / ↑k ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds w))
  (close :
    ∀ᶠ (k : ℝ) in nhdsWithin 0 (Set.Ioi 0),
      Continuous (F k) ∧
        ∀ (n : ↑PhyslibColdAtoms.Scattering.Direction),
          ‖F k n - (f₀ k + PhyslibColdAtoms.Scattering.pScattering e (f₁ k) n)‖ ≤ C * k ^ 3)
  (n : ↑PhyslibColdAtoms.Scattering.Direction) :
  Filter.Tendsto (fun k => F k n) (nhdsWithin 0 (Set.Ioi 0)) (nhds z)
```

Hypotheses:

- `he : ‖e‖ = 1`
- `h₀ : Filter.Tendsto f₀ (nhdsWithin 0 (Set.Ioi 0)) (nhds z)`
- `h₁ : Filter.Tendsto (fun k => f₁ k / ↑k ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds w)`
- `close : ∀ᶠ (k : ℝ) in nhdsWithin 0 (Set.Ioi 0), Continuous (F k) ∧ ∀ (n : ↑PhyslibColdAtoms.Scattering.Direction), ‖F k n - (f₀ k + PhyslibColdAtoms.Scattering.pScattering e (f₁ k) n)‖ ≤ C * k ^ 3`

### `PhyslibColdAtoms.Scattering.tendsto_crossSections_of_close`

**Low-energy cross-sections** of an amplitude that is an s-wave and a p-wave up to an error of
third order in `k`: `4πa²` for different atoms, `8πa²` for identical bosons, and `24πV² k⁴` for
identical fermions.

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_crossSections_of_close {e : PhyslibColdAtoms.Scattering.Space3}
  (he : ‖e‖ = 1) {F : ℝ → ↑PhyslibColdAtoms.Scattering.Direction → ℂ} {f₀ f₁ : ℝ → ℂ} {a V C : ℝ}
  (h₀ : Filter.Tendsto f₀ (nhdsWithin 0 (Set.Ioi 0)) (nhds ↑(-a)))
  (h₁ : Filter.Tendsto (fun k => f₁ k / ↑k ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds ↑(-V)))
  (close :
    ∀ᶠ (k : ℝ) in nhdsWithin 0 (Set.Ioi 0),
      Continuous (F k) ∧
        ∀ (n : ↑PhyslibColdAtoms.Scattering.Direction),
          ‖F k n - (f₀ k + PhyslibColdAtoms.Scattering.pScattering e (f₁ k) n)‖ ≤ C * k ^ 3) :
  Filter.Tendsto (fun k => PhyslibColdAtoms.Scattering.totalCrossSection (F k))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (4 * Real.pi * a ^ 2)) ∧
    Filter.Tendsto (fun k => PhyslibColdAtoms.Scattering.identicalCrossSection 1 (F k))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (8 * Real.pi * a ^ 2)) ∧
      Filter.Tendsto (fun k => PhyslibColdAtoms.Scattering.identicalCrossSection (-1) (F k) / k ^ 4)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (24 * Real.pi * V ^ 2))
```

Hypotheses:

- `he : ‖e‖ = 1`
- `h₀ : Filter.Tendsto f₀ (nhdsWithin 0 (Set.Ioi 0)) (nhds ↑(-a))`
- `h₁ : Filter.Tendsto (fun k => f₁ k / ↑k ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds ↑(-V))`
- `close : ∀ᶠ (k : ℝ) in nhdsWithin 0 (Set.Ioi 0), Continuous (F k) ∧ ∀ (n : ↑PhyslibColdAtoms.Scattering.Direction), ‖F k n - (f₀ k + PhyslibColdAtoms.Scattering.pScattering e (f₁ k) n)‖ ≤ C * k ^ 3`
