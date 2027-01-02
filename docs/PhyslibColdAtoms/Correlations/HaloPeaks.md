# The back-to-back and collinear peaks of a collision halo

Module `PhyslibColdAtoms.Correlations.HaloPeaks`, source [`PhyslibColdAtoms/Correlations/HaloPeaks.lean`](../../../PhyslibColdAtoms/Correlations/HaloPeaks.lean).

## Overview

Two condensates collide and scatter pairs of atoms onto a halo. Let `q` be the momentum of an atom near
`k₀` and `q'` that of an atom near `-k₀`, each measured from its centre. For a weak source the pair has a
wave function `ψ(q, q')`, here a Gaussian with `|ψ|² ∝ exp(-∑ (qᵢ + q'ᵢ)²/2σ_b² - (qᵢ - q'ᵢ)²/2σ_r²)`:
`σ_b` is the spread of the total momentum and `σ_r > σ_b` that of the relative momentum. Mehler's formula
gives its Schmidt modes, which are Hermite functions, and in these modes the scattered atoms are in a
paired state at any gain `g < 1`. Wick's theorem then gives both peaks of `g⁽²⁾`.

* **Back to back**, one atom on each side: `g⁽²⁾(q, q') = 1 + |M(q, q')|²/(ρ(q)ρ(q'))`, and for a weak
  source `|M|²/g² → |ψ|²`. At fixed `q - q'`, this numerator has width `σ_b` in `q + q'`.
  The two marginal densities also vary with momentum, so the normalised correlation can have
  a different width.
* **Collinear**, both atoms on one side: `g⁽²⁾(q, q') = 1 + |g⁽¹⁾(q, q')|²`, which is `2` at `q = q'` as
  in a thermal gas, and for a weak source `|g⁽¹⁾|² = exp(-∑ (qᵢ - q'ᵢ)²/2w²)` with
  `w² = 2σ_b² (1 + σ_b²/σ_r²)/(1 - σ_b²/σ_r²)²`: hence `w ≥ √2 σ_b`. The ratio of `w` to
  the width of the anomalous numerator tends to `√2` as `σ_b/σ_r → 0`.

At the partner's place, `q' = -q`, `|M|² > ρρ'` at every gain, so the pair counts break the bound
`⟨I_A I_B⟩² ≤ ⟨I_A²⟩⟨I_B²⟩` that holds for classical intensities.

## Key results

* `pairWave_eq` : the sum over the Schmidt modes is the Gaussian `ψ`.
* `exists_halo` : the state exists, with infinitely many modes.
* `tendsto_g2_backToBack`, `tendsto_g2_collinear` : both peaks at any gain `0 < g < 1`, as all modes are
  included in the fields.
* `tendsto_backToBack_weak`, `tendsto_collinear_weak` : the shapes for a weak source.
* `two_mul_sq_le_collinearWidth_sq`, `tendsto_collinearWidth_sq` : the collinear peak is wider.
* `dens_mul_dens_lt_partner`, `halo_breaks_classical_bound` against `classical_bound`.

## Hypotheses

The pair wave function is a Gaussian in each direction, with `0 < σ_b < σ_r`. The condensates are not
used up and there are no collisions after the pairs are made, so the state is a paired state. The gain
`g` is the largest `tanh` of the squeezing parameters. The detector has perfect resolution and `g⁽²⁾` is
the limit in which all modes are included in the field.

## A. The bound for classical intensities

### `PhyslibColdAtoms.Correlations.classical_bound`

**Classical intensities**: `⟨I_A I_B⟩² ≤ ⟨I_A²⟩⟨I_B²⟩` for any two random intensities.

```lean
theorem PhyslibColdAtoms.Correlations.classical_bound.{u_1} {Ω : Type u_1} [MeasurableSpace Ω]
  {μ : MeasureTheory.Measure Ω} {A B : Ω → ℝ} (hA : MeasureTheory.MemLp A 2 μ)
  (hB : MeasureTheory.MemLp B 2 μ) :
  (∫ (ω : Ω), A ω * B ω ∂μ) ^ 2 ≤ (∫ (ω : Ω), A ω ^ 2 ∂μ) * ∫ (ω : Ω), B ω ^ 2 ∂μ
```

Hypotheses:

- `hA : MeasureTheory.MemLp A 2 μ`
- `hB : MeasureTheory.MemLp B 2 μ`

## B. The pair wave function and its Schmidt modes

### `PhyslibColdAtoms.Correlations.PairWidths`

The widths of the halo's pair wave function: `σ_b` for the total momentum of a pair and `σ_r` for
the relative momentum, along each direction.

```lean
structure PhyslibColdAtoms.Correlations.PairWidths (d : ℕ) : Type
```

Definition:

```lean
structure PairWidths (d : ℕ) where
  /-- spread of the total momentum -/
  σb : Fin d → ℝ
  /-- spread of the relative momentum -/
  σr : Fin d → ℝ
  pos : ∀ i, 0 < σb i
  lt : ∀ i, σb i < σr i
```

### `PhyslibColdAtoms.Correlations.PairWidths.size`

The length `√(σ_b σ_r)` of the Schmidt modes.

```lean
def PhyslibColdAtoms.Correlations.PairWidths.size {d : ℕ}
  (H : PhyslibColdAtoms.Correlations.PairWidths d) (i : Fin d) : ℝ
```

Definition:

```lean
noncomputable def size (i : Fin d) : ℝ := √(H.σb i * H.σr i)
```

### `PhyslibColdAtoms.Correlations.PairWidths.ratio`

The ratio `(σ_r - σ_b)/(σ_r + σ_b)` of one Schmidt coefficient to the one before.

```lean
def PhyslibColdAtoms.Correlations.PairWidths.ratio {d : ℕ}
  (H : PhyslibColdAtoms.Correlations.PairWidths d) (i : Fin d) : ℝ
```

Definition:

```lean
noncomputable def ratio (i : Fin d) : ℝ := (H.σr i - H.σb i) / (H.σr i + H.σb i)
```

### `PhyslibColdAtoms.Correlations.PairWidths.σr_pos`

```lean
theorem PhyslibColdAtoms.Correlations.PairWidths.σr_pos {d : ℕ}
  (H : PhyslibColdAtoms.Correlations.PairWidths d) (i : Fin d) : 0 < H.σr i
```

### `PhyslibColdAtoms.Correlations.PairWidths.size_pos`

```lean
theorem PhyslibColdAtoms.Correlations.PairWidths.size_pos {d : ℕ}
  (H : PhyslibColdAtoms.Correlations.PairWidths d) (i : Fin d) : 0 < H.size i
```

### `PhyslibColdAtoms.Correlations.PairWidths.size_sq`

```lean
theorem PhyslibColdAtoms.Correlations.PairWidths.size_sq {d : ℕ}
  (H : PhyslibColdAtoms.Correlations.PairWidths d) (i : Fin d) : H.size i ^ 2 = H.σb i * H.σr i
```

### `PhyslibColdAtoms.Correlations.PairWidths.ratio_pos`

```lean
theorem PhyslibColdAtoms.Correlations.PairWidths.ratio_pos {d : ℕ}
  (H : PhyslibColdAtoms.Correlations.PairWidths d) (i : Fin d) : 0 < H.ratio i
```

### `PhyslibColdAtoms.Correlations.PairWidths.ratio_lt_one`

```lean
theorem PhyslibColdAtoms.Correlations.PairWidths.ratio_lt_one {d : ℕ}
  (H : PhyslibColdAtoms.Correlations.PairWidths d) (i : Fin d) : H.ratio i < 1
```

### `PhyslibColdAtoms.Correlations.PairWidths.abs_ratio_lt_one`

```lean
theorem PhyslibColdAtoms.Correlations.PairWidths.abs_ratio_lt_one {d : ℕ}
  (H : PhyslibColdAtoms.Correlations.PairWidths d) (i : Fin d) : |H.ratio i| < 1
```

### `PhyslibColdAtoms.Correlations.PairWidths.pairWave`

The pair wave function `ψ(q, q')`, up to its norm.

```lean
def PhyslibColdAtoms.Correlations.PairWidths.pairWave {d : ℕ}
  (H : PhyslibColdAtoms.Correlations.PairWidths d) (q q' : Fin d → ℝ) : ℝ
```

Definition:

```lean
noncomputable def pairWave (q q' : Fin d → ℝ) : ℝ := mehlerD H.size H.ratio q (-q')
```

### `PhyslibColdAtoms.Correlations.PairWidths.pairWave_eq`

**The pair wave function is the Gaussian** `ψ = ψ₀ exp(-∑ (q + q')²/4σ_b² - (q - q')²/4σ_r²)`.

```lean
theorem PhyslibColdAtoms.Correlations.PairWidths.pairWave_eq {d : ℕ}
  (H : PhyslibColdAtoms.Correlations.PairWidths d) (q q' : Fin d → ℝ) :
  H.pairWave q q' =
    H.pairWave 0 0 *
      Real.exp (-∑ i, ((q i + q' i) ^ 2 / (4 * H.σb i ^ 2) + (q i - q' i) ^ 2 / (4 * H.σr i ^ 2)))
```

### `PhyslibColdAtoms.Correlations.PairWidths.modeA`

The Schmidt modes near `k₀`.

```lean
def PhyslibColdAtoms.Correlations.PairWidths.modeA {d : ℕ}
  (H : PhyslibColdAtoms.Correlations.PairWidths d) (j : Fin d → ℕ) (q : Fin d → ℝ) : ℂ
```

Definition:

```lean
noncomputable def modeA (j : Fin d → ℕ) (q : Fin d → ℝ) : ℂ := ((waveD H.size j q : ℝ) : ℂ)
```

### `PhyslibColdAtoms.Correlations.PairWidths.modeB`

The Schmidt modes near `-k₀`: the mirror images.

```lean
def PhyslibColdAtoms.Correlations.PairWidths.modeB {d : ℕ}
  (H : PhyslibColdAtoms.Correlations.PairWidths d) (j : Fin d → ℕ) (q : Fin d → ℝ) : ℂ
```

Definition:

```lean
noncomputable def modeB (j : Fin d → ℕ) (q : Fin d → ℝ) : ℂ := ((waveD H.size j (-q) : ℝ) : ℂ)
```

### `PhyslibColdAtoms.Correlations.PairWidths.schmidt`

The amplitude `t_j = g ∏ rᵢ^{jᵢ}` of the pair of modes `j`, `tanh` of its squeezing parameter.

```lean
def PhyslibColdAtoms.Correlations.PairWidths.schmidt {d : ℕ}
  (H : PhyslibColdAtoms.Correlations.PairWidths d) (g : ℝ) (j : Fin d → ℕ) : ℂ
```

Definition:

```lean
noncomputable def schmidt (j : Fin d → ℕ) : ℂ := ((g * boltzD H.ratio j : ℝ) : ℂ)
```

### `PhyslibColdAtoms.Correlations.PairWidths.hasSum_schmidt`

The pair wave function is the sum over its Schmidt modes.

```lean
theorem PhyslibColdAtoms.Correlations.PairWidths.hasSum_schmidt {d : ℕ}
  (H : PhyslibColdAtoms.Correlations.PairWidths d) (g : ℝ) (q q' : Fin d → ℝ) :
  HasSum (fun j => H.schmidt g j * (H.modeA j q * H.modeB j q')) ↑(g * H.pairWave q q')
```

### `PhyslibColdAtoms.Correlations.PairWidths.amplitude`

The pair amplitude `M(q, q')` at the gain `g`.

```lean
def PhyslibColdAtoms.Correlations.PairWidths.amplitude {d : ℕ}
  (H : PhyslibColdAtoms.Correlations.PairWidths d) (g : ℝ) (q q' : Fin d → ℝ) : ℝ
```

Definition:

```lean
noncomputable def amplitude (q q' : Fin d → ℝ) : ℝ :=
  ∑' l : ℕ, g ^ (2 * l + 1) * mehlerD H.size (fun i => H.ratio i ^ (2 * l + 1)) q (-q')
```

### `PhyslibColdAtoms.Correlations.PairWidths.corr`

`G⁽¹⁾(q, q')` of one side at the gain `g`; the density is `corr q q`.

```lean
def PhyslibColdAtoms.Correlations.PairWidths.corr {d : ℕ}
  (H : PhyslibColdAtoms.Correlations.PairWidths d) (g : ℝ) (q q' : Fin d → ℝ) : ℝ
```

Definition:

```lean
noncomputable def corr (q q' : Fin d → ℝ) : ℝ :=
  ∑' l : ℕ, g ^ (2 * l + 2) * mehlerD H.size (fun i => H.ratio i ^ (2 * l + 2)) q q'
```

### `PhyslibColdAtoms.Correlations.PairWidths.corr_neg`

```lean
theorem PhyslibColdAtoms.Correlations.PairWidths.corr_neg {d : ℕ}
  (H : PhyslibColdAtoms.Correlations.PairWidths d) (g : ℝ) (q q' : Fin d → ℝ) :
  H.corr g (-q) (-q') = H.corr g q q'
```

### `PhyslibColdAtoms.Correlations.PairWidths.summable_gain`

```lean
theorem PhyslibColdAtoms.Correlations.PairWidths.summable_gain {g : ℝ} (h0 : 0 < g) (h1 : g < 1) (b : ℕ) :
  Summable fun l => |g| ^ (2 * l + b)
```

Hypotheses:

- `h0 : 0 < g`
- `h1 : g < 1`

### `PhyslibColdAtoms.Correlations.PairWidths.schmidt_pos`

```lean
theorem PhyslibColdAtoms.Correlations.PairWidths.schmidt_pos {d : ℕ}
  (H : PhyslibColdAtoms.Correlations.PairWidths d) {g : ℝ} (h0 : 0 < g) (j : Fin d → ℕ) :
  0 < g * PhyslibQuantumMechanics.Oscillator.boltzD H.ratio j
```

Hypotheses:

- `h0 : 0 < g`

### `PhyslibColdAtoms.Correlations.PairWidths.schmidt_lt_one`

```lean
theorem PhyslibColdAtoms.Correlations.PairWidths.schmidt_lt_one {d : ℕ}
  (H : PhyslibColdAtoms.Correlations.PairWidths d) {g : ℝ} (h0 : 0 < g) (h1 : g < 1)
  (j : Fin d → ℕ) : g * PhyslibQuantumMechanics.Oscillator.boltzD H.ratio j < 1
```

Hypotheses:

- `h0 : 0 < g`
- `h1 : g < 1`

### `PhyslibColdAtoms.Correlations.PairWidths.norm_schmidt`

```lean
theorem PhyslibColdAtoms.Correlations.PairWidths.norm_schmidt {d : ℕ}
  (H : PhyslibColdAtoms.Correlations.PairWidths d) {g : ℝ} (h0 : 0 < g) (j : Fin d → ℕ) :
  ‖H.schmidt g j‖ = g * PhyslibQuantumMechanics.Oscillator.boltzD H.ratio j
```

Hypotheses:

- `h0 : 0 < g`

### `PhyslibColdAtoms.Correlations.PairWidths.pairOcc_eq`

```lean
theorem PhyslibColdAtoms.Correlations.PairWidths.pairOcc_eq {d : ℕ}
  (H : PhyslibColdAtoms.Correlations.PairWidths d) {g : ℝ} (h0 : 0 < g) (j : Fin d → ℕ) :
  PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc 1 (H.schmidt g) j =
    (g * PhyslibQuantumMechanics.Oscillator.boltzD H.ratio j) ^ 2 /
      (1 - (g * PhyslibQuantumMechanics.Oscillator.boltzD H.ratio j) ^ 2)
```

Hypotheses:

- `h0 : 0 < g`

### `PhyslibColdAtoms.Correlations.PairWidths.pairMean_eq`

```lean
theorem PhyslibColdAtoms.Correlations.PairWidths.pairMean_eq {d : ℕ}
  (H : PhyslibColdAtoms.Correlations.PairWidths d) {g : ℝ} (h0 : 0 < g) (j : Fin d → ℕ) :
  PhyslibQuantumMechanics.ManyParticles.IsPaired.pairMean 1 (H.schmidt g) j =
    ↑(g * PhyslibQuantumMechanics.Oscillator.boltzD H.ratio j /
        (1 - (g * PhyslibQuantumMechanics.Oscillator.boltzD H.ratio j) ^ 2))
```

Hypotheses:

- `h0 : 0 < g`

### `PhyslibColdAtoms.Correlations.PairWidths.hasSum_amplitude`

**The pair amplitude at any gain** is the sum over the Schmidt modes.

```lean
theorem PhyslibColdAtoms.Correlations.PairWidths.hasSum_amplitude {d : ℕ}
  (H : PhyslibColdAtoms.Correlations.PairWidths d) {g : ℝ} (h0 : 0 < g) (h1 : g < 1)
  (q q' : Fin d → ℝ) :
  HasSum
    (fun j =>
      PhyslibQuantumMechanics.ManyParticles.IsPaired.pairMean 1 (H.schmidt g) j *
        (H.modeA j q * H.modeB j q'))
    ↑(H.amplitude g q q')
```

Hypotheses:

- `h0 : 0 < g`
- `h1 : g < 1`

### `PhyslibColdAtoms.Correlations.PairWidths.hasSum_corr`

**`G⁽¹⁾` of one side at any gain.**

```lean
theorem PhyslibColdAtoms.Correlations.PairWidths.hasSum_corr {d : ℕ}
  (H : PhyslibColdAtoms.Correlations.PairWidths d) {g : ℝ} (h0 : 0 < g) (h1 : g < 1)
  (q q' : Fin d → ℝ) :
  HasSum
    (fun j =>
      ↑(PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc 1 (H.schmidt g) j) *
        ((starRingEnd ℂ) (H.modeA j q) * H.modeA j q'))
    (1 * ↑(H.corr g q q'))
```

Hypotheses:

- `h0 : 0 < g`
- `h1 : g < 1`

### `PhyslibColdAtoms.Correlations.PairWidths.hasSum_densA`

```lean
theorem PhyslibColdAtoms.Correlations.PairWidths.hasSum_densA {d : ℕ}
  (H : PhyslibColdAtoms.Correlations.PairWidths d) {g : ℝ} (h0 : 0 < g) (h1 : g < 1)
  (q : Fin d → ℝ) :
  HasSum
    (fun j =>
      PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc 1 (H.schmidt g) j * ‖H.modeA j q‖ ^ 2)
    (H.corr g q q)
```

Hypotheses:

- `h0 : 0 < g`
- `h1 : g < 1`

### `PhyslibColdAtoms.Correlations.PairWidths.hasSum_densB`

```lean
theorem PhyslibColdAtoms.Correlations.PairWidths.hasSum_densB {d : ℕ}
  (H : PhyslibColdAtoms.Correlations.PairWidths d) {g : ℝ} (h0 : 0 < g) (h1 : g < 1)
  (q : Fin d → ℝ) :
  HasSum
    (fun j =>
      PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc 1 (H.schmidt g) j * ‖H.modeB j q‖ ^ 2)
    (H.corr g q q)
```

Hypotheses:

- `h0 : 0 < g`
- `h1 : g < 1`

### `PhyslibColdAtoms.Correlations.PairWidths.pairOcc_nonneg`

```lean
theorem PhyslibColdAtoms.Correlations.PairWidths.pairOcc_nonneg {d : ℕ}
  (H : PhyslibColdAtoms.Correlations.PairWidths d) {g : ℝ} (h0 : 0 < g) (h1 : g < 1)
  (j : Fin d → ℕ) : 0 ≤ PhyslibQuantumMechanics.ManyParticles.IsPaired.pairOcc 1 (H.schmidt g) j
```

Hypotheses:

- `h0 : 0 < g`
- `h1 : g < 1`

### `PhyslibColdAtoms.Correlations.PairWidths.corr_pos`

The density is positive everywhere.

```lean
theorem PhyslibColdAtoms.Correlations.PairWidths.corr_pos {d : ℕ}
  (H : PhyslibColdAtoms.Correlations.PairWidths d) {g : ℝ} (h0 : 0 < g) (h1 : g < 1)
  (q : Fin d → ℝ) : 0 < H.corr g q q
```

Hypotheses:

- `h0 : 0 < g`
- `h1 : g < 1`

## C. The two peaks at any gain

### `PhyslibColdAtoms.Correlations.PairWidths.exists_halo`

**The state of the halo exists**: a normalised vector of the boson Fock space with infinitely many
pairs of modes, in which the pairs have the wave function `gψ`.

```lean
theorem PhyslibColdAtoms.Correlations.PairWidths.exists_halo {d : ℕ}
  (H : PhyslibColdAtoms.Correlations.PairWidths d) {g : ℝ} (h0 : 0 < g) (h1 : g < 1) :
  ∃ Ω,
    ‖Ω‖ = 1 ∧
      PhyslibQuantumMechanics.ManyParticles.IsPaired 1
        (fun k => PhyslibQuantumMechanics.ManyParticles.SmoothFock.modes.ann (Sum.inl k))
        (fun k => PhyslibQuantumMechanics.ManyParticles.SmoothFock.modes.cre (Sum.inl k))
        (fun k => PhyslibQuantumMechanics.ManyParticles.SmoothFock.modes.ann (Sum.inr k))
        (fun k => PhyslibQuantumMechanics.ManyParticles.SmoothFock.modes.cre (Sum.inr k))
        (H.schmidt g) (PhyslibQuantumMechanics.ManyParticles.vectorMean Ω)
```

Hypotheses:

- `h0 : 0 < g`
- `h1 : g < 1`

### `PhyslibColdAtoms.Correlations.PairWidths.tendsto_g2_backToBack`

**The back-to-back peak** at any gain: `g⁽²⁾ = 1 + M(q, q')²/(ρ(q)ρ(q'))` between the two sides.

```lean
theorem PhyslibColdAtoms.Correlations.PairWidths.tendsto_g2_backToBack.{u_1} {d : ℕ}
  (H : PhyslibColdAtoms.Correlations.PairWidths d) {g : ℝ} {A : Type u_1} [Ring A] [Algebra ℂ A]
  {a ad b bd : (Fin d → ℕ) → A} {ω : A →ₗ[ℂ] ℂ} (h0 : 0 < g) (h1 : g < 1)
  (hp : PhyslibQuantumMechanics.ManyParticles.IsPaired 1 a ad b bd (H.schmidt g) ω)
  (q q' : Fin d → ℝ) :
  Filter.Tendsto
    (fun S =>
      PhyslibQuantumMechanics.ManyParticles.g2 ω
        (PhyslibQuantumMechanics.ManyParticles.fieldDag S H.modeA ad)
        (PhyslibQuantumMechanics.ManyParticles.field S H.modeA a)
        (PhyslibQuantumMechanics.ManyParticles.fieldDag S H.modeB bd)
        (PhyslibQuantumMechanics.ManyParticles.field S H.modeB b) q q')
    Filter.atTop (nhds ↑(1 + H.amplitude g q q' ^ 2 / (H.corr g q q * H.corr g q' q')))
```

Hypotheses:

- `h0 : 0 < g`
- `h1 : g < 1`
- `hp : PhyslibQuantumMechanics.ManyParticles.IsPaired 1 a ad b bd (H.schmidt g) ω`

### `PhyslibColdAtoms.Correlations.PairWidths.collinear`

`|g⁽¹⁾(q, q')|²` on one side.

```lean
def PhyslibColdAtoms.Correlations.PairWidths.collinear {d : ℕ}
  (H : PhyslibColdAtoms.Correlations.PairWidths d) (g : ℝ) (q q' : Fin d → ℝ) : ℝ
```

Definition:

```lean
noncomputable def collinear (g : ℝ) (q q' : Fin d → ℝ) : ℝ :=
  H.corr g q q' ^ 2 / (H.corr g q q * H.corr g q' q')
```

### `PhyslibColdAtoms.Correlations.PairWidths.tendsto_g2_collinear`

**The collinear peak** at any gain: `g⁽²⁾ = 1 + |g⁽¹⁾|²` on one side, as in a thermal gas.

```lean
theorem PhyslibColdAtoms.Correlations.PairWidths.tendsto_g2_collinear.{u_1} {d : ℕ}
  (H : PhyslibColdAtoms.Correlations.PairWidths d) {g : ℝ} {A : Type u_1} [Ring A] [Algebra ℂ A]
  {a ad b bd : (Fin d → ℕ) → A} {ω : A →ₗ[ℂ] ℂ} (h0 : 0 < g) (h1 : g < 1)
  (hp : PhyslibQuantumMechanics.ManyParticles.IsPaired 1 a ad b bd (H.schmidt g) ω)
  (q q' : Fin d → ℝ) :
  Filter.Tendsto
    (fun S =>
      PhyslibQuantumMechanics.ManyParticles.g2 ω
        (PhyslibQuantumMechanics.ManyParticles.fieldDag S H.modeA ad)
        (PhyslibQuantumMechanics.ManyParticles.field S H.modeA a)
        (PhyslibQuantumMechanics.ManyParticles.fieldDag S H.modeA ad)
        (PhyslibQuantumMechanics.ManyParticles.field S H.modeA a) q q')
    Filter.atTop (nhds ↑(1 + H.collinear g q q'))
```

Hypotheses:

- `h0 : 0 < g`
- `h1 : g < 1`
- `hp : PhyslibQuantumMechanics.ManyParticles.IsPaired 1 a ad b bd (H.schmidt g) ω`

### `PhyslibColdAtoms.Correlations.PairWidths.collinear_self`

The collinear peak has the height `g⁽²⁾ = 2` at any gain.

```lean
theorem PhyslibColdAtoms.Correlations.PairWidths.collinear_self {d : ℕ}
  (H : PhyslibColdAtoms.Correlations.PairWidths d) {g : ℝ} (h0 : 0 < g) (h1 : g < 1)
  (q : Fin d → ℝ) : H.collinear g q q = 1
```

Hypotheses:

- `h0 : 0 < g`
- `h1 : g < 1`

### `PhyslibColdAtoms.Correlations.PairWidths.dens_mul_dens_lt_partner`

**At the partner's place `|M|² > ρρ'`**, at every gain: `g⁽²⁾(q, -q) > 2`.

```lean
theorem PhyslibColdAtoms.Correlations.PairWidths.dens_mul_dens_lt_partner {d : ℕ}
  (H : PhyslibColdAtoms.Correlations.PairWidths d) {g : ℝ} (h0 : 0 < g) (h1 : g < 1)
  (q : Fin d → ℝ) : H.corr g q q * H.corr g (-q) (-q) < H.amplitude g q (-q) ^ 2
```

Hypotheses:

- `h0 : 0 < g`
- `h1 : g < 1`

### `PhyslibColdAtoms.Correlations.PairWidths.halo_breaks_classical_bound`

**The halo breaks the bound for classical intensities** at every gain: with the pair densities
`G_AB = ρρ' + M²` between the sides and `2ρ²`, `2ρ'²` on each side, `G_AB² > G_AA G_BB` at `q' = -q`.

```lean
theorem PhyslibColdAtoms.Correlations.PairWidths.halo_breaks_classical_bound {d : ℕ}
  (H : PhyslibColdAtoms.Correlations.PairWidths d) {g : ℝ} (h0 : 0 < g) (h1 : g < 1)
  (q : Fin d → ℝ) :
  2 * H.corr g q q ^ 2 * (2 * H.corr g (-q) (-q) ^ 2) <
    (H.corr g q q * H.corr g (-q) (-q) + H.amplitude g q (-q) ^ 2) ^ 2
```

Hypotheses:

- `h0 : 0 < g`
- `h1 : g < 1`

## D. The shapes of the peaks for a weak source

### `PhyslibColdAtoms.Correlations.PairWidths.tendsto_amplitude`

For a weak source the pair amplitude is `gψ`.

```lean
theorem PhyslibColdAtoms.Correlations.PairWidths.tendsto_amplitude {d : ℕ}
  (H : PhyslibColdAtoms.Correlations.PairWidths d) (q q' : Fin d → ℝ) :
  Filter.Tendsto (fun g => H.amplitude g q q' / g) (nhdsWithin 0 (Set.Ioi 0))
    (nhds (H.pairWave q q'))
```

### `PhyslibColdAtoms.Correlations.PairWidths.tendsto_backToBack_weak`

**The anomalous numerator of a weak source**: `|M|²/g²` tends to the Gaussian with the width `σ_b` in
`q + q'` and `σ_r` in `q - q'`.

```lean
theorem PhyslibColdAtoms.Correlations.PairWidths.tendsto_backToBack_weak {d : ℕ}
  (H : PhyslibColdAtoms.Correlations.PairWidths d) (q q' : Fin d → ℝ) :
  Filter.Tendsto (fun g => H.amplitude g q q' ^ 2 / g ^ 2) (nhdsWithin 0 (Set.Ioi 0))
    (nhds
      (H.pairWave 0 0 ^ 2 *
        Real.exp
          (-∑ i, ((q i + q' i) ^ 2 / (2 * H.σb i ^ 2) + (q i - q' i) ^ 2 / (2 * H.σr i ^ 2)))))
```

### `PhyslibColdAtoms.Correlations.PairWidths.tendsto_corr`

For a weak source `G⁽¹⁾ = g² K`, the marginal of `|ψ|²` on the diagonal.

```lean
theorem PhyslibColdAtoms.Correlations.PairWidths.tendsto_corr {d : ℕ}
  (H : PhyslibColdAtoms.Correlations.PairWidths d) (q q' : Fin d → ℝ) :
  Filter.Tendsto (fun g => H.corr g q q' / g ^ 2) (nhdsWithin 0 (Set.Ioi 0))
    (nhds (PhyslibQuantumMechanics.Oscillator.mehlerD H.size (fun i => H.ratio i ^ 2) q q'))
```

### `PhyslibColdAtoms.Correlations.PairWidths.collinearWidth`

The width `w` of the collinear peak, `w² = 2σ_b² (1 + σ_b²/σ_r²)/(1 - σ_b²/σ_r²)²`.

```lean
def PhyslibColdAtoms.Correlations.PairWidths.collinearWidth {d : ℕ}
  (H : PhyslibColdAtoms.Correlations.PairWidths d) (i : Fin d) : ℝ
```

Definition:

```lean
noncomputable def collinearWidth (i : Fin d) : ℝ :=
  √(2 * H.σb i ^ 2 * (1 + H.σb i ^ 2 / H.σr i ^ 2) / (1 - H.σb i ^ 2 / H.σr i ^ 2) ^ 2)
```

### `PhyslibColdAtoms.Correlations.PairWidths.collinearWidth_sq`

```lean
theorem PhyslibColdAtoms.Correlations.PairWidths.collinearWidth_sq {d : ℕ}
  (H : PhyslibColdAtoms.Correlations.PairWidths d) (i : Fin d) :
  H.collinearWidth i ^ 2 =
    2 * H.σb i ^ 2 * (1 + H.σb i ^ 2 / H.σr i ^ 2) / (1 - H.σb i ^ 2 / H.σr i ^ 2) ^ 2
```

### `PhyslibColdAtoms.Correlations.PairWidths.tendsto_collinear_weak`

**The collinear peak of a weak source**: `|g⁽¹⁾|² = exp(-∑ (q - q')²/2w²)`.

```lean
theorem PhyslibColdAtoms.Correlations.PairWidths.tendsto_collinear_weak {d : ℕ}
  (H : PhyslibColdAtoms.Correlations.PairWidths d) (q q' : Fin d → ℝ) :
  Filter.Tendsto (fun g => H.collinear g q q') (nhdsWithin 0 (Set.Ioi 0))
    (nhds (Real.exp (-∑ i, (q i - q' i) ^ 2 / (2 * H.collinearWidth i ^ 2))))
```

### `PhyslibColdAtoms.Correlations.PairWidths.two_mul_sq_le_collinearWidth_sq`

**The collinear width is at least `√2` times the width of the anomalous numerator.**

```lean
theorem PhyslibColdAtoms.Correlations.PairWidths.two_mul_sq_le_collinearWidth_sq {d : ℕ}
  (H : PhyslibColdAtoms.Correlations.PairWidths d) (i : Fin d) :
  2 * H.σb i ^ 2 ≤ H.collinearWidth i ^ 2
```

### `PhyslibColdAtoms.Correlations.PairWidths.tendsto_collinearWidth_sq`

**By exactly `√2` when the relative momentum is spread far more than the total**: for a fixed `σ_b`,
`2σ_b² (1 + σ_b²/σ_r²)/(1 - σ_b²/σ_r²)² → 2σ_b²`.

```lean
theorem PhyslibColdAtoms.Correlations.PairWidths.tendsto_collinearWidth_sq (s : ℝ) :
  Filter.Tendsto (fun r => 2 * s ^ 2 * (1 + s ^ 2 / r ^ 2) / (1 - s ^ 2 / r ^ 2) ^ 2) Filter.atTop
    (nhds (2 * s ^ 2))
```
