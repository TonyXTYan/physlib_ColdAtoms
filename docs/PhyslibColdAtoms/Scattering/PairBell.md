# The Bell test on a pair with correlated total and relative momentum

Module `PhyslibColdAtoms.Scattering.PairBell`, source [`PhyslibColdAtoms/Scattering/PairBell.lean`](../../../PhyslibColdAtoms/Scattering/PairBell.lean).

## Overview

At low energy the scattered atoms have the same amplitude in all directions, whatever the total momentum `P` is. So the
two branches of a Bell test stay equal for each `P`, and a correlation of `P` with the relative momentum costs nothing by itself.
What is left is the beam: its atoms in the two directions count with their number for all `P` together.

## Key results

* `visibility_ge_of_common` : two branches that differ from a common one by the fraction `ε` have the contrast
  `1 - 2ε²/(1 - ε)²` or more.
* `IsPairWave` : the wave `φ(P, K)` of a pair.
* `LongTail.pair_chsh_small` : small selections in two directions, for any pair wave.
* `SixTail.pair_chsh_near_max` : **a slow pair gives `S > 2√2 (1 - 2β²/(1 - β)²) - δ`**, with the share `β` of the beam.

## Hypotheses

Those of `PairMomentum`. For the last result the potential fulfils `SixTail`, the scattering length is not zero, there is no
resonance at zero energy (`outerSin 0 ≠ 0`), and the beam does not cancel in the sum over its directions.

## A. The two selections and a common amplitude

### `PhyslibColdAtoms.Scattering.visibility_ge_of_common`

**Two branches near a common one**: if both differ from `g` by at most the fraction `ε` in the mean square, the
contrast is at least `1 - 2ε²/(1 - ε)²`.

```lean
theorem PhyslibColdAtoms.Scattering.visibility_ge_of_common.{u_1} {Λ : Type u_1} [MeasurableSpace Λ]
  {ρ : MeasureTheory.Measure Λ} {u w g : Λ → ℂ} (hu : MeasureTheory.MemLp u 2 ρ)
  (hw : MeasureTheory.MemLp w 2 ρ) (hg : MeasureTheory.MemLp g 2 ρ) {ε : ℝ}
  (h1 :
    ‖MeasureTheory.MemLp.toLp u hu - MeasureTheory.MemLp.toLp g hg‖ ≤
      ε * ‖MeasureTheory.MemLp.toLp g hg‖)
  (h2 :
    ‖MeasureTheory.MemLp.toLp w hw - MeasureTheory.MemLp.toLp g hg‖ ≤
      ε * ‖MeasureTheory.MemLp.toLp g hg‖)
  (hε : ε < 1) (h0 : 0 < ‖MeasureTheory.MemLp.toLp g hg‖) :
  0 < PhyslibColdAtoms.Scattering.branchWeight ρ u w ∧
    1 - 2 * ε ^ 2 / (1 - ε) ^ 2 ≤ PhyslibColdAtoms.Scattering.visibility ρ u w
```

Hypotheses:

- `hu : MeasureTheory.MemLp u 2 ρ`
- `hw : MeasureTheory.MemLp w 2 ρ`
- `hg : MeasureTheory.MemLp g 2 ρ`
- `h1 : ‖MeasureTheory.MemLp.toLp u hu - MeasureTheory.MemLp.toLp g hg‖ ≤ ε * ‖MeasureTheory.MemLp.toLp g hg‖`
- `h2 : ‖MeasureTheory.MemLp.toLp w hw - MeasureTheory.MemLp.toLp g hg‖ ≤ ε * ‖MeasureTheory.MemLp.toLp g hg‖`
- `hε : ε < 1`
- `h0 : 0 < ‖MeasureTheory.MemLp.toLp g hg‖`

### `PhyslibColdAtoms.Scattering.IsPairWave`

**The wave of a pair** in the momenta: `φ P K` for the total momentum `P` and the relative momentum `K`. It is
continuous, square integrable, and bounded for each `P` by a square-integrable function of `P`.

```lean
structure PhyslibColdAtoms.Scattering.IsPairWave.{u_1} {Λ : Type u_1} [TopologicalSpace Λ] [MeasurableSpace Λ]
  (ρ : MeasureTheory.Measure Λ) (φ : Λ → PhyslibColdAtoms.Scattering.Space3 → ℂ) : Prop
```

Definition:

```lean
structure IsPairWave {Λ : Type*} [TopologicalSpace Λ] [MeasurableSpace Λ] (ρ : Measure Λ) (φ : Λ → Space3 → ℂ) : Prop where
  cont : Continuous fun y : Λ × Space3 => φ y.1 y.2
  memLp : ∀ P, MemLp (φ P) 2 volume
  cont_toLp : Continuous fun P => ((memLp P).toLp (φ P) : SquareIntegrable)
  sq : Integrable (fun P => ∫ K, ‖φ P K‖ ^ 2) ρ
  bound : ∃ b : Λ → ℝ, Integrable (fun P => b P ^ 2) ρ ∧ ∀ P K, ‖φ P K‖ ≤ b P
```

### `PhyslibColdAtoms.Scattering.LongTail.exists_out_bound`

Near a wave number the outgoing amplitude is bounded by the incoming one.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.exists_out_bound {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) {k : ℝ} (hk : 0 < k) :
  ∃ C,
    0 ≤ C ∧
      ∀ (φ : PhyslibColdAtoms.Scattering.Space3 → ℂ) (b : ℝ),
        (∀ (K : PhyslibColdAtoms.Scattering.Space3), ‖φ K‖ ≤ b) →
          ∀ (K : PhyslibColdAtoms.Scattering.Space3),
            ‖K‖ ∈ Set.Icc (k / 2) (2 * k) → ‖L.outMomenta φ K‖ ≤ C * b
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hk : 0 < k`

### `PhyslibColdAtoms.Scattering.LongTail.continuous_slice`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.continuous_slice.{u_1} {Λ : Type u_1} [TopologicalSpace Λ]
  [MeasurableSpace Λ] {ρ : MeasureTheory.Measure Λ} {φ : Λ → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (h : PhyslibColdAtoms.Scattering.IsPairWave ρ φ) (P : Λ) : Continuous (φ P)
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsPairWave ρ φ`

### `PhyslibColdAtoms.Scattering.LongTail.continuous_out`

In a sharp direction the outgoing amplitude is continuous in the total momentum.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.continuous_out.{u_1} {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) {Λ : Type u_1}
  [TopologicalSpace Λ] [FirstCountableTopology Λ] [LocallyCompactSpace Λ] [MeasurableSpace Λ]
  {ρ : MeasureTheory.Measure Λ} {φ : Λ → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (h : PhyslibColdAtoms.Scattering.IsPairWave ρ φ) {k : ℝ} (hk : 0 < k)
  (n : ↑PhyslibColdAtoms.Scattering.Direction) : Continuous fun P => L.outMomenta (φ P) (k • ↑n)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `[FirstCountableTopology Λ]`
- `[LocallyCompactSpace Λ]`
- `h : PhyslibColdAtoms.Scattering.IsPairWave ρ φ`
- `hk : 0 < k`

### `PhyslibColdAtoms.Scattering.LongTail.memLp_out`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.memLp_out.{u_1} {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) {Λ : Type u_1}
  [TopologicalSpace Λ] [FirstCountableTopology Λ] [LocallyCompactSpace Λ] [MeasurableSpace Λ]
  [OpensMeasurableSpace Λ] {ρ : MeasureTheory.Measure Λ}
  {φ : Λ → PhyslibColdAtoms.Scattering.Space3 → ℂ} (h : PhyslibColdAtoms.Scattering.IsPairWave ρ φ)
  {k : ℝ} (hk : 0 < k) (n : ↑PhyslibColdAtoms.Scattering.Direction) :
  MeasureTheory.MemLp (fun P => L.outMomenta (φ P) (k • ↑n)) 2 ρ
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `[FirstCountableTopology Λ]`
- `[LocallyCompactSpace Λ]`
- `[OpensMeasurableSpace Λ]`
- `h : PhyslibColdAtoms.Scattering.IsPairWave ρ φ`
- `hk : 0 < k`

### `PhyslibColdAtoms.Scattering.LongTail.pair_chsh_small`

**Small selections in two directions**, for a pair whose total and relative momentum may be correlated: `S` comes as
close as one likes to `2√2` times the contrast of the amplitudes `P ↦ φ_out(P, kn)` and `P ↦ φ_out(P, kn')`.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.pair_chsh_small.{u_1}
  {L : PhyslibColdAtoms.Scattering.LongTail} {c D R : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) {Λ : Type u_1} [TopologicalSpace Λ]
  [MeasurableSpace Λ] [OpensMeasurableSpace Λ] {ρ : MeasureTheory.Measure Λ}
  {φ : Λ → PhyslibColdAtoms.Scattering.Space3 → ℂ} (h : PhyslibColdAtoms.Scattering.IsPairWave ρ φ)
  (hc : 0 < c) {k : ℝ} (hk : 0 < k) {n n' : ↑PhyslibColdAtoms.Scattering.Direction}
  (h0 :
    0 <
      PhyslibColdAtoms.Scattering.branchWeight ρ (fun P => L.outMomenta (φ P) (k • ↑n)) fun P =>
        L.outMomenta (φ P) (k • ↑n'))
  {δ : ℝ} (hδ : 0 < δ) :
  ∃ η₀ > 0,
    ∀ η ∈ Set.Ioo 0 η₀,
      ∃ α,
        ∀ᶠ (t : ℝ) in Filter.atTop,
          (2 * √2 *
                PhyslibColdAtoms.Scattering.visibility ρ (fun P => L.outMomenta (φ P) (k • ↑n))
                  fun P => L.outMomenta (φ P) (k • ↑n')) -
              δ <
            PhyslibColdAtoms.Scattering.pairCHSH ρ c t
              (fun P =>
                ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD hc t)
                      (MeasureTheory.MemLp.toLp (φ P) ⋯)))
              (k • ↑n) (k • ↑n') (Metric.ball 0 η) α (α + Real.pi / 2) (3 * Real.pi / 4)
              (5 * Real.pi / 4)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `[OpensMeasurableSpace Λ]`
- `h : PhyslibColdAtoms.Scattering.IsPairWave ρ φ`
- `hc : 0 < c`
- `hk : 0 < k`
- `h0 : 0 < PhyslibColdAtoms.Scattering.branchWeight ρ (fun P => L.outMomenta (φ P) (k • ↑n)) fun P => L.outMomenta (φ P) (k • ↑n')`
- `hδ : 0 < δ`

## C. Slow pairs

### `PhyslibColdAtoms.Scattering.SixTail.pair_chsh_near_max`

**Slow pairs with any correlation of total and relative momentum.** At low energy the scattered atoms have the same
amplitude in all directions for each total momentum `P`, so the correlation costs nothing by itself. Only the beam's own
atoms in the two directions matter: if their number is at most `β²` times the number of scattered atoms there,
`(k|a|/2π)² ∫ |∫ φ(P, ke) dΩ(e)|² dP`, both summed over `P`, a slow enough pair gives
`S > 2√2 (1 - 2β²/(1 - β)²) - δ`.

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.pair_chsh_near_max {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R κ : ℝ} (H : PhyslibColdAtoms.Scattering.SixTail L D R κ) (h0 : L.outerSin 0 ≠ 0)
  (ha : L.scatteringLength ≠ 0) (A : ℝ) {β δ : ℝ} (hβ : 0 ≤ β) (hβ1 : β < 1) (hδ : 0 < δ) :
  ∃ k₀ > 0,
    ∀ {Λ : Type} [inst : TopologicalSpace Λ] [FirstCountableTopology Λ] [LocallyCompactSpace Λ]
      [inst_3 : MeasurableSpace Λ] [OpensMeasurableSpace Λ] {ρ : MeasureTheory.Measure Λ}
      {φ : Λ → PhyslibColdAtoms.Scattering.Space3 → ℂ} {c : ℝ}
      (h : PhyslibColdAtoms.Scattering.IsPairWave ρ φ) (hc : 0 < c),
      ∀ k ∈ Set.Ioo 0 k₀,
        0 <
            ∫ (P : Λ),
              ‖∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
                    φ P (k • ↑e) ∂PhyslibColdAtoms.Scattering.solidAngle‖ ^
                2 ∂ρ →
          (∀ (P : Λ),
              ∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
                  ‖φ P (k • ↑e)‖ ∂PhyslibColdAtoms.Scattering.solidAngle ≤
                A *
                  ‖∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
                      φ P (k • ↑e) ∂PhyslibColdAtoms.Scattering.solidAngle‖) →
            ∀ (n n' : ↑PhyslibColdAtoms.Scattering.Direction),
              ∫ (P : Λ), ‖φ P (k • ↑n)‖ ^ 2 ∂ρ ≤
                  (β * (k / (2 * Real.pi) * |L.scatteringLength|)) ^ 2 *
                    ∫ (P : Λ),
                      ‖∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
                            φ P (k • ↑e) ∂PhyslibColdAtoms.Scattering.solidAngle‖ ^
                        2 ∂ρ →
                ∫ (P : Λ), ‖φ P (k • ↑n')‖ ^ 2 ∂ρ ≤
                    (β * (k / (2 * Real.pi) * |L.scatteringLength|)) ^ 2 *
                      ∫ (P : Λ),
                        ‖∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
                              φ P (k • ↑e) ∂PhyslibColdAtoms.Scattering.solidAngle‖ ^
                          2 ∂ρ →
                  ∃ η₀ > 0,
                    ∀ η ∈ Set.Ioo 0 η₀,
                      ∃ α,
                        ∀ᶠ (t : ℝ) in Filter.atTop,
                          2 * √2 * (1 - 2 * β ^ 2 / (1 - β) ^ 2) - δ <
                            PhyslibColdAtoms.Scattering.pairCHSH ρ c t
                              (fun P =>
                                ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight ⋯ ⋯ hc t)
                                      (MeasureTheory.MemLp.toLp (φ P) ⋯)))
                              (k • ↑n) (k • ↑n') (Metric.ball 0 η) α (α + Real.pi / 2)
                              (3 * Real.pi / 4) (5 * Real.pi / 4)
```

Hypotheses:

- `H : PhyslibColdAtoms.Scattering.SixTail L D R κ`
- `h0 : L.outerSin 0 ≠ 0`
- `ha : L.scatteringLength ≠ 0`
- `hβ : 0 ≤ β`
- `hβ1 : β < 1`
- `hδ : 0 < δ`
