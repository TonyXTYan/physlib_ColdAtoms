# No bound state without attraction

Module `PhyslibColdAtoms.Scattering.NoBoundState`, source [`PhyslibColdAtoms/Scattering/NoBoundState.lean`](../../../PhyslibColdAtoms/Scattering/NoBoundState.lean).

A radial wave with `u'' = W u` and `W ≥ 0` that vanishes at the core can only grow, so it is square integrable only if
it is zero. The coefficient `W` may jump.

* `RadialSolution.eq_zero_of_nonneg` : **such a wave is zero**.

### `PhyslibColdAtoms.Scattering.RadialSolution.eq_zero_of_nonneg`

**No bound state without attraction.** A solution of `u'' = W u` with `W ≥ 0` that vanishes at the core and is square
integrable is zero.

```lean
theorem PhyslibColdAtoms.Scattering.RadialSolution.eq_zero_of_nonneg {W u p : ℝ → ℝ} {c : ℝ}
  (h : PhyslibColdAtoms.Scattering.RadialSolution W c u p) (hW : ∀ (r : ℝ), c < r → 0 ≤ W r)
  (h0 : Filter.Tendsto u (nhdsWithin c (Set.Ioi c)) (nhds 0))
  (h2 : MeasureTheory.IntegrableOn (fun r => u r ^ 2) (Set.Ioi c) MeasureTheory.volume) {r : ℝ}
  (hr : c < r) : u r = 0
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.RadialSolution W c u p`
- `hW : ∀ (r : ℝ), c < r → 0 ≤ W r`
- `h0 : Filter.Tendsto u (nhdsWithin c (Set.Ioi c)) (nhds 0)`
- `h2 : MeasureTheory.IntegrableOn (fun r => u r ^ 2) (Set.Ioi c) MeasureTheory.volume`
- `hr : c < r`
