# Several colliding pairs in each trial

Module `PhyslibColdAtoms.Scattering.SeveralPairsBell`, source [`PhyslibColdAtoms/Scattering/SeveralPairsBell.lean`](../../../PhyslibColdAtoms/Scattering/SeveralPairsBell.lean).

## Key results

* `LongTail.exists_isWaveOfPair` : the wave of a colliding pair as one function of the momenta of its two atoms.
* `LongTail.trueShare_wave_ge` : the chance to find a pair in the selected momenta.
* `LongTail.eventually_trial` : **a few pairs in each trial are nearly as good as one**, for any detectors and laser phases.
* `SixTail.trial_two_gaussian_near_max` : **`S > 2√2 - δ` from the mean counts of whole trials** for two Gaussian atoms.

## Hypotheses

Those of `TrialBell` and `CrossedGaussianBell`. How few pairs are few enough depends on the size of the selections, and the number given
here is far from the best one. `trialCHSH_ge` has the bound for a known ratio of accidental to true coincidences.

### `PhyslibColdAtoms.Scattering.LongTail.exists_isWaveOfPair`

**The wave of a colliding pair in the momenta of both atoms exists**, as one function that can be measured in both together.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.exists_isWaveOfPair {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (M : PhyslibColdAtoms.Scattering.TwoMasses)
  {F : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hF : Continuous F) (t : ℝ) :
  ∃ Φ,
    PhyslibColdAtoms.Scattering.IsWaveOfPair M t
      (fun P => ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD ⋯ t) (F P))) Φ
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hF : Continuous F`

### `PhyslibColdAtoms.Scattering.LongTail.lintegral_wave`

Its number of pairs.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.lintegral_wave {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (M : PhyslibColdAtoms.Scattering.TwoMasses)
  {F : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume) {t : ℝ}
  {Φ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hΦ :
    PhyslibColdAtoms.Scattering.IsWaveOfPair M t
      (fun P => ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD ⋯ t) (F P))) Φ) :
  ∫⁻ (y : PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3),
      PhyslibColdAtoms.Scattering.density Φ y.1 y.2 =
    ENNReal.ofReal (∫ (P : PhyslibColdAtoms.Scattering.Space3), ‖F P‖ ^ 2)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume`
- `hΦ : PhyslibColdAtoms.Scattering.IsWaveOfPair M t (fun P => ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD ⋯ t) (F P))) Φ`

### `PhyslibColdAtoms.Scattering.LongTail.trueShare_wave_ge`

The chance to find a pair in one of the four combinations is at least the one for the Bell pairs.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.trueShare_wave_ge {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (M : PhyslibColdAtoms.Scattering.TwoMasses)
  {F : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hF : Continuous F) (hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume)
  {t : ℝ} {Φ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hΦ :
    PhyslibColdAtoms.Scattering.IsWaveOfPair M t
      (fun P => ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD ⋯ t) (F P))) Φ)
  (p p' : PhyslibColdAtoms.Scattering.Space3) {W V : Set PhyslibColdAtoms.Scattering.Space3}
  (hW : MeasurableSet W) (hV : MeasurableSet V)
  (hN : 0 < ∫ (P : PhyslibColdAtoms.Scattering.Space3), ‖F P‖ ^ 2) :
  ENNReal.ofReal
      ((∫ (P : PhyslibColdAtoms.Scattering.Space3), ‖F P‖ ^ 2)⁻¹ *
        ∫ (P : PhyslibColdAtoms.Scattering.Space3) in W,
          PhyslibColdAtoms.Scattering.selWeight p p' V
            ↑↑(PhyslibColdAtoms.Scattering.LongTail.settled hR hD ⋯ t (F P))) ≤
    PhyslibColdAtoms.Scattering.trueShare (PhyslibColdAtoms.Scattering.density Φ) p p'
      (M.selected W V)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hF : Continuous F`
- `hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume`
- `hΦ : PhyslibColdAtoms.Scattering.IsWaveOfPair M t (fun P => ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD ⋯ t) (F P))) Φ`
- `hW : MeasurableSet W`
- `hV : MeasurableSet V`
- `hN : 0 < ∫ (P : PhyslibColdAtoms.Scattering.Space3), ‖F P‖ ^ 2`

### `PhyslibColdAtoms.Scattering.LongTail.accidentalShare_le`

Two atoms of different pairs are found in one of the four combinations with a chance of at most four.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.accidentalShare_le
  {Φ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  [MeasureTheory.IsProbabilityMeasure
      (PhyslibColdAtoms.Scattering.momentumLaw (PhyslibColdAtoms.Scattering.density Φ))]
  (p p' : PhyslibColdAtoms.Scattering.Space3)
  (E : Set (PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3)) :
  PhyslibColdAtoms.Scattering.accidentalShare (PhyslibColdAtoms.Scattering.density Φ) p p' E ≤ 4
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure (PhyslibColdAtoms.Scattering.momentumLaw (PhyslibColdAtoms.Scattering.density Φ))]`

### `PhyslibColdAtoms.Scattering.LongTail.few_pairs`

The numbers of `eventually_trial`.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.few_pairs {S s «δ» r : ℝ} (hs : s < S) (hs4 : s ≤ 4)
  (hδ : 0 < «δ») (hr0 : 0 ≤ r) (hr : r ≤ «δ» / 8) : s - «δ» < (S - 4 * r) / (1 + r)
```

Hypotheses:

- `hs : s < S`
- `hs4 : s ≤ 4`
- `hδ : 0 < «δ»`
- `hr0 : 0 ≤ r`
- `hr : r ≤ «δ» / 8`

### `PhyslibColdAtoms.Scattering.LongTail.eventually_trial`

**A few pairs in each trial are nearly as good as one**, long after the collision, for any laser phases, any efficiencies of the
detectors and any distribution of the number of pairs.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.eventually_trial {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (M : PhyslibColdAtoms.Scattering.TwoMasses)
  {F : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hF : Continuous F) (hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume)
  {P₀ p p' : PhyslibColdAtoms.Scattering.Space3} {w η : ℝ} (hq₁ : 2 * (M.μ₁ * w + η) ≤ ‖p' - p‖)
  (hq₂ : 2 * (M.μ₂ * w + η) ≤ ‖p' - p‖)
  (held :
    0 <
      ∫ (P : PhyslibColdAtoms.Scattering.Space3) in Metric.ball P₀ w,
        PhyslibColdAtoms.Scattering.selWeight p p' (Metric.ball 0 η)
          ↑↑((PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) (F P)))
  {«δ» : ℝ} (hδ : 0 < «δ») :
  ∃ g₀ > 0,
    ∀ᶠ (t : ℝ) in Filter.atTop,
      ∀ (Φ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ),
        PhyslibColdAtoms.Scattering.IsWaveOfPair M t
            (fun P => ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD ⋯ t) (F P))) Φ →
          ∀ (ρ : MeasureTheory.Measure ℕ),
            PhyslibColdAtoms.Scattering.meanPairs ρ ≠ 0 →
              PhyslibColdAtoms.Scattering.meanPairs ρ ≠ ⊤ →
                PhyslibColdAtoms.Scattering.meanOthers ρ ≤
                    ENNReal.ofReal g₀ * PhyslibColdAtoms.Scattering.meanPairs ρ →
                  ∀ (e₁ e₂ : ENNReal),
                    e₁ ≠ 0 →
                      e₁ ≠ ⊤ →
                        e₂ ≠ 0 →
                          e₂ ≠ ⊤ →
                            ∀ (B : PhyslibColdAtoms.Scattering.PulseSequence M)
                              (T₁ T₂ a₀ a₁ b₀ b₁ s : ℝ),
                              s ≤ 4 →
                                s <
                                    PhyslibColdAtoms.Scattering.windowCHSH M B (Metric.ball P₀ w) P₀
                                      t T₁ T₂
                                      (fun P =>
                                        ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD ⋯ t)
                                              (F P)))
                                      p p' (Metric.ball 0 η) a₀ a₁ b₀ b₁ →
                                  s - «δ» <
                                    PhyslibColdAtoms.Scattering.trialCHSH M B ρ e₁ e₂ P₀ w η t T₁ T₂
                                      Φ p p' a₀ a₁ b₀ b₁
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hF : Continuous F`
- `hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume`
- `hq₁ : 2 * (M.μ₁ * w + η) ≤ ‖p' - p‖`
- `hq₂ : 2 * (M.μ₂ * w + η) ≤ ‖p' - p‖`
- `held : 0 < ∫ (P : PhyslibColdAtoms.Scattering.Space3) in Metric.ball P₀ w, PhyslibColdAtoms.Scattering.selWeight p p' (Metric.ball 0 η) ↑↑((PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) (F P))`
- `hδ : 0 < «δ»`

### `PhyslibColdAtoms.Scattering.SixTail.trial_two_gaussian_near_max`

**Trials with several pairs of Gaussian atoms and detectors that miss some of them reach `2√2`.** In `window_two_gaussian_chsh_near_max`
each trial holds one pair. Here it holds any number of independent pairs with the distribution `ρ`, each atom is registered with the
probability `e₁` or `e₂`, and `S` comes from the mean numbers of coincidences, the accidental ones between atoms of different pairs
included. If the mean of `n(n - 1)` is below `g₀` times the mean of `n`, then `S > 2√2 - δ`. The radius of the window is at most half the
momentum of the lasers, so that no atom counts in two selections. The four laser beams may have
a profile, so that **each path of an atom sees its own strength**. For every pair in the window the pulses are short, have areas close to `π/2` and `π`, and
nearly equal splitting pulses (`PulseErrors.small`). Four Gaussian beams that are much wider than the window and the distance between the two paths are an example
(`BraggBeams.exists_wide_enough`).

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.trial_two_gaussian_near_max
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R κ₀ : ℝ}
  (H : PhyslibColdAtoms.Scattering.SixTail L D R κ₀) (h0 : L.outerSin 0 ≠ 0)
  (ha : L.scatteringLength ≠ 0) {«δ» : ℝ} (hδ : 0 < «δ») :
  ∃ k₀ > 0,
    ∀ k ∈ Set.Ioo 0 k₀,
      ∀ (M : PhyslibColdAtoms.Scattering.TwoMasses) {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂)
        (q₁ q₂ x₁ x₂ : PhyslibColdAtoms.Scattering.Space3)
        (n₀ n n' : ↑PhyslibColdAtoms.Scattering.Direction) {w : ℝ},
        0 < w →
          M.μ₂ • q₁ - M.μ₁ • q₂ = k • ↑n₀ →
            n ≠ n₀ →
              n' ≠ n₀ →
                n ≠ n' →
                  (x₁ ≠ x₂ → w < k) →
                    2 * w ≤ ‖k • ↑n' - k • ↑n‖ →
                      ∃ D₀ > 0,
                        ∃ l₀ > 0,
                          ∀ {l : ℝ} (hl : 0 < l),
                            l₀ < l →
                              ∃ V₀ ∈ Set.Ioo 0 (3 / 20),
                                ∀ (u χ : ℝ) {r₀ : ℝ},
                                  0 < r₀ →
                                    ∀ (T₁ T₂ : ℝ),
                                      |T₁ - T₂| < D₀ →
                                        ∃ η₀ > 0,
                                          ∀ η ∈ Set.Ioo 0 η₀,
                                            ∃ g₀ > 0,
                                              ∃ α,
                                                ∀ᶠ (t : ℝ) in Filter.atTop,
                                                  ∀
                                                    (Φ :
                                                      PhyslibColdAtoms.Scattering.Space3 →
                                                        PhyslibColdAtoms.Scattering.Space3 → ℂ),
                                                    PhyslibColdAtoms.Scattering.IsWaveOfPair M t
                                                        (fun P =>
                                                          ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight
                                                                  ⋯ ⋯ ⋯ t)
                                                                (MeasureTheory.MemLp.toLp
                                                                  (PhyslibColdAtoms.Scattering.twoAtomsAt
                                                                    (l * s₁) (l * s₂) M.μ₁ M.μ₂ q₁
                                                                    q₂ x₁ x₂ P)
                                                                  ⋯)))
                                                        Φ →
                                                      ∀ (ρ : MeasureTheory.Measure ℕ),
                                                        PhyslibColdAtoms.Scattering.meanPairs ρ ≠
                                                            0 →
                                                          PhyslibColdAtoms.Scattering.meanPairs ρ ≠
                                                              ⊤ →
                                                            PhyslibColdAtoms.Scattering.meanOthers
                                                                  ρ ≤
                                                                ENNReal.ofReal g₀ *
                                                                  PhyslibColdAtoms.Scattering.meanPairs
                                                                    ρ →
                                                              ∀ (e₁ e₂ : ENNReal),
                                                                e₁ ≠ 0 →
                                                                  e₁ ≠ ⊤ → e₂ ≠ 0 → e₂ ≠ ⊤ → ⋯
```

Hypotheses:

- `H : PhyslibColdAtoms.Scattering.SixTail L D R κ₀`
- `h0 : L.outerSin 0 ≠ 0`
- `ha : L.scatteringLength ≠ 0`
- `hδ : 0 < «δ»`
