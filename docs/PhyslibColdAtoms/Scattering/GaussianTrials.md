# How many pairs a trial may hold, for two Gaussian atoms

Module `PhyslibColdAtoms.Scattering.GaussianTrials`, source [`PhyslibColdAtoms/Scattering/GaussianTrials.lean`](../../../PhyslibColdAtoms/Scattering/GaussianTrials.lean).

## Overview

A trial with several pairs also has accidental coincidences, between atoms of different pairs. `DerivedTrials` bounds what they cost by the chance `a` that two such atoms have offsets that fit together, and the chance `p` that a pair is
selected. This file works both out for two Gaussian atoms that collide. The atoms have the widths `l s₁` and `l s₂`.

The start of the pulses is the whole pair, with the atoms that didn't scatter and those that went elsewhere. Nothing is assumed about them.

The result is `a/p ≤ C/l`. So `S` loses at most `C' g/l` when each pair has `g` other pairs in its trial on average. `C'` depends on the energy, the window of total momenta and the ratio of the widths, but not on `l`, on the size of the
selection or on the pulses. **For any number of pairs there are atoms wide enough for `S` near `2√2`.** `C'` comes from the proof as a product of bounds and isn't worked out as a number.

## Key results

* `LongTail.whole_trials_chsh` : `S` from whole trials, for any pair that collides, with the whole pair at the start of the pulses.
* `SixTail.trials_two_gaussian_chsh_square` : **two Gaussian atoms reach `S > 2√2 - δ - ε - C' g/l` from whole trials.**

## Hypotheses

Those of `SquareBell`, uniformly continuous beams, and pairs that are independent of each other. The window of total momenta is so narrow that no selected atom can have a momentum of the beam.

### `PhyslibColdAtoms.Scattering.LongTail.whole_trials_chsh`

**`S` of colliding pairs from whole trials, with real pulses.** The same as `square_chsh`, with several pairs in each trial. `χ` is the wave of the whole pair at the start of the pulses. `S` loses at most `10 g a / p` to the
accidental coincidences. `p` is the chance that a pair is selected, and `a` the chance that two atoms of different pairs have offsets that fit together, both long after the collision and before the pulses.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.whole_trials_chsh {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  [DecidableEq ρ₁] [DecidableEq ρ₂] {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ}
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (M : PhyslibColdAtoms.Scattering.TwoMasses)
  {F : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hF : Continuous F) (hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume)
  {G : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G)
  (B : PhyslibColdAtoms.Scattering.BraggBeams) (uB : B.Uniform) {C X K Y : ℝ}
  (P₀ : PhyslibColdAtoms.Scattering.Space3) {p p' : PhyslibColdAtoms.Scattering.Space3}
  (hp : p ≠ p') {T₁ T₂ σ ρ₀ ρ' : ℝ} (c₁ : (B.flying₁ M P₀ p p' T₁).Careful r₁ C X K)
  (c₂ : (B.flying₂ M P₀ p p' T₂).Careful r₂ C X K) (X0 : 0 ≤ X) (X1 : X ≤ 1) (Y0 : 0 ≤ Y) {«δ» : ℝ}
  (hδ : 0 < «δ») (hδ' : «δ» ≤ 1 / 5)
  (off : PhyslibColdAtoms.Scattering.offBy C X K Y ^ 2 ≤ «δ» / 50)
  (g₁ : B.lasers.mirror₁.duration ≤ σ) (g₂ : B.lasers.mirror₂.duration ≤ σ)
  (j₁ : ρ₀ ≤ B.lasers.mirror₁.duration + T₁) (j₂ : ρ₀ ≤ B.lasers.mirror₂.duration + T₂)
  (g₃ : B.lasers.mirror₁.duration + T₁ + B.lasers.split₁.duration ≤ ρ')
  (g₄ : B.lasers.mirror₂.duration + T₂ + B.lasers.split₂.duration ≤ ρ') {w η : ℝ} (hw : 0 < w)
  (hη2 : 2 * (w + η) ≤ ‖p' - p‖)
  (mE : MeasurableSet (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)))
  {f :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (hf :
    f = fun i =>
      MeasureTheory.MemLp.toLp
        (PhyslibColdAtoms.Scattering.nearSelected p p'
          (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) G i)
        ⋯)
  (offD :
    ∀ (i : Fin 2 × Fin 2),
      ∀ᵐ (κ :
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3),
        κ ∉ PhyslibColdAtoms.Scattering.bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) →
          ↑↑(f i) κ = 0)
  (f0 : 0 < PhyslibColdAtoms.Scattering.sizeOf₂ f) {t : ℕ → ℝ}
  (ht : Filter.Tendsto t Filter.atTop Filter.atTop)
  {Φ : ℕ → PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hΦ :
    ∀ (n : ℕ),
      PhyslibColdAtoms.Scattering.IsWaveOfPair M (t n)
        (fun P => ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD ⋯ (t n)) (F P))) (Φ n))
  {a₀ a₁ b₀ b₁ : ℝ}
  (two :
    ∀
      {a b :
        ℝ →
          ℝ →
            ℕ →
              ℝ →
                Fin 2 × Fin 2 →
                  ↥(PhyslibColdAtoms.Scattering.Packet
                      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                        PhyslibColdAtoms.Scattering.Space3))},
      (∀ (φ₁ φ₂ : ℝ) (m : ℕ),
          PhyslibColdAtoms.Scattering.PairFlight (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂)
            (t m) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ m) (b φ₁ φ₂ m)) →
        (∀ (φ₁ φ₂ : ℝ) (m : ℕ) (i : Fin 2 × Fin 2),
            ↑↑(a φ₁ φ₂ m 0 i) =ᵐ[MeasureTheory.volume] fun κ =>
              PhyslibQuantumMechanics.Bragg.ph
                  (t m *
                    (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 +
                      ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) *
                PhyslibColdAtoms.Scattering.nearSelected p p'
                  (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) (Φ m) i κ) →
          ∀ᶠ (m : ℕ) in Filter.atTop,
            2 * √2 - «δ» / 5000 <
              PhyslibColdAtoms.Scattering.countCHSH
                (fun φ₁ φ₂ i j =>
                  PhyslibColdAtoms.Scattering.countIn
                    (PhyslibColdAtoms.Scattering.bothIn
                      (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)))
                    (b φ₁ φ₂ m ρ' (i, j)))
                a₀ a₁ b₀ b₁)
  {χ :
    ℕ →
      Fin 2 × Fin 2 →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (start :
    ∀ (m : ℕ) (i : Fin 2 × Fin 2),
      ↑↑(χ m i) =ᵐ[MeasureTheory.volume] fun κ =>
        PhyslibQuantumMechanics.Bragg.ph
            (t m *
              (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) *
          PhyslibColdAtoms.Scattering.nearSelected p p'
            (PhyslibColdAtoms.Scattering.cell M P₀ p p' i) (Φ m) i κ)
  {ε g : ℝ} (ε0 : 0 < ε) (g0 : 0 ≤ g) :
  ∀ᶠ (n : ℕ) in Filter.atTop,
    ∀ {Ω : Type} [inst : MeasurableSpace Ω] (ν : MeasureTheory.Measure Ω)
      [MeasureTheory.IsProbabilityMeasure ν] {d₁ d₂ : ℝ → Ω → PhyslibColdAtoms.Scattering.Drift},
      (∀ (φ₁ φ₂ : ℝ) (ω : Ω),
          ((d₁ φ₁ ω).both (d₂ φ₂ ω)).Within (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) Y) →
        ∀
          {a b :
            ℝ →
              ℝ →
                Ω →
                  ℝ →
                    (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
                      ↥(PhyslibColdAtoms.Scattering.Packet
                          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                            PhyslibColdAtoms.Scattering.Space3))},
          (∀ (φ₁ φ₂ : ℝ) (ω : Ω),
              PhyslibColdAtoms.Scattering.SweptFlight (B.flying₁ M P₀ p p' T₁)
                (B.flying₂ M P₀ p p' T₂) r₁ r₂ ((d₁ φ₁ ω).both (d₂ φ₂ ω)) (t n) σ ρ₀ ρ' φ₁ φ₂
                (a φ₁ φ₂ ω) (b φ₁ φ₂ ω)) →
            (∀ (φ₁ φ₂ : ℝ) (ω : Ω), a φ₁ φ₂ ω 0 = PhyslibColdAtoms.Scattering.extend (χ n)) →
              (∀ (φ₁ φ₂ : ℝ) (i j : Fin 2),
                  MeasureTheory.AEStronglyMeasurable
                    (fun ω =>
                      PhyslibColdAtoms.Scattering.countIn
                        (PhyslibColdAtoms.Scattering.bothIn
                          (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)))
                        (b φ₁ φ₂ ω ρ' (PhyslibColdAtoms.Scattering.rung₂ (i, j))))
                    ν) →
                ∀ (ρ : MeasureTheory.Measure ℕ),
                  PhyslibColdAtoms.Scattering.meanPairs ρ ≠ 0 →
                    PhyslibColdAtoms.Scattering.meanPairs ρ ≠ ⊤ →
                      PhyslibColdAtoms.Scattering.meanOthers ρ ≤
                          ENNReal.ofReal g * PhyslibColdAtoms.Scattering.meanPairs ρ →
                        ∀ (e₁ e₂ : ENNReal),
                          e₁ ≠ 0 →
                            e₁ ≠ ⊤ →
                              e₂ ≠ 0 →
                                e₂ ≠ ⊤ →
                                  2 * √2 - «δ» - ε -
                                      10 * g *
                                          PhyslibColdAtoms.Scattering.accidental
                                            (PhyslibColdAtoms.Scattering.extend
                                              (PhyslibColdAtoms.Scattering.LongTail.wholeFinal hR hD
                                                M hF2 hG P₀ p p'))
                                            (M.selected (Metric.closedBall P₀ w)
                                              (Metric.closedBall 0 η)) /
                                        (PhyslibColdAtoms.Scattering.sizeOf₂ f ^ 2 *
                                          PhyslibColdAtoms.Scattering.sizeOf₂
                                              (PhyslibColdAtoms.Scattering.extend
                                                (PhyslibColdAtoms.Scattering.LongTail.wholeFinal hR
                                                  hD M hF2 hG P₀ p p')) ^
                                            2) <
                                    PhyslibColdAtoms.Scattering.trialS ν ρ e₁ e₂
                                      (fun φ₁ φ₂ ω =>
                                        PhyslibColdAtoms.Scattering.pairLaw r₁ r₂ (b φ₁ φ₂ ω ρ'))
                                      (PhyslibColdAtoms.Scattering.rungSet
                                        (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)))
                                      a₀ a₁ b₀ b₁
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hF : Continuous F`
- `hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume`
- `hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G`
- `uB : B.Uniform`
- `hp : p ≠ p'`
- `c₁ : (B.flying₁ M P₀ p p' T₁).Careful r₁ C X K`
- `c₂ : (B.flying₂ M P₀ p p' T₂).Careful r₂ C X K`
- `X0 : 0 ≤ X`
- `X1 : X ≤ 1`
- `Y0 : 0 ≤ Y`
- `hδ : 0 < «δ»`
- `hδ' : «δ» ≤ 1 / 5`
- `off : PhyslibColdAtoms.Scattering.offBy C X K Y ^ 2 ≤ «δ» / 50`
- `g₁ : B.lasers.mirror₁.duration ≤ σ`
- `g₂ : B.lasers.mirror₂.duration ≤ σ`
- `j₁ : ρ₀ ≤ B.lasers.mirror₁.duration + T₁`
- `j₂ : ρ₀ ≤ B.lasers.mirror₂.duration + T₂`
- `g₃ : B.lasers.mirror₁.duration + T₁ + B.lasers.split₁.duration ≤ ρ'`
- `g₄ : B.lasers.mirror₂.duration + T₂ + B.lasers.split₂.duration ≤ ρ'`
- `hw : 0 < w`
- `hη2 : 2 * (w + η) ≤ ‖p' - p‖`
- `mE : MeasurableSet (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))`
- `hf : f = fun i => MeasureTheory.MemLp.toLp (PhyslibColdAtoms.Scattering.nearSelected p p' (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) G i) ⋯`
- `offD : ∀ (i : Fin 2 × Fin 2), ∀ᵐ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), κ ∉ PhyslibColdAtoms.Scattering.bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) → ↑↑(f i) κ = 0`
- `f0 : 0 < PhyslibColdAtoms.Scattering.sizeOf₂ f`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `hΦ : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.IsWaveOfPair M (t n) (fun P => ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD ⋯ (t n)) (F P))) (Φ n)`
- `two : ∀ {a b : ℝ → ℝ → ℕ → ℝ → Fin 2 × Fin 2 → ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3))}, (∀ (φ₁ φ₂ : ℝ) (m : ℕ), PhyslibColdAtoms.Scattering.PairFlight (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) (t m) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ m) (b φ₁ φ₂ m)) → (∀ (φ₁ φ₂ : ℝ) (m : ℕ) (i : Fin 2 × Fin 2), ↑↑(a φ₁ φ₂ m 0 i) =ᵐ[MeasureTheory.volume] fun κ => PhyslibQuantumMechanics.Bragg.ph (t m * (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) * PhyslibColdAtoms.Scattering.nearSelected p p' (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) (Φ m) i κ) → ∀ᶠ (m : ℕ) in Filter.atTop, 2 * √2 - «δ» / 5000 < PhyslibColdAtoms.Scattering.countCHSH (fun φ₁ φ₂ i j => PhyslibColdAtoms.Scattering.countIn (PhyslibColdAtoms.Scattering.bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) (b φ₁ φ₂ m ρ' (i, j))) a₀ a₁ b₀ b₁`
- `start : ∀ (m : ℕ) (i : Fin 2 × Fin 2), ↑↑(χ m i) =ᵐ[MeasureTheory.volume] fun κ => PhyslibQuantumMechanics.Bragg.ph (t m * (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) * PhyslibColdAtoms.Scattering.nearSelected p p' (PhyslibColdAtoms.Scattering.cell M P₀ p p' i) (Φ m) i κ`
- `ε0 : 0 < ε`
- `g0 : 0 ≤ g`

### `PhyslibColdAtoms.Scattering.SixTail.trials_two_gaussian_chsh_square`

**Two Gaussian atoms reach `S > 2√2 - δ - ε - C' g/l` from whole trials with real pulses.** Each trial holds any number of independent pairs, with the distribution `ρ`. All of them obey the equation of motion in the same laser beams, whose
phases wander, for each kind of atom in a way of its own that may differ from trial to trial (`ω`). The detectors register an atom with the probability `e₁` or `e₂`, and `S` comes from the mean numbers of coincidences, the accidental ones
between atoms of different pairs included. The pulses change the amplitudes by at most the part `offBy C X K Y`, whose square may be up to `δ/50`.

The pulses start with the whole pair `χ'` after the collision. `g` bounds the mean of `n(n - 1)` divided by the mean of `n`, the mean number of other pairs that a pair has in its trial. `l` gives the widths `l s₁` and `l s₂` of the atoms, and `C'`
doesn't depend on `l`, on the size `η` of the selection or on the pulses.

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.trials_two_gaussian_chsh_square
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R κ₀ : ℝ}
  (H : PhyslibColdAtoms.Scattering.SixTail L D R κ₀) (h0 : L.outerSin 0 ≠ 0)
  (ha : L.scatteringLength ≠ 0) {«δ» : ℝ} (hδ : 0 < «δ») (hδ' : «δ» ≤ 1 / 5) :
  ∃ ε₀ > 0,
    ∃ k₀ > 0,
      ∀ k ∈ Set.Ioo 0 k₀,
        ∀ (M : PhyslibColdAtoms.Scattering.TwoMasses) {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂)
          (q₁ q₂ x₁ x₂ : PhyslibColdAtoms.Scattering.Space3)
          (n₀ n n' : ↑PhyslibColdAtoms.Scattering.Direction) {w : ℝ},
          0 < w →
            2 * w < ‖k • ↑n' - k • ↑n‖ →
              M.μ₂ • q₁ - M.μ₁ • q₂ = k • ↑n₀ →
                w < ‖k • ↑n - k • ↑n₀‖ →
                  w < ‖k • ↑n' - k • ↑n₀‖ →
                    (x₁ ≠ x₂ → w < k) →
                      ∃ C',
                        0 ≤ C' ∧
                          ∃ D₀ > 0,
                            ∃ l₀ > 0,
                              ∀ {l : ℝ} (hl : 0 < l),
                                l₀ < l →
                                  ∀ (E : PhyslibColdAtoms.Scattering.PulseErrors),
                                    E.cost (M.ħ * ‖k • ↑n' - k • ↑n‖ * w / M.total) ≤ ε₀ →
                                      E.mismatch ^ 2 ≤ ε₀ →
                                        ∀ (χ : ℝ) {r₀ : ℝ},
                                          0 < r₀ →
                                            ∀ (T₁ T₂ : ℝ),
                                              |T₁ - T₂| < D₀ →
                                                ∃ η₀ > 0,
                                                  ∀ η ∈ Set.Ioo 0 η₀,
                                                    ∃ α,
                                                      ∀ ε > 0,
                                                        ∀ g ≥ 0,
                                                          ∀
                                                            (B :
                                                              PhyslibColdAtoms.Scattering.BraggBeams),
                                                            B.Uniform →
                                                              (B.sequence M).Fits E χ (q₁ + q₂)
                                                                  (k • ↑n) (k • ↑n')
                                                                  (Metric.ball (q₁ + q₂) w) r₀ →
                                                                ∀ {ρ₁ ρ₂ : Type} [inst : Fintype ρ₁]
                                                                  [inst_1 : Fintype ρ₂], ⋯
```

Hypotheses:

- `H : PhyslibColdAtoms.Scattering.SixTail L D R κ₀`
- `h0 : L.outerSin 0 ≠ 0`
- `ha : L.scatteringLength ≠ 0`
- `hδ : 0 < «δ»`
- `hδ' : «δ» ≤ 1 / 5`
