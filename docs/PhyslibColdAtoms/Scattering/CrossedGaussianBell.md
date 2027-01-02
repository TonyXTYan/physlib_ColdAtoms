# The Bell test on two Gaussian atoms with every pair that the detectors see

Module `PhyslibColdAtoms.Scattering.CrossedGaussianBell`, source [`PhyslibColdAtoms/Scattering/CrossedGaussianBell.lean`](../../../PhyslibColdAtoms/Scattering/CrossedGaussianBell.lean).

## Overview

Two Gaussian atoms collide, fly apart, and meet Bragg pulses of any shape, from laser
beams with a profile, which may have another strength on each path of an atom. The first atom is found near `kn` or `kn'`, the second near `-kn` or
`-kn'`, and all four combinations count. The total momentum lies in a window `|P - P₀| < w`. A crossed pair has a relative momentum
inside the sphere `|K| = k`, so energy conservation makes it rare. The atoms may start about any two places, so that they pass each other
at a distance or come at different times. That makes the scattered atoms rarer, and the two directions still get the same amplitude.

## Key results

* `flight_numbers`, `exists_turnPrice_le` : what two delays of the splitting pulses cost, for small selections.
* `SixTail.window_chsh_near_max` : slow pairs with any correlation of total and relative momentum.
* `SixTail.window_two_gaussian_chsh` : **the bound on `S`**, with selections that hold some Bell pairs, for two Gaussian atoms of any masses and widths. The splitting pulses come `T₁`
  and `T₂` later than at equal times of flight, and only `(T₁ - T₂)²` has a price. The distance between the places of the two atoms
  only enters the conditions for `β` and `γ`, by a factor `1 - ν`.
* `SixTail.window_two_gaussian_chsh_common` : **a common delay costs nothing**.
* `SixTail.window_two_gaussian_chsh_equal` : for two equal splitting pulses,
  `S > 2√2(1 - 2β²/(1 - β)²) - (1 + τ)((1 + β)/(1 - β))² cost(d) - (9 + 20/τ)(γ/(1 - β))² - δ`, with the largest Doppler shift `d` in the window and
  the cost of the pulses from `PulseErrors.cost`. **The areas of the pulses may be wrong, and by another amount for each atom.**
* `SixTail.window_two_gaussian_chsh_durations` : the same bound from the errors of the areas and the mean square durations of the pulses, for every shape.
* `SixTail.window_two_gaussian_chsh_near_max` : **`S > 2√2 - δ`** for slow pairs, narrow spreads of momenta, good enough pulses and
  nearly equal delays, for any window, and for any two places if the window is narrower than `k`.
* `SixTail.window_two_gaussian_chsh_drift` : the same when the beams change from trial to trial.

## Hypotheses

Those of `CrossedCollision` and `TwoGaussians`. The lasers are on resonance for the
mean total momentum, and the selections are small. Each bound holds for all beams with the same laser phase whose errors stay below one list
`PulseErrors`, from one time `t` on, so the beams may also change with `t`. The delays stay the same while the time `t` of the mirror pulses grows. The numbers
are not the best ones.

### `PhyslibColdAtoms.Scattering.cross_numbers`

What the crossed pairs cost, in numbers.

```lean
theorem PhyslibColdAtoms.Scattering.cross_numbers {τ β γ u I w Z : ℝ} (hτ : 0 < τ) (hβ1 : β < 1)
  (hu : 0 < u) (hI : 0 < I) (hw : 2 * (20 / 21 * (1 - β) * u) ^ 2 * I ≤ w)
  (hZ : Z = 2 * (22 / 21 * γ * u) ^ 2 * I) :
  (4 + 16 / τ + 2 * √2) * (Z / w) ≤ (9 + 20 / τ) * (γ / (1 - β)) ^ 2
```

Hypotheses:

- `hτ : 0 < τ`
- `hβ1 : β < 1`
- `hu : 0 < u`
- `hI : 0 < I`
- `hw : 2 * (20 / 21 * (1 - β) * u) ^ 2 * I ≤ w`
- `hZ : Z = 2 * (22 / 21 * γ * u) ^ 2 * I`

### `PhyslibColdAtoms.Scattering.exists_turnPrice_le`

**The price of the delays for small selections**: only the motion of the centre of mass is left, with the difference of the delays.

```lean
theorem PhyslibColdAtoms.Scattering.exists_turnPrice_le (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (T₁ T₂ : ℝ) (P₀ q : PhyslibColdAtoms.Scattering.Space3) {κ σ ε : ℝ} (hκ : 0 < κ) (hσ : 0 < σ)
  (hε : 0 < ε) :
  ∃ r > 0,
    ∀ (P x : PhyslibColdAtoms.Scattering.Space3),
      ‖x‖ < r →
        PhyslibColdAtoms.Scattering.turnPrice κ σ (M.flightTurn T₁ T₂ P₀ q P x) ≤
          √2 * 1.005 * (1 + κ) * (1 + 1 / σ) * (T₁ - T₂) ^ 2 * M.centreShift P₀ q P ^ 2 + ε
```

Hypotheses:

- `hκ : 0 < κ`
- `hσ : 0 < σ`
- `hε : 0 < ε`

### `PhyslibColdAtoms.Scattering.flight_numbers`

The last step of the bound in numbers, with the two delays: `x` is the price of the pulses in the moments, and `y` that of the delays.

```lean
theorem PhyslibColdAtoms.Scattering.flight_numbers {u p g «δ» v I x y c d X F F' ω σ τ : ℝ} (hδ : 0 < «δ»)
  (hσ : 0 < σ) (hω : 0 < ω) (hτ : 0 < τ) (hX : 0 ≤ X) (hF0 : 0 ≤ F) (hF : F' ≤ 22 / 21 * F)
  (h1 : u - «δ» / 2 ≤ v) (hy : y = √2 * 1.005 * (1 + ω) * (1 + 1 / σ) * d ^ 2)
  (h2 : I ≤ F' * ((1 + τ) * x + y * X) + ((1 + τ) * c + «δ» / 8))
  (h3 : F' * x + c ≤ p + g + «δ» / 16 / (1 + τ)) :
  u - (1 + τ) * (p + g) - 3 / 2 * (1 + ω) * (1 + 1 / σ) * (F * (d ^ 2 * X)) - «δ» ≤ v - I - «δ» / 8
```

Hypotheses:

- `hδ : 0 < «δ»`
- `hσ : 0 < σ`
- `hω : 0 < ω`
- `hτ : 0 < τ`
- `hX : 0 ≤ X`
- `hF0 : 0 ≤ F`
- `hF : F' ≤ 22 / 21 * F`
- `h1 : u - «δ» / 2 ≤ v`
- `hy : y = √2 * 1.005 * (1 + ω) * (1 + 1 / σ) * d ^ 2`
- `h2 : I ≤ F' * ((1 + τ) * x + y * X) + ((1 + τ) * c + «δ» / 8)`
- `h3 : F' * x + c ≤ p + g + «δ» / 16 / (1 + τ)`

### `PhyslibColdAtoms.Scattering.SixTail.exists_amplitude_le`

At low energy the scattering amplitude is hardly above `|a|` in any direction.

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.exists_amplitude_le {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R κ : ℝ} (H : PhyslibColdAtoms.Scattering.SixTail L D R κ) (h0 : L.outerSin 0 ≠ 0)
  (ha : L.scatteringLength ≠ 0) :
  ∃ k₀ > 0,
    ∀ k ∈ Set.Ioo 0 k₀,
      ∀ (e n : ↑PhyslibColdAtoms.Scattering.Direction),
        ‖L.fullAmplitude k (↑e) n‖ ≤ 22 / 21 * |L.scatteringLength|
```

Hypotheses:

- `H : PhyslibColdAtoms.Scattering.SixTail L D R κ`
- `h0 : L.outerSin 0 ≠ 0`
- `ha : L.scatteringLength ≠ 0`

### `PhyslibColdAtoms.Scattering.SixTail.window_chsh_near_max`

**Slow pairs, real pulses and every pair that the detectors see**, with any correlation of total and relative momentum. The crossed
pairs number at most `γ²` for each scattered pair in the two directions, and `τ` shares the interference between the price of the pulses
and that of the crossed pairs. The splitting pulses come `T₁` and `T₂` too late, and `σ` shares the turn of the phase between the
contrast and a price of its own. `ω` does the same for the mismatch of the two splitting pulses.

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.window_chsh_near_max {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R κ : ℝ} (H : PhyslibColdAtoms.Scattering.SixTail L D R κ) (h0 : L.outerSin 0 ≠ 0)
  (ha : L.scatteringLength ≠ 0) (A : ℝ) {β γ «δ» σ τ ω : ℝ} (hβ : 0 ≤ β) (hβ1 : β < 1)
  (hδ : 0 < «δ») (hω : 0 < ω) (hσ : 0 < σ) (hτ : 0 < τ) :
  ∃ k₀ > 0,
    ∀ {φ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
      (h : PhyslibColdAtoms.Scattering.IsPairWave MeasureTheory.volume φ)
      {W : Set PhyslibColdAtoms.Scattering.Space3},
      MeasurableSet W →
        ∀ k ∈ Set.Ioo 0 k₀,
          0 <
              ∫ (P : PhyslibColdAtoms.Scattering.Space3) in W,
                ‖∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
                      φ P (k • ↑e) ∂PhyslibColdAtoms.Scattering.solidAngle‖ ^
                  2 →
            (∀ᵐ (P : PhyslibColdAtoms.Scattering.Space3) ∂MeasureTheory.volume.restrict W,
                ∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
                    ‖φ P (k • ↑e)‖ ∂PhyslibColdAtoms.Scattering.solidAngle ≤
                  A *
                    ‖∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
                        φ P (k • ↑e) ∂PhyslibColdAtoms.Scattering.solidAngle‖) →
              ∀ (n n' : ↑PhyslibColdAtoms.Scattering.Direction),
                ∫ (P : PhyslibColdAtoms.Scattering.Space3) in W, ‖φ P (k • ↑n)‖ ^ 2 ≤
                    (β * (k / (2 * Real.pi) * |L.scatteringLength|)) ^ 2 *
                      ∫ (P : PhyslibColdAtoms.Scattering.Space3) in W,
                        ‖∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
                              φ P (k • ↑e) ∂PhyslibColdAtoms.Scattering.solidAngle‖ ^
                          2 →
                  ∫ (P : PhyslibColdAtoms.Scattering.Space3) in W, ‖φ P (k • ↑n')‖ ^ 2 ≤
                      (β * (k / (2 * Real.pi) * |L.scatteringLength|)) ^ 2 *
                        ∫ (P : PhyslibColdAtoms.Scattering.Space3) in W,
                          ‖∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
                                φ P (k • ↑e) ∂PhyslibColdAtoms.Scattering.solidAngle‖ ^
                            2 →
                    ∀ (M : PhyslibColdAtoms.Scattering.TwoMasses)
                      (E : PhyslibColdAtoms.Scattering.PulseErrors) (χ : ℝ) {r₀ : ℝ},
                      0 < r₀ →
                        ∀ (T₁ T₂ : ℝ) (P₀ : PhyslibColdAtoms.Scattering.Space3)
                          {b : PhyslibColdAtoms.Scattering.Space3 → ℝ} {d : ℝ},
                          0 ≤ d →
                            (∀ (P K : PhyslibColdAtoms.Scattering.Space3), ‖φ P K‖ ≤ b P) →
                              MeasureTheory.Integrable (fun P => b P ^ 2) MeasureTheory.volume →
                                PhyslibColdAtoms.Scattering.MeanSquareBound
                                    (MeasureTheory.volume.restrict W) φ b k n n'
                                    (M.centreShift P₀ (k • ↑n' - k • ↑n)) (d ^ 2) →
                                  PhyslibColdAtoms.Scattering.MeanSquareBound
                                      (MeasureTheory.volume.restrict W) φ b k n n'
                                      (fun P => M.centreShift P₀ (k • ↑n' - k • ↑n) P ^ 2)
                                      (3 * (d ^ 2) ^ 2) →
                                    (∀ ζ > 0,
                                        ∃ r > 0,
                                          ∀ (x : PhyslibColdAtoms.Scattering.Space3),
                                            ‖x‖ < r →
                                              ∫ (P : PhyslibColdAtoms.Scattering.Space3) in W,
                                                  ‖L.outMomenta (φ (P - (k • ↑n' - k • ↑n)))
                                                          (PhyslibColdAtoms.Scattering.crossPoint M
                                                              (k • ↑n) (k • ↑n') +
                                                            x)‖ ^
                                                      2 +
                                                    ‖L.outMomenta (φ (P + (k • ↑n' - k • ↑n)))
                                                          (PhyslibColdAtoms.Scattering.crossPoint M
                                                              (k • ↑n') (k • ↑n) +
                                                            x)‖ ^
                                                      2 ≤
                                                (2 *
                                                      (22 / 21 * γ *
                                                          (k / (2 * Real.pi) *
                                                            |L.scatteringLength|)) ^
                                                        2 *
                                                    ∫ (P : PhyslibColdAtoms.Scattering.Space3) in W,
                                                      ‖∫ (e :
                                                            ↑PhyslibColdAtoms.Scattering.Direction),
                                                            φ P
                                                              (k •
                                                                ↑e) ∂PhyslibColdAtoms.Scattering.solidAngle‖ ^
                                                        2) +
                                                  ζ) →
                                      ∃ η₀ > 0,
                                        ∀ η ∈ Set.Ioo 0 η₀,
                                          0 <
                                              ∫ (P : PhyslibColdAtoms.Scattering.Space3) in W,
                                                PhyslibColdAtoms.Scattering.selWeight (k • ↑n)
                                                  (k • ↑n') (Metric.ball 0 η) (L.outMomenta (φ P)) ∧
                                            ∃ α,
                                              ∀ᶠ (t : ℝ) in Filter.atTop,
                                                ∀ (B : PhyslibColdAtoms.Scattering.PulseSequence M),
                                                  B.Fits E χ P₀ (k • ↑n) (k • ↑n') W r₀ →
                                                    2 * √2 *
                                                                (1 -
                                                                  (1 + (ω + σ + ω * σ)) *
                                                                    (2 * β ^ 2 / (1 - β) ^ 2)) -
                                                              (1 + τ) *
                                                                (((1 + β) / (1 - β)) ^ 2 *
                                                                    E.cost d +
                                                                  3 / 2 * (1 + 1 / ω) *
                                                                    E.mismatch ^ 2) -
                                                            3 / 2 * (1 + ω) * (1 + 1 / σ) *
                                                              (((1 + β) / (1 - β)) ^ 2 *
                                                                ((T₁ - T₂) ^ 2 * d ^ 2)) -
                                                          (9 + 20 / τ) * (γ / (1 - β)) ^ 2 -
                                                        «δ» <
                                                      PhyslibColdAtoms.Scattering.windowCHSH M B W
                                                        P₀ t T₁ T₂
                                                        (fun P =>
                                                          ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight
                                                                  ⋯ ⋯ ⋯ t)
                                                                (MeasureTheory.MemLp.toLp (φ P) ⋯)))
                                                        (k • ↑n) (k • ↑n') (Metric.ball 0 η) α
                                                        (α + Real.pi / 2) (3 * Real.pi / 4)
                                                        (5 * Real.pi / 4)
```

Hypotheses:

- `H : PhyslibColdAtoms.Scattering.SixTail L D R κ`
- `h0 : L.outerSin 0 ≠ 0`
- `ha : L.scatteringLength ≠ 0`
- `hβ : 0 ≤ β`
- `hβ1 : β < 1`
- `hδ : 0 < «δ»`
- `hω : 0 < ω`
- `hσ : 0 < σ`
- `hτ : 0 < τ`

## B. Two Gaussian atoms

### `PhyslibColdAtoms.Scattering.meanSquareBound_of_le`

A factor that is bounded in the window has a bounded mean there.

```lean
theorem PhyslibColdAtoms.Scattering.meanSquareBound_of_le {W : Set PhyslibColdAtoms.Scattering.Space3}
  (hW : MeasurableSet W)
  {φ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (h : PhyslibColdAtoms.Scattering.IsPairWave MeasureTheory.volume φ)
  {b : PhyslibColdAtoms.Scattering.Space3 → ℝ}
  (hb2 : MeasureTheory.Integrable (fun P => b P ^ 2) MeasureTheory.volume)
  (hφ : ∀ (P K : PhyslibColdAtoms.Scattering.Space3), ‖φ P K‖ ≤ b P) {k : ℝ}
  (n n' : ↑PhyslibColdAtoms.Scattering.Direction) {v : PhyslibColdAtoms.Scattering.Space3 → ℝ}
  (cv : Continuous v) {Y : ℝ} (hv : ∀ P ∈ W, v P ^ 2 ≤ Y)
  (hI :
    MeasureTheory.Integrable
      (fun P =>
        ‖∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
              φ P (k • ↑e) ∂PhyslibColdAtoms.Scattering.solidAngle‖ ^
          2)
      MeasureTheory.volume) :
  PhyslibColdAtoms.Scattering.MeanSquareBound (MeasureTheory.volume.restrict W) φ b k n n' v Y
```

Hypotheses:

- `hW : MeasurableSet W`
- `h : PhyslibColdAtoms.Scattering.IsPairWave MeasureTheory.volume φ`
- `hb2 : MeasureTheory.Integrable (fun P => b P ^ 2) MeasureTheory.volume`
- `hφ : ∀ (P K : PhyslibColdAtoms.Scattering.Space3), ‖φ P K‖ ≤ b P`
- `cv : Continuous v`
- `hv : ∀ P ∈ W, v P ^ 2 ≤ Y`
- `hI : MeasureTheory.Integrable (fun P => ‖∫ (e : ↑PhyslibColdAtoms.Scattering.Direction), φ P (k • ↑e) ∂PhyslibColdAtoms.Scattering.solidAngle‖ ^ 2) MeasureTheory.volume`

### `PhyslibColdAtoms.Scattering.relativeWidthSq_scale`

The width of the relative momentum when both beams are narrowed by the same factor.

```lean
theorem PhyslibColdAtoms.Scattering.relativeWidthSq_scale {s₁ s₂ μ₁ μ₂ l : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂)
  (hμ : μ₁ + μ₂ = 1) (hl : l ≠ 0) :
  PhyslibColdAtoms.Scattering.relativeWidthSq (l * s₁) (l * s₂) μ₁ μ₂ =
    l ^ 2 * PhyslibColdAtoms.Scattering.relativeWidthSq s₁ s₂ μ₁ μ₂
```

Hypotheses:

- `h₁ : 0 < s₁`
- `h₂ : 0 < s₂`
- `hμ : μ₁ + μ₂ = 1`
- `hl : l ≠ 0`

### `PhyslibColdAtoms.Scattering.eventually_narrow`

Narrow beams make the crossed pairs rare.

```lean
theorem PhyslibColdAtoms.Scattering.eventually_narrow {a : ℝ} (ha : 0 < a) {s₁ s₂ μ₁ μ₂ k γ : ℝ}
  (h₁ : 0 < s₁) (h₂ : 0 < s₂) (hμ : μ₁ + μ₂ = 1) (hk0 : 0 < k) (hγ : 0 < γ)
  {K₀ c : PhyslibColdAtoms.Scattering.Space3} (hc : ‖c‖ < k) (hK : ‖K₀‖ = k) :
  ∀ᶠ (l : ℝ) in Filter.atTop,
    2 * (((l * s₁) ^ 2 + (l * s₂) ^ 2) * k ^ 2) *
          Real.exp
            (-(PhyslibColdAtoms.Scattering.relativeWidthSq (l * s₁) (l * s₂) μ₁ μ₂ *
                ‖c - K₀‖ ^ 2)) +
        ((l * s₁) ^ 2 + (l * s₂) ^ 2) /
              PhyslibColdAtoms.Scattering.relativeWidthSq (l * s₁) (l * s₂) μ₁ μ₂ *
            Real.exp
              (-(PhyslibColdAtoms.Scattering.relativeWidthSq (l * s₁) (l * s₂) μ₁ μ₂ *
                  (k - ‖c‖) ^ 2)) *
          (k * a) ≤
      γ * (k * a * (1 - Real.exp (-(4 * (((l * s₁) ^ 2 + (l * s₂) ^ 2) * k ^ 2)))))
```

Hypotheses:

- `ha : 0 < a`
- `h₁ : 0 < s₁`
- `h₂ : 0 < s₂`
- `hμ : μ₁ + μ₂ = 1`
- `hk0 : 0 < k`
- `hγ : 0 < γ`
- `hc : ‖c‖ < k`
- `hK : ‖K₀‖ = k`

### `PhyslibColdAtoms.Scattering.eventually_window`

Narrow beams leave the scattered atoms in any window of the total momentum.

```lean
theorem PhyslibColdAtoms.Scattering.eventually_window {s₁ s₂ μ₁ μ₂ w θ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂)
  (hμ : μ₁ + μ₂ = 1) (hw : 0 < w) (hθ : 0 < θ) :
  ∀ᶠ (l : ℝ) in Filter.atTop,
    2 *
          (((l * s₁) ^ 2 + (l * s₂) ^ 2) /
            PhyslibColdAtoms.Scattering.relativeWidthSq (l * s₁) (l * s₂) μ₁ μ₂) *
        Real.exp (-(((l * s₁) ^ 2 * μ₁ ^ 2 + (l * s₂) ^ 2 * μ₂ ^ 2) * w ^ 2 / 2)) ≤
      θ
```

Hypotheses:

- `h₁ : 0 < s₁`
- `h₂ : 0 < s₂`
- `hμ : μ₁ + μ₂ = 1`
- `hw : 0 < w`
- `hθ : 0 < θ`

### `PhyslibColdAtoms.Scattering.SixTail.exists_cross_near`

The number of crossed pairs of two Gaussian atoms near one point `c`, for small offsets `x`.

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.exists_cross_near {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R κ : ℝ} (H : PhyslibColdAtoms.Scattering.SixTail L D R κ) {k₀ A : ℝ} (hA0 : 0 ≤ A)
  (hA :
    ∀ k ∈ Set.Ioo 0 k₀,
      ∀ (e n : ↑PhyslibColdAtoms.Scattering.Direction), ‖L.fullAmplitude k (↑e) n‖ ≤ A)
  {s₁ s₂ μ₁ μ₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (hμ : μ₁ + μ₂ = 1)
  (q₁ q₂ x₁ x₂ : PhyslibColdAtoms.Scattering.Space3) {k : ℝ} (hk : 0 < k)
  {n₀ : ↑PhyslibColdAtoms.Scattering.Direction} (hq : μ₂ • q₁ - μ₁ • q₂ = k • ↑n₀)
  (W : Set PhyslibColdAtoms.Scattering.Space3) {c : PhyslibColdAtoms.Scattering.Space3}
  (hc : ‖c‖ < k₀) (s : PhyslibColdAtoms.Scattering.Space3) {ζ : ℝ} (hζ : 0 < ζ) :
  ∃ r > 0,
    ∀ (x : PhyslibColdAtoms.Scattering.Space3),
      ‖x‖ < r →
        MeasureTheory.IntegrableOn
            (fun P =>
              ‖L.outMomenta (PhyslibColdAtoms.Scattering.twoAtomsAt s₁ s₂ μ₁ μ₂ q₁ q₂ x₁ x₂ (P + s))
                    (c + x)‖ ^
                2)
            W MeasureTheory.volume ∧
          ∫ (P : PhyslibColdAtoms.Scattering.Space3) in W,
              ‖L.outMomenta (PhyslibColdAtoms.Scattering.twoAtomsAt s₁ s₂ μ₁ μ₂ q₁ q₂ x₁ x₂ (P + s))
                    (c + x)‖ ^
                2 ≤
            PhyslibColdAtoms.Scattering.pairNumber s₁ s₂ μ₁ μ₂ *
                (Real.exp
                      (-(PhyslibColdAtoms.Scattering.relativeWidthSq s₁ s₂ μ₁ μ₂ *
                          ‖c - k • ↑n₀‖ ^ 2)) +
                    A / (2 * PhyslibColdAtoms.Scattering.relativeWidthSq s₁ s₂ μ₁ μ₂ * k) *
                      Real.exp
                        (-(PhyslibColdAtoms.Scattering.relativeWidthSq s₁ s₂ μ₁ μ₂ *
                            (k - ‖c‖) ^ 2))) ^
                  2 +
              ζ
```

Hypotheses:

- `H : PhyslibColdAtoms.Scattering.SixTail L D R κ`
- `hA0 : 0 ≤ A`
- `hA : ∀ k ∈ Set.Ioo 0 k₀, ∀ (e n : ↑PhyslibColdAtoms.Scattering.Direction), ‖L.fullAmplitude k (↑e) n‖ ≤ A`
- `h₁ : 0 < s₁`
- `h₂ : 0 < s₂`
- `hμ : μ₁ + μ₂ = 1`
- `hk : 0 < k`
- `hq : μ₂ • q₁ - μ₁ • q₂ = k • ↑n₀`
- `hc : ‖c‖ < k₀`
- `hζ : 0 < ζ`

### `PhyslibColdAtoms.Scattering.SixTail.window_two_gaussian_chsh`

**The Bell test on two Gaussian atoms with every pair that the detectors see**, for any masses and widths. With `s² = s₁² + s₂²`,
`a = s₁²μ₁² + s₂²μ₂²` and the width of the relative momentum `1/σ² = μ₂²/s₁² + μ₁²/s₂²`:
* the window `|P - P₀| < w` holds the scattered atoms up to the part `θ ≥ 2(s²/σ²) e^{-aw²/2}` of their amplitude;
* the atoms start about any places `x₁`, `x₂`, and the scattered amplitude loses at most the part `ν` to the distance between them, with
  `|x₁ - x₂|² ≤ 2νs²(1 - w/k)` unless `x₁ = x₂`;
* the beam's share in both directions is at most `β`, as in `two_gaussian_chsh`;
* the crossed pairs, at the relative momenta `c = μ₂p + μ₁p'` and `μ₂p' + μ₁p`, have at most the part `γ` of the scattered amplitude. Their
  own part is the one of the beam at `c`, and `(s²/σ²) e^{-σ²(k - |c|)²}` from the collision, with `|c|² = k² - μ₁μ₂|p' - p|²`.

The mirror pulses come a time `t` after the collision, and the splitting pulses `t + T₁` and `t + T₂` after them. A slow enough pair then
gives `S > 2√2(1 - (1 + ω)(1 + σ)2β²/(1 - β)²) - (1 + τ)(((1 + β)/(1 - β))² cost(d) + (3/2)(1 + 1/ω)G²) -
(3/2)(1 + ω)(1 + 1/σ)((1 + β)/(1 - β))²(T₁ - T₂)²d² - (9 + 20/τ)(γ/(1 - β))² - δ`, with the largest Doppler shift `d = ħ|p' - p|w/(m₁ + m₂)` in
the window, the cost of the four pulses from `PulseErrors.cost`, and the mismatch `G = ∫|Ω - Ω'|dt` of the two splitting pulses. **The areas of the pulses may
have any value, and may differ from atom to atom and from path to path.** `E` lists the largest errors of the pulses that the pairs in the window see: a wrong area adds `|cos(A/2)|` to the amplitude that a mirror pulse misses, and `|cos A|` to the bias of a splitting pulse.

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.window_two_gaussian_chsh
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R κ : ℝ}
  (H : PhyslibColdAtoms.Scattering.SixTail L D R κ) (h0 : L.outerSin 0 ≠ 0)
  (ha : L.scatteringLength ≠ 0) {β γ θ «δ» ν σ τ ω : ℝ} (hβ : 0 ≤ β) (hβ1 : β < 1) (hθ1 : θ < 1)
  (hν : 0 ≤ ν) (hν1 : ν < 1) (hδ : 0 < «δ») (hω : 0 < ω) (hσ : 0 < σ) (hτ : 0 < τ) :
  ∃ k₀ > 0,
    ∀ k ∈ Set.Ioo 0 k₀,
      ∀ (M : PhyslibColdAtoms.Scattering.TwoMasses) (E : PhyslibColdAtoms.Scattering.PulseErrors)
        (χ : ℝ) {r₀ : ℝ},
        0 < r₀ →
          ∀ {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂)
            (q₁ q₂ x₁ x₂ : PhyslibColdAtoms.Scattering.Space3)
            (n₀ n n' : ↑PhyslibColdAtoms.Scattering.Direction) {w : ℝ},
            0 < w →
              M.μ₂ • q₁ - M.μ₁ • q₂ = k • ↑n₀ →
                (x₁ ≠ x₂ → ‖x₁ - x₂‖ ^ 2 ≤ 2 * ν * (s₁ ^ 2 + s₂ ^ 2) * (1 - w / k)) →
                  2 *
                          ((s₁ ^ 2 + s₂ ^ 2) /
                            PhyslibColdAtoms.Scattering.relativeWidthSq s₁ s₂ M.μ₁ M.μ₂) *
                        Real.exp (-((s₁ ^ 2 * M.μ₁ ^ 2 + s₂ ^ 2 * M.μ₂ ^ 2) * w ^ 2 / 2)) ≤
                      θ →
                    (∀ m ∈ {n, n'},
                        2 * ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2) *
                            Real.exp
                              (-(PhyslibColdAtoms.Scattering.relativeWidthSq s₁ s₂ M.μ₁ M.μ₂ *
                                    k ^ 2 *
                                  ‖↑m - ↑n₀‖ ^ 2)) ≤
                          β * ((1 - ν) * (1 - θ)) *
                            (k * |L.scatteringLength| *
                              (1 - Real.exp (-(4 * ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2)))))) →
                      (∀
                          c ∈
                            {PhyslibColdAtoms.Scattering.crossPoint M (k • ↑n) (k • ↑n'),
                              PhyslibColdAtoms.Scattering.crossPoint M (k • ↑n') (k • ↑n)},
                          2 * ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2) *
                                Real.exp
                                  (-(PhyslibColdAtoms.Scattering.relativeWidthSq s₁ s₂ M.μ₁ M.μ₂ *
                                      ‖c - k • ↑n₀‖ ^ 2)) +
                              (s₁ ^ 2 + s₂ ^ 2) /
                                    PhyslibColdAtoms.Scattering.relativeWidthSq s₁ s₂ M.μ₁ M.μ₂ *
                                  Real.exp
                                    (-(PhyslibColdAtoms.Scattering.relativeWidthSq s₁ s₂ M.μ₁ M.μ₂ *
                                        (k - ‖c‖) ^ 2)) *
                                (k * |L.scatteringLength|) ≤
                            γ * ((1 - ν) * (1 - θ)) *
                              (k * |L.scatteringLength| *
                                (1 - Real.exp (-(4 * ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2)))))) →
                        ∀ (T₁ T₂ : ℝ),
                          ∃ η₀ > 0,
                            ∀ η ∈ Set.Ioo 0 η₀,
                              0 <
                                  ∫ (P : PhyslibColdAtoms.Scattering.Space3) in
                                    Metric.ball (q₁ + q₂) w,
                                    PhyslibColdAtoms.Scattering.selWeight (k • ↑n) (k • ↑n')
                                      (Metric.ball 0 η)
                                      (L.outMomenta
                                        (PhyslibColdAtoms.Scattering.twoAtomsAt s₁ s₂ M.μ₁ M.μ₂ q₁
                                          q₂ x₁ x₂ P)) ∧
                                ∃ α,
                                  ∀ᶠ (t : ℝ) in Filter.atTop,
                                    ∀ (B : PhyslibColdAtoms.Scattering.PulseSequence M),
                                      B.Fits E χ (q₁ + q₂) (k • ↑n) (k • ↑n')
                                          (Metric.ball (q₁ + q₂) w) r₀ →
                                        2 * √2 *
                                                    (1 -
                                                      (1 + (ω + σ + ω * σ)) *
                                                        (2 * β ^ 2 / (1 - β) ^ 2)) -
                                                  (1 + τ) *
                                                    (((1 + β) / (1 - β)) ^ 2 *
                                                        E.cost
                                                          (M.ħ * ‖k • ↑n' - k • ↑n‖ * w / M.total) +
                                                      3 / 2 * (1 + 1 / ω) * E.mismatch ^ 2) -
                                                3 / 2 * (1 + ω) * (1 + 1 / σ) *
                                                  (((1 + β) / (1 - β)) ^ 2 *
                                                    ((T₁ - T₂) ^ 2 *
                                                      (M.ħ * ‖k • ↑n' - k • ↑n‖ * w / M.total) ^
                                                        2)) -
                                              (9 + 20 / τ) * (γ / (1 - β)) ^ 2 -
                                            «δ» <
                                          PhyslibColdAtoms.Scattering.windowCHSH M B
                                            (Metric.ball (q₁ + q₂) w) (q₁ + q₂) t T₁ T₂
                                            (fun P =>
                                              ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight ⋯ ⋯ ⋯
                                                      t)
                                                    (MeasureTheory.MemLp.toLp
                                                      (PhyslibColdAtoms.Scattering.twoAtomsAt s₁ s₂
                                                        M.μ₁ M.μ₂ q₁ q₂ x₁ x₂ P)
                                                      ⋯)))
                                            (k • ↑n) (k • ↑n') (Metric.ball 0 η) α (α + Real.pi / 2)
                                            (3 * Real.pi / 4) (5 * Real.pi / 4)
```

Hypotheses:

- `H : PhyslibColdAtoms.Scattering.SixTail L D R κ`
- `h0 : L.outerSin 0 ≠ 0`
- `ha : L.scatteringLength ≠ 0`
- `hβ : 0 ≤ β`
- `hβ1 : β < 1`
- `hθ1 : θ < 1`
- `hν : 0 ≤ ν`
- `hν1 : ν < 1`
- `hδ : 0 < «δ»`
- `hω : 0 < ω`
- `hσ : 0 < σ`
- `hτ : 0 < τ`

### `PhyslibColdAtoms.Scattering.SixTail.window_two_gaussian_chsh_common`

**A common delay of both splitting pulses costs nothing**, however long it is: with `T₁ = T₂` the bound is
`S > 2√2(1 - (1 + ω)2β²/(1 - β)²) - (1 + τ)(((1 + β)/(1 - β))² cost(d) + (3/2)(1 + 1/ω)G²) - (9 + 20/τ)(γ/(1 - β))² - δ`. For `T = 0` the two
flights are equally long.

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.window_two_gaussian_chsh_common
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R κ : ℝ}
  (H : PhyslibColdAtoms.Scattering.SixTail L D R κ) (h0 : L.outerSin 0 ≠ 0)
  (ha : L.scatteringLength ≠ 0) {β γ θ «δ» ν τ ω : ℝ} (hβ : 0 ≤ β) (hβ1 : β < 1) (hθ1 : θ < 1)
  (hν : 0 ≤ ν) (hν1 : ν < 1) (hδ : 0 < «δ») (hω : 0 < ω) (hτ : 0 < τ) :
  ∃ k₀ > 0,
    ∀ k ∈ Set.Ioo 0 k₀,
      ∀ (M : PhyslibColdAtoms.Scattering.TwoMasses) (E : PhyslibColdAtoms.Scattering.PulseErrors)
        (χ : ℝ) {r₀ : ℝ},
        0 < r₀ →
          ∀ {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂)
            (q₁ q₂ x₁ x₂ : PhyslibColdAtoms.Scattering.Space3)
            (n₀ n n' : ↑PhyslibColdAtoms.Scattering.Direction) {w : ℝ},
            0 < w →
              M.μ₂ • q₁ - M.μ₁ • q₂ = k • ↑n₀ →
                (x₁ ≠ x₂ → ‖x₁ - x₂‖ ^ 2 ≤ 2 * ν * (s₁ ^ 2 + s₂ ^ 2) * (1 - w / k)) →
                  2 *
                          ((s₁ ^ 2 + s₂ ^ 2) /
                            PhyslibColdAtoms.Scattering.relativeWidthSq s₁ s₂ M.μ₁ M.μ₂) *
                        Real.exp (-((s₁ ^ 2 * M.μ₁ ^ 2 + s₂ ^ 2 * M.μ₂ ^ 2) * w ^ 2 / 2)) ≤
                      θ →
                    (∀ m ∈ {n, n'},
                        2 * ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2) *
                            Real.exp
                              (-(PhyslibColdAtoms.Scattering.relativeWidthSq s₁ s₂ M.μ₁ M.μ₂ *
                                    k ^ 2 *
                                  ‖↑m - ↑n₀‖ ^ 2)) ≤
                          β * ((1 - ν) * (1 - θ)) *
                            (k * |L.scatteringLength| *
                              (1 - Real.exp (-(4 * ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2)))))) →
                      (∀
                          c ∈
                            {PhyslibColdAtoms.Scattering.crossPoint M (k • ↑n) (k • ↑n'),
                              PhyslibColdAtoms.Scattering.crossPoint M (k • ↑n') (k • ↑n)},
                          2 * ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2) *
                                Real.exp
                                  (-(PhyslibColdAtoms.Scattering.relativeWidthSq s₁ s₂ M.μ₁ M.μ₂ *
                                      ‖c - k • ↑n₀‖ ^ 2)) +
                              (s₁ ^ 2 + s₂ ^ 2) /
                                    PhyslibColdAtoms.Scattering.relativeWidthSq s₁ s₂ M.μ₁ M.μ₂ *
                                  Real.exp
                                    (-(PhyslibColdAtoms.Scattering.relativeWidthSq s₁ s₂ M.μ₁ M.μ₂ *
                                        (k - ‖c‖) ^ 2)) *
                                (k * |L.scatteringLength|) ≤
                            γ * ((1 - ν) * (1 - θ)) *
                              (k * |L.scatteringLength| *
                                (1 - Real.exp (-(4 * ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2)))))) →
                        ∀ (T : ℝ),
                          ∃ η₀ > 0,
                            ∀ η ∈ Set.Ioo 0 η₀,
                              0 <
                                  ∫ (P : PhyslibColdAtoms.Scattering.Space3) in
                                    Metric.ball (q₁ + q₂) w,
                                    PhyslibColdAtoms.Scattering.selWeight (k • ↑n) (k • ↑n')
                                      (Metric.ball 0 η)
                                      (L.outMomenta
                                        (PhyslibColdAtoms.Scattering.twoAtomsAt s₁ s₂ M.μ₁ M.μ₂ q₁
                                          q₂ x₁ x₂ P)) ∧
                                ∃ α,
                                  ∀ᶠ (t : ℝ) in Filter.atTop,
                                    ∀ (B : PhyslibColdAtoms.Scattering.PulseSequence M),
                                      B.Fits E χ (q₁ + q₂) (k • ↑n) (k • ↑n')
                                          (Metric.ball (q₁ + q₂) w) r₀ →
                                        2 * √2 * (1 - (1 + ω) * (2 * β ^ 2 / (1 - β) ^ 2)) -
                                                (1 + τ) *
                                                  (((1 + β) / (1 - β)) ^ 2 *
                                                      E.cost
                                                        (M.ħ * ‖k • ↑n' - k • ↑n‖ * w / M.total) +
                                                    3 / 2 * (1 + 1 / ω) * E.mismatch ^ 2) -
                                              (9 + 20 / τ) * (γ / (1 - β)) ^ 2 -
                                            «δ» <
                                          PhyslibColdAtoms.Scattering.windowCHSH M B
                                            (Metric.ball (q₁ + q₂) w) (q₁ + q₂) t T T
                                            (fun P =>
                                              ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight ⋯ ⋯ ⋯
                                                      t)
                                                    (MeasureTheory.MemLp.toLp
                                                      (PhyslibColdAtoms.Scattering.twoAtomsAt s₁ s₂
                                                        M.μ₁ M.μ₂ q₁ q₂ x₁ x₂ P)
                                                      ⋯)))
                                            (k • ↑n) (k • ↑n') (Metric.ball 0 η) α (α + Real.pi / 2)
                                            (3 * Real.pi / 4) (5 * Real.pi / 4)
```

Hypotheses:

- `H : PhyslibColdAtoms.Scattering.SixTail L D R κ`
- `h0 : L.outerSin 0 ≠ 0`
- `ha : L.scatteringLength ≠ 0`
- `hβ : 0 ≤ β`
- `hβ1 : β < 1`
- `hθ1 : θ < 1`
- `hν : 0 ≤ ν`
- `hν1 : ν < 1`
- `hδ : 0 < «δ»`
- `hω : 0 < ω`
- `hτ : 0 < τ`

### `PhyslibColdAtoms.Scattering.SixTail.window_two_gaussian_chsh_equal`

**Two equal splitting pulses**: only the areas of the pulses and the Doppler shift cost something,
`S > 2√2(1 - 2β²/(1 - β)²) - (1 + τ)((1 + β)/(1 - β))² cost(d) - (9 + 20/τ)(γ/(1 - β))² - δ`. For exact areas the cost is
`18d²(τ₁² + τ₂²) + 44d⁴J²` (`BraggLasers.cost_of_exact`, `BraggLasers.cost_errors`), with the `missTime` `τ₁`, `τ₂` of the mirror pulses and the `tipArea` `J` of the splitting pulses.

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.window_two_gaussian_chsh_equal
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R κ : ℝ}
  (H : PhyslibColdAtoms.Scattering.SixTail L D R κ) (h0 : L.outerSin 0 ≠ 0)
  (ha : L.scatteringLength ≠ 0) {β γ θ «δ» ν τ : ℝ} (hβ : 0 ≤ β) (hβ1 : β < 1) (hθ1 : θ < 1)
  (hν : 0 ≤ ν) (hν1 : ν < 1) (hδ : 0 < «δ») (hτ : 0 < τ) :
  ∃ k₀ > 0,
    ∀ k ∈ Set.Ioo 0 k₀,
      ∀ (M : PhyslibColdAtoms.Scattering.TwoMasses) (E : PhyslibColdAtoms.Scattering.PulseErrors),
        E.mismatch = 0 →
          ∀ (χ : ℝ) {r₀ : ℝ},
            0 < r₀ →
              ∀ {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂)
                (q₁ q₂ x₁ x₂ : PhyslibColdAtoms.Scattering.Space3)
                (n₀ n n' : ↑PhyslibColdAtoms.Scattering.Direction) {w : ℝ},
                0 < w →
                  M.μ₂ • q₁ - M.μ₁ • q₂ = k • ↑n₀ →
                    (x₁ ≠ x₂ → ‖x₁ - x₂‖ ^ 2 ≤ 2 * ν * (s₁ ^ 2 + s₂ ^ 2) * (1 - w / k)) →
                      2 *
                              ((s₁ ^ 2 + s₂ ^ 2) /
                                PhyslibColdAtoms.Scattering.relativeWidthSq s₁ s₂ M.μ₁ M.μ₂) *
                            Real.exp (-((s₁ ^ 2 * M.μ₁ ^ 2 + s₂ ^ 2 * M.μ₂ ^ 2) * w ^ 2 / 2)) ≤
                          θ →
                        (∀ m ∈ {n, n'},
                            2 * ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2) *
                                Real.exp
                                  (-(PhyslibColdAtoms.Scattering.relativeWidthSq s₁ s₂ M.μ₁ M.μ₂ *
                                        k ^ 2 *
                                      ‖↑m - ↑n₀‖ ^ 2)) ≤
                              β * ((1 - ν) * (1 - θ)) *
                                (k * |L.scatteringLength| *
                                  (1 - Real.exp (-(4 * ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2)))))) →
                          (∀
                              c ∈
                                {PhyslibColdAtoms.Scattering.crossPoint M (k • ↑n) (k • ↑n'),
                                  PhyslibColdAtoms.Scattering.crossPoint M (k • ↑n') (k • ↑n)},
                              2 * ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2) *
                                    Real.exp
                                      (-(PhyslibColdAtoms.Scattering.relativeWidthSq s₁ s₂ M.μ₁
                                            M.μ₂ *
                                          ‖c - k • ↑n₀‖ ^ 2)) +
                                  (s₁ ^ 2 + s₂ ^ 2) /
                                        PhyslibColdAtoms.Scattering.relativeWidthSq s₁ s₂ M.μ₁
                                          M.μ₂ *
                                      Real.exp
                                        (-(PhyslibColdAtoms.Scattering.relativeWidthSq s₁ s₂ M.μ₁
                                              M.μ₂ *
                                            (k - ‖c‖) ^ 2)) *
                                    (k * |L.scatteringLength|) ≤
                                γ * ((1 - ν) * (1 - θ)) *
                                  (k * |L.scatteringLength| *
                                    (1 - Real.exp (-(4 * ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2)))))) →
                            ∀ (T : ℝ),
                              ∃ η₀ > 0,
                                ∀ η ∈ Set.Ioo 0 η₀,
                                  0 <
                                      ∫ (P : PhyslibColdAtoms.Scattering.Space3) in
                                        Metric.ball (q₁ + q₂) w,
                                        PhyslibColdAtoms.Scattering.selWeight (k • ↑n) (k • ↑n')
                                          (Metric.ball 0 η)
                                          (L.outMomenta
                                            (PhyslibColdAtoms.Scattering.twoAtomsAt s₁ s₂ M.μ₁ M.μ₂
                                              q₁ q₂ x₁ x₂ P)) ∧
                                    ∃ α,
                                      ∀ᶠ (t : ℝ) in Filter.atTop,
                                        ∀ (B : PhyslibColdAtoms.Scattering.PulseSequence M),
                                          B.Fits E χ (q₁ + q₂) (k • ↑n) (k • ↑n')
                                              (Metric.ball (q₁ + q₂) w) r₀ →
                                            2 * √2 * (1 - 2 * β ^ 2 / (1 - β) ^ 2) -
                                                    (1 + τ) *
                                                      (((1 + β) / (1 - β)) ^ 2 *
                                                        E.cost
                                                          (M.ħ * ‖k • ↑n' - k • ↑n‖ * w /
                                                            M.total)) -
                                                  (9 + 20 / τ) * (γ / (1 - β)) ^ 2 -
                                                «δ» <
                                              PhyslibColdAtoms.Scattering.windowCHSH M B
                                                (Metric.ball (q₁ + q₂) w) (q₁ + q₂) t T T
                                                (fun P =>
                                                  ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight ⋯
                                                          ⋯ ⋯ t)
                                                        (MeasureTheory.MemLp.toLp
                                                          (PhyslibColdAtoms.Scattering.twoAtomsAt s₁
                                                            s₂ M.μ₁ M.μ₂ q₁ q₂ x₁ x₂ P)
                                                          ⋯)))
                                                (k • ↑n) (k • ↑n') (Metric.ball 0 η) α
                                                (α + Real.pi / 2) (3 * Real.pi / 4)
                                                (5 * Real.pi / 4)
```

Hypotheses:

- `H : PhyslibColdAtoms.Scattering.SixTail L D R κ`
- `h0 : L.outerSin 0 ≠ 0`
- `ha : L.scatteringLength ≠ 0`
- `hβ : 0 ≤ β`
- `hβ1 : β < 1`
- `hθ1 : θ < 1`
- `hν : 0 ≤ ν`
- `hν1 : ν < 1`
- `hδ : 0 < «δ»`
- `hτ : 0 < τ`

### `PhyslibColdAtoms.Scattering.SixTail.window_two_gaussian_chsh_durations`

**For pulses of any shape only the errors of their areas and their mean square durations count**: with the errors `a₁`, `a₂` and the mean square durations
`V₁`, `V₂` of the two mirror pulses, and `a`, `V` for the two equal splitting pulses, the cost is at most
`18((a₁/2 + (5/4)d√V₁)² + (a₂/2 + (5/4)d√V₂)²) + 44(a + (3/2)d²V)²`, if each area is right within a tenth. For Gaussian pulses,
cut off at any time, `V₁`, `V₂` and `V` are at most the squares of their widths (`BraggLasers.gaussian_durations`). `BraggLasers.Regular.covers` gives the condition
on the pulses for lasers with the same strength everywhere, and `BraggBeams.fits` for beams with a profile.

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.window_two_gaussian_chsh_durations
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R κ : ℝ}
  (H : PhyslibColdAtoms.Scattering.SixTail L D R κ) (h0 : L.outerSin 0 ≠ 0)
  (ha : L.scatteringLength ≠ 0) {β γ θ «δ» ν τ : ℝ} (hβ : 0 ≤ β) (hβ1 : β < 1) (hθ1 : θ < 1)
  (hν : 0 ≤ ν) (hν1 : ν < 1) (hδ : 0 < «δ») (hτ : 0 < τ) :
  ∃ k₀ > 0,
    ∀ k ∈ Set.Ioo 0 k₀,
      ∀ (M : PhyslibColdAtoms.Scattering.TwoMasses) {a a₁ a₂ V V₁ V₂ u : ℝ}
        (hn : (0 ≤ u ∧ 0 ≤ 0) ∧ (0 ≤ a₁ ∧ 0 ≤ a₂) ∧ 0 ≤ a ∧ 0 ≤ a) (hV : 0 ≤ V ∧ 0 ≤ V) (χ : ℝ)
        {r₀ : ℝ},
        0 < r₀ →
          ∀ {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂)
            (q₁ q₂ x₁ x₂ : PhyslibColdAtoms.Scattering.Space3)
            (n₀ n n' : ↑PhyslibColdAtoms.Scattering.Direction) {w : ℝ},
            0 < w →
              M.μ₂ • q₁ - M.μ₁ • q₂ = k • ↑n₀ →
                (x₁ ≠ x₂ → ‖x₁ - x₂‖ ^ 2 ≤ 2 * ν * (s₁ ^ 2 + s₂ ^ 2) * (1 - w / k)) →
                  2 *
                          ((s₁ ^ 2 + s₂ ^ 2) /
                            PhyslibColdAtoms.Scattering.relativeWidthSq s₁ s₂ M.μ₁ M.μ₂) *
                        Real.exp (-((s₁ ^ 2 * M.μ₁ ^ 2 + s₂ ^ 2 * M.μ₂ ^ 2) * w ^ 2 / 2)) ≤
                      θ →
                    (∀ m ∈ {n, n'},
                        2 * ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2) *
                            Real.exp
                              (-(PhyslibColdAtoms.Scattering.relativeWidthSq s₁ s₂ M.μ₁ M.μ₂ *
                                    k ^ 2 *
                                  ‖↑m - ↑n₀‖ ^ 2)) ≤
                          β * ((1 - ν) * (1 - θ)) *
                            (k * |L.scatteringLength| *
                              (1 - Real.exp (-(4 * ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2)))))) →
                      (∀
                          c ∈
                            {PhyslibColdAtoms.Scattering.crossPoint M (k • ↑n) (k • ↑n'),
                              PhyslibColdAtoms.Scattering.crossPoint M (k • ↑n') (k • ↑n)},
                          2 * ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2) *
                                Real.exp
                                  (-(PhyslibColdAtoms.Scattering.relativeWidthSq s₁ s₂ M.μ₁ M.μ₂ *
                                      ‖c - k • ↑n₀‖ ^ 2)) +
                              (s₁ ^ 2 + s₂ ^ 2) /
                                    PhyslibColdAtoms.Scattering.relativeWidthSq s₁ s₂ M.μ₁ M.μ₂ *
                                  Real.exp
                                    (-(PhyslibColdAtoms.Scattering.relativeWidthSq s₁ s₂ M.μ₁ M.μ₂ *
                                        (k - ‖c‖) ^ 2)) *
                                (k * |L.scatteringLength|) ≤
                            γ * ((1 - ν) * (1 - θ)) *
                              (k * |L.scatteringLength| *
                                (1 - Real.exp (-(4 * ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2)))))) →
                        ∀ (T : ℝ),
                          ∃ η₀ > 0,
                            ∀ η ∈ Set.Ioo 0 η₀,
                              0 <
                                  ∫ (P : PhyslibColdAtoms.Scattering.Space3) in
                                    Metric.ball (q₁ + q₂) w,
                                    PhyslibColdAtoms.Scattering.selWeight (k • ↑n) (k • ↑n')
                                      (Metric.ball 0 η)
                                      (L.outMomenta
                                        (PhyslibColdAtoms.Scattering.twoAtomsAt s₁ s₂ M.μ₁ M.μ₂ q₁
                                          q₂ x₁ x₂ P)) ∧
                                ∃ α,
                                  ∀ᶠ (t : ℝ) in Filter.atTop,
                                    ∀ (B : PhyslibColdAtoms.Scattering.PulseSequence M),
                                      B.Fits
                                          (PhyslibColdAtoms.Scattering.PulseErrors.ofDurations hn
                                            hV)
                                          χ (q₁ + q₂) (k • ↑n) (k • ↑n') (Metric.ball (q₁ + q₂) w)
                                          r₀ →
                                        2 * √2 * (1 - 2 * β ^ 2 / (1 - β) ^ 2) -
                                                (1 + τ) *
                                                  (((1 + β) / (1 - β)) ^ 2 *
                                                    (18 *
                                                        ((a₁ / 2 +
                                                              5 / 4 *
                                                                  (M.ħ * ‖⋯ - ⋯‖ * w / M.total) *
                                                                √V₁) ^
                                                            2 +
                                                          (a₂ / 2 +
                                                              5 / 4 *
                                                                  (M.ħ * ‖⋯ - ⋯‖ * w / M.total) *
                                                                √V₂) ^
                                                            2) +
                                                      44 *
                                                        (a +
                                                            3 / 2 *
                                                                (M.ħ * ‖⋯ - ⋯‖ * w / M.total) ^ 2 *
                                                              V) ^
                                                          2)) -
                                              (9 + 20 / τ) * (γ / (1 - β)) ^ 2 -
                                            «δ» <
                                          PhyslibColdAtoms.Scattering.windowCHSH M B
                                            (Metric.ball (q₁ + q₂) w) (q₁ + q₂) t T T
                                            (fun P =>
                                              ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight ⋯ ⋯ ⋯
                                                      t)
                                                    (MeasureTheory.MemLp.toLp
                                                      (PhyslibColdAtoms.Scattering.twoAtomsAt s₁ s₂
                                                        M.μ₁ M.μ₂ q₁ q₂ x₁ x₂ P)
                                                      ⋯)))
                                            (k • ↑n) (k • ↑n') (Metric.ball 0 η) α (α + Real.pi / 2)
                                            (3 * Real.pi / 4) (5 * Real.pi / 4)
```

Hypotheses:

- `H : PhyslibColdAtoms.Scattering.SixTail L D R κ`
- `h0 : L.outerSin 0 ≠ 0`
- `ha : L.scatteringLength ≠ 0`
- `hβ : 0 ≤ β`
- `hβ1 : β < 1`
- `hθ1 : θ < 1`
- `hν : 0 ≤ ν`
- `hν1 : ν < 1`
- `hδ : 0 < «δ»`
- `hτ : 0 < τ`

### `PhyslibColdAtoms.Scattering.SixTail.exists_wide_enough`

Wide enough packets meet in spite of the distance between them.

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.exists_wide_enough {s₁ s₂ k w : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂)
  (hk : 0 < k) (x₁ x₂ : PhyslibColdAtoms.Scattering.Space3) (hw : x₁ ≠ x₂ → w < k) :
  ∃ l₃,
    ∀ l ≥ l₃, x₁ ≠ x₂ → ‖x₁ - x₂‖ ^ 2 ≤ 2 * (1 / 2) * ((l * s₁) ^ 2 + (l * s₂) ^ 2) * (1 - w / k)
```

Hypotheses:

- `h₁ : 0 < s₁`
- `h₂ : 0 < s₂`
- `hk : 0 < k`
- `hw : x₁ ≠ x₂ → w < k`

### `PhyslibColdAtoms.Scattering.SixTail.window_two_gaussian_chsh_cheap`

**Two Gaussian atoms with pulses that cost little reach `2√2`**: the same as `window_two_gaussian_chsh_near_max` for any list `E` of errors. The bound `ε₀` for the cost depends only on `δ`, not on
the atoms, their momenta or the window.

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.window_two_gaussian_chsh_cheap
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R κ : ℝ}
  (H : PhyslibColdAtoms.Scattering.SixTail L D R κ) (h0 : L.outerSin 0 ≠ 0)
  (ha : L.scatteringLength ≠ 0) {«δ» : ℝ} (hδ : 0 < «δ») :
  ∃ ε₀ > 0,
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
                                                0 <
                                                    ∫ (P : PhyslibColdAtoms.Scattering.Space3) in
                                                      Metric.ball (q₁ + q₂) w,
                                                      PhyslibColdAtoms.Scattering.selWeight (k • ↑n)
                                                        (k • ↑n') (Metric.ball 0 η)
                                                        (L.outMomenta
                                                          (PhyslibColdAtoms.Scattering.twoAtomsAt
                                                            (l * s₁) (l * s₂) M.μ₁ M.μ₂ q₁ q₂ x₁ x₂
                                                            P)) ∧
                                                  ∃ α,
                                                    ∀ᶠ (t : ℝ) in Filter.atTop,
                                                      ∀
                                                        (B :
                                                          PhyslibColdAtoms.Scattering.PulseSequence
                                                            M),
                                                        B.Fits E χ (q₁ + q₂) (k • ↑n) (k • ↑n')
                                                            (Metric.ball (q₁ + q₂) w) r₀ →
                                                          2 * √2 - «δ» <
                                                            PhyslibColdAtoms.Scattering.windowCHSH M
                                                              B (Metric.ball (q₁ + q₂) w) (q₁ + q₂)
                                                              t T₁ T₂
                                                              (fun P =>
                                                                ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight
                                                                        ⋯ ⋯ ⋯ t)
                                                                      (MeasureTheory.MemLp.toLp
                                                                        (PhyslibColdAtoms.Scattering.twoAtomsAt
                                                                          (l * s₁) (l * s₂) M.μ₁
                                                                          M.μ₂ q₁ q₂ x₁ x₂ P)
                                                                        ⋯)))
                                                              (k • ↑n) (k • ↑n') (Metric.ball 0 η) α
                                                              (α + Real.pi / 2) (3 * Real.pi / 4)
                                                              (5 * Real.pi / 4)
```

Hypotheses:

- `H : PhyslibColdAtoms.Scattering.SixTail L D R κ`
- `h0 : L.outerSin 0 ≠ 0`
- `ha : L.scatteringLength ≠ 0`
- `hδ : 0 < «δ»`

### `PhyslibColdAtoms.Scattering.SixTail.window_two_gaussian_chsh_near_max`

**Two Gaussian atoms with real Bragg pulses reach `2√2` with every pair that the detectors see.** For any `δ > 0`, any masses, any
beam direction away from two different selected directions, and total momenta in a window of any radius `w > 0`: a slow enough pair with
narrow enough beams and good enough pulses gives `S > 2√2 - δ`, the crossed pairs included. Good enough pulses have any shapes, are short, and
have areas close to `π/2` and `π`, and the two splitting pulses are nearly equal, for each pair in the window (`PulseErrors.small`). **The strengths may vary
from atom to atom and between the two paths of an atom**, as in Gaussian beams that are much wider than the distance between the paths and the spread of the atoms
(`BraggBeams.exists_wide_enough`). The splitting
pulses may come late by any `T₁`, `T₂` whose difference is below some `D₀`. The atoms may start about any places `x₁`, `x₂`. If these
differ, the window must be narrower than `k`.

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.window_two_gaussian_chsh_near_max
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R κ : ℝ}
  (H : PhyslibColdAtoms.Scattering.SixTail L D R κ) (h0 : L.outerSin 0 ≠ 0)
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
                                          0 <
                                              ∫ (P : PhyslibColdAtoms.Scattering.Space3) in
                                                Metric.ball (q₁ + q₂) w,
                                                PhyslibColdAtoms.Scattering.selWeight (k • ↑n)
                                                  (k • ↑n') (Metric.ball 0 η)
                                                  (L.outMomenta
                                                    (PhyslibColdAtoms.Scattering.twoAtomsAt (l * s₁)
                                                      (l * s₂) M.μ₁ M.μ₂ q₁ q₂ x₁ x₂ P)) ∧
                                            ∃ α,
                                              ∀ᶠ (t : ℝ) in Filter.atTop,
                                                ∀ (B : PhyslibColdAtoms.Scattering.PulseSequence M),
                                                  B.Fits
                                                      (PhyslibColdAtoms.Scattering.PulseErrors.small
                                                        u V₀)
                                                      χ (q₁ + q₂) (k • ↑n) (k • ↑n')
                                                      (Metric.ball (q₁ + q₂) w) r₀ →
                                                    2 * √2 - «δ» <
                                                      PhyslibColdAtoms.Scattering.windowCHSH M B
                                                        (Metric.ball (q₁ + q₂) w) (q₁ + q₂) t T₁ T₂
                                                        (fun P =>
                                                          ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight
                                                                  ⋯ ⋯ ⋯ t)
                                                                (MeasureTheory.MemLp.toLp
                                                                  (PhyslibColdAtoms.Scattering.twoAtomsAt
                                                                    (l * s₁) (l * s₂) M.μ₁ M.μ₂ q₁
                                                                    q₂ x₁ x₂ P)
                                                                  ⋯)))
                                                        (k • ↑n) (k • ↑n') (Metric.ball 0 η) α
                                                        (α + Real.pi / 2) (3 * Real.pi / 4)
                                                        (5 * Real.pi / 4)
```

Hypotheses:

- `H : PhyslibColdAtoms.Scattering.SixTail L D R κ`
- `h0 : L.outerSin 0 ≠ 0`
- `ha : L.scatteringLength ≠ 0`
- `hδ : 0 < «δ»`

### `PhyslibColdAtoms.Scattering.SixTail.window_two_gaussian_chsh_drift`

**The same with lasers that drift from trial to trial.** The trials have beams `B i` of finitely many kinds, `c i` trials of each kind, and `S` comes from
all their counts together. Every kind is good enough, with the same laser phase. The strengths may differ from trial to trial, and in each
trial from atom to atom and from path to path.

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.window_two_gaussian_chsh_drift
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R κ : ℝ}
  (H : PhyslibColdAtoms.Scattering.SixTail L D R κ) (h0 : L.outerSin 0 ≠ 0)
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
                                          0 <
                                              ∫ (P : PhyslibColdAtoms.Scattering.Space3) in
                                                Metric.ball (q₁ + q₂) w,
                                                PhyslibColdAtoms.Scattering.selWeight (k • ↑n)
                                                  (k • ↑n') (Metric.ball 0 η)
                                                  (L.outMomenta
                                                    (PhyslibColdAtoms.Scattering.twoAtomsAt (l * s₁)
                                                      (l * s₂) M.μ₁ M.μ₂ q₁ q₂ x₁ x₂ P)) ∧
                                            ∃ α,
                                              ∀ᶠ (t : ℝ) in Filter.atTop,
                                                ∀ {ι : Type} (I : Finset ι) (c : ι → ℝ)
                                                  (B :
                                                    ι →
                                                      PhyslibColdAtoms.Scattering.PulseSequence M),
                                                  (∀ i ∈ I, 0 ≤ c i) →
                                                    0 < ∑ i ∈ I, c i →
                                                      (∀ i ∈ I,
                                                          (B i).Fits
                                                            (PhyslibColdAtoms.Scattering.PulseErrors.small
                                                              u V₀)
                                                            χ (q₁ + q₂) (k • ↑n) (k • ↑n')
                                                            (Metric.ball (q₁ + q₂) w) r₀) →
                                                        2 * √2 - «δ» <
                                                          PhyslibColdAtoms.Scattering.driftCHSH M I
                                                            c B (Metric.ball (q₁ + q₂) w) (q₁ + q₂)
                                                            t T₁ T₂
                                                            (fun P =>
                                                              ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight
                                                                      ⋯ ⋯ ⋯ t)
                                                                    ⋯))
                                                            (k • ↑n) (k • ↑n') (Metric.ball 0 η) α
                                                            (α + Real.pi / 2) (3 * Real.pi / 4)
                                                            (5 * Real.pi / 4)
```

Hypotheses:

- `H : PhyslibColdAtoms.Scattering.SixTail L D R κ`
- `h0 : L.outerSin 0 ≠ 0`
- `ha : L.scatteringLength ≠ 0`
- `hδ : 0 < «δ»`
