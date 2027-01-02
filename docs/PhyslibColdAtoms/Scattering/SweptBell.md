# `S > 2√2 - δ` with laser frequencies that change during a pulse

Module `PhyslibColdAtoms.Scattering.SweptBell`, source [`PhyslibColdAtoms/Scattering/SweptBell.lean`](../../../PhyslibColdAtoms/Scattering/SweptBell.lean).

## Overview

The laser phase of each pulse wanders by `ϑ` while the pulse is on, in another way from trial to trial. With the Rabi frequency `Ω` of the pulse and beams of at most the relative strength `C`, the amplitudes of a
pair change by at most the part `4 C ∫ Ω|ϑ|`, and `S` by at most `32 C ∫ Ω|ϑ|`. So `S` stays near `2√2` when this is small.

For a pulse of the area `K` and the duration `d`, `C ∫ Ω|ϑ|` is at most `K N d/4` when the frequency is off by at most `N` (`Wander.ofFrequency_within`), and at most `K |r| d²/24` for a linear sweep through the right
frequency at the rate `r` (`wanderArea_sweep_le`).

## Key results

* `SixTail.swept_two_gaussian_chsh_near_max` : **two Gaussian atoms reach `S > 2√2 - δ` also with laser phases that wander**, for `S` from the mean counts over all wanders.

## Hypotheses

Those of `LadderBell` without the constant laser frequency during a pulse. The wander is the same for all atoms in a beam. A phase that differs a lot from trial to trial, but not
within a pulse, isn't covered here. The bound is of first order in the wander, so it is far from the best for a sweep. The counts have to be measurable functions of the wander, so that they have a mean.

### `PhyslibColdAtoms.Scattering.SixTail.swept_two_gaussian_chsh_near_max`

**Two Gaussian atoms reach `2√2` also when the laser frequencies change during the pulses.** For any `δ > 0` there is a bound `ε₀` that depends only on `δ`. The pulses cost little and are gentle, as in
`ladder_two_gaussian_chsh_near_max`. The area `∫ Ω|ϑ|` of each pulse with the wander `ϑ` of its phase is at most `Y`, and `C Y` is at most `ε₀` for beams of the relative strength `C`. The wander `W` may differ
from trial to trial (`ω`), and `S` comes from the mean counts. Lasers with a fixed sweep are the case of a single `ω`.

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.swept_two_gaussian_chsh_near_max
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R κ₀ : ℝ}
  (H : PhyslibColdAtoms.Scattering.SixTail L D R κ₀) (h0 : L.outerSin 0 ≠ 0)
  (ha : L.scatteringLength ≠ 0) {«δ» : ℝ} (hδ : 0 < «δ») :
  ∃ ε₀ > 0,
    ∃ k₀ > 0,
      ∀ k ∈ Set.Ioo 0 k₀,
        ∀ (M : PhyslibColdAtoms.Scattering.TwoMasses) {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂)
          (q₁ q₂ x₁ x₂ : PhyslibColdAtoms.Scattering.Space3)
          (n₀ n n' : ↑PhyslibColdAtoms.Scattering.Direction) {w : ℝ},
          0 < w →
            2 * w < ‖k • ↑n' - k • ↑n‖ →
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
                                                  ∃ α,
                                                    ∀ (B : PhyslibColdAtoms.Scattering.BraggBeams),
                                                      (B.sequence M).Fits E χ (q₁ + q₂) (k • ↑n)
                                                          (k • ↑n') (Metric.ball (q₁ + q₂) w) r₀ →
                                                        ∀ {ρ₁ ρ₂ : Type} [inst : Fintype ρ₁]
                                                          [inst_1 : Fintype ρ₂]
                                                          [inst_2 : DecidableEq ρ₁]
                                                          [inst_3 : DecidableEq ρ₂] {r₁ : ρ₁ → ℤ}
                                                          {r₂ : ρ₂ → ℤ} {C X K Y : ℝ}, 0 ≤ X → ⋯
```

Hypotheses:

- `H : PhyslibColdAtoms.Scattering.SixTail L D R κ₀`
- `h0 : L.outerSin 0 ≠ 0`
- `ha : L.scatteringLength ≠ 0`
- `hδ : 0 < «δ»`
