# `S > 2√2 - δ` for atoms with an excited state that emits photons, and a force between them

Module `PhyslibColdAtoms.Scattering.LightBell`, source [`PhyslibColdAtoms/Scattering/LightBell.lean`](../../../PhyslibColdAtoms/Scattering/LightBell.lean).

## Overview

`SquareBell` starts from laser pulses that couple momentum states of the atoms directly. Real pulses do this over an excited state. This file starts from the equation of motion of whole atoms, with an excited state in each momentum state, in the
two light beams of each pulse. The excited atoms may emit photons, and the detectors may count these atoms like the others. The two atoms
act on each other all the time.

## Key results

* `SixTail.light_two_gaussian_chsh_square` : **two Gaussian atoms with excited states reach `S > 2√2 - δ`**.

## Hypotheses

Those of `SquareBell` and `LightAtom`: classical light in the rotating-wave approximation with frequencies above the resonance, emission as a coupling of finitely many states during the times that `InTime` gives around the pulses, and one pair per trial. The force between the atoms during and between the pulses is bounded, and square-integrable in the distance vector (`PairForce`). `LightBeamsExist` shows that light with all the bounds that the theorem asks for exists.

### `PhyslibColdAtoms.Scattering.SixTail.light_two_gaussian_chsh_square`

**Two Gaussian atoms with excited states reach `S > 2√2 - δ`.** Each pulse is made of two beams of light, `D` above the resonance. They couple the atom to an excited state in each of any number of momentum states. The excited states may go
on to any other states at the rates `β₁` and `β₂`, for instance by the emission of photons into a quantum field, as in `atomInField`. The pulses are off by `LightAtom.off`, which falls to zero for a large detuning and gentle pulses in wide beams.
When the square of what both atoms are off by is at most `δ/72`, long enough flights have `S > 2√2 - δ`. `W` is a force between the atoms that acts at all times, during the pulses and between them, and may depend on their states. `e` are the counts that pairs in other states add to the four outcomes, in whatever way: the detectors don't see whether an atom has emitted
a photon. The cost of the pulse shapes on the two states has to be at most `ε₀`, as in `swept_two_gaussian_chsh_square`.

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.light_two_gaussian_chsh_square
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R κ₀ : ℝ}
  (H : PhyslibColdAtoms.Scattering.SixTail L D R κ₀) (h0 : L.outerSin 0 ≠ 0)
  (ha : L.scatteringLength ≠ 0) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 5) :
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
                                                        ∀ {ρ₁ ρ₂ ε₁ ε₂ : Type} [inst : Fintype ρ₁]
                                                          [inst_1 : Fintype ρ₂]
                                                          [inst_2 : Fintype ε₁]
                                                          [inst_3 : Fintype ε₂]
                                                          [inst_4 : DecidableEq ρ₁]
                                                          [inst_5 : DecidableEq ρ₂]
                                                          [inst_6 : DecidableEq ε₁]
                                                          [inst_7 : DecidableEq ε₂], ⋯
```

Hypotheses:

- `H : PhyslibColdAtoms.Scattering.SixTail L D R κ₀`
- `h0 : L.outerSin 0 ≠ 0`
- `ha : L.scatteringLength ≠ 0`
- `hδ : 0 < δ`
- `hδ' : δ ≤ 1 / 5`
