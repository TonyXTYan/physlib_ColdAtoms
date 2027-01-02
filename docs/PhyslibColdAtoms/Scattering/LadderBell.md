# `S > 2√2 - δ` with pulses that reach every rung of the ladder

Module `PhyslibColdAtoms.Scattering.LadderBell`, source [`PhyslibColdAtoms/Scattering/LadderBell.lean`](../../../PhyslibColdAtoms/Scattering/LadderBell.lean).

## Overview

`MotionBell` derives `S > 2√2 - δ` for two Gaussian atoms from the equation of motion in the laser beams, with two momentum states for each atom and pulse. Here each pulse reaches any finite number of rungs of
the ladder of momentum states. What the atoms that go astray cost in `S` is at most `240 K X (1 + 2X)`, with the stray amplitude `X` of one pulse and its largest strength times its duration `K`.

## Key results

* `window_detuning` : the Doppler shifts are below the recoil frequencies for a window of the total momentum that is narrower than half of `‖p' - p‖`.
* `LongTail.exists_two_states` : **`S` on the ladders is close to the `S` of a flight with two states** and the same start.
* `SixTail.ladder_two_gaussian_chsh_stable` : the next result for all trials whose amplitudes are a little off from those on the ladders. `SweptBell` uses it for lasers with a phase that wanders.
* `SixTail.ladder_two_gaussian_chsh_near_max` : **two Gaussian atoms reach `S > 2√2 - δ` also when the pulses drive every rung**, if they cost little and are gentle. `GentleBeams` shows that such
  pulses exist.

## Hypotheses

Those of `MotionBell` without the one on two momentum states. Each step of a ladder has the same strength, the pairs start the pulses in the two states of each atom, and only atoms that are found in these two
states count. The number of further rungs is finite and doesn't enter the bounds. `SweptBell` lets the laser frequency
change during a pulse.

## A. The window

### `PhyslibColdAtoms.Scattering.flying₁_recoil`

```lean
theorem PhyslibColdAtoms.Scattering.flying₁_recoil (B : PhyslibColdAtoms.Scattering.BraggBeams)
  (M : PhyslibColdAtoms.Scattering.TwoMasses) {P₀ p p' : PhyslibColdAtoms.Scattering.Space3}
  {T₁ : ℝ} : (B.flying₁ M P₀ p p' T₁).recoil = M.ħ / (2 * M.m₁) * ‖p' - p‖ ^ 2
```

### `PhyslibColdAtoms.Scattering.flying₂_recoil`

```lean
theorem PhyslibColdAtoms.Scattering.flying₂_recoil (B : PhyslibColdAtoms.Scattering.BraggBeams)
  (M : PhyslibColdAtoms.Scattering.TwoMasses) {P₀ p p' : PhyslibColdAtoms.Scattering.Space3}
  {T₂ : ℝ} : (B.flying₂ M P₀ p p' T₂).recoil = M.ħ / (2 * M.m₂) * ‖p' - p‖ ^ 2
```

### `PhyslibColdAtoms.Scattering.recoil_pos`

The recoil frequencies are positive.

```lean
theorem PhyslibColdAtoms.Scattering.recoil_pos (B : PhyslibColdAtoms.Scattering.BraggBeams)
  (M : PhyslibColdAtoms.Scattering.TwoMasses) {P₀ p p' : PhyslibColdAtoms.Scattering.Space3}
  {T₁ T₂ : ℝ} (hp : p ≠ p') :
  0 < (B.flying₁ M P₀ p p' T₁).recoil ∧ 0 < (B.flying₂ M P₀ p p' T₂).recoil
```

Hypotheses:

- `hp : p ≠ p'`

### `PhyslibColdAtoms.Scattering.window_detuning`

**The Doppler shifts in the window are smaller than the recoil frequencies**, for a window that is narrower than half of the momentum that the lasers give.

```lean
theorem PhyslibColdAtoms.Scattering.window_detuning (B : PhyslibColdAtoms.Scattering.BraggBeams)
  (M : PhyslibColdAtoms.Scattering.TwoMasses) {P₀ p p' : PhyslibColdAtoms.Scattering.Space3}
  {T₁ T₂ w η : ℝ} (h : 2 * (w + η) ≤ ‖p' - p‖)
  {κ :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
      PhyslibColdAtoms.Scattering.Space3}
  (hκ : κ ∈ PhyslibColdAtoms.Scattering.bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) :
  |(B.flying₁ M P₀ p p' T₁).detuning (WithLp.fst κ)| ≤ (B.flying₁ M P₀ p p' T₁).recoil ∧
    |(B.flying₂ M P₀ p p' T₂).detuning (WithLp.snd κ)| ≤ (B.flying₂ M P₀ p p' T₂).recoil
```

Hypotheses:

- `h : 2 * (w + η) ≤ ‖p' - p‖`
- `hκ : κ ∈ PhyslibColdAtoms.Scattering.bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))`

## B. `S` on the ladders and on the two states

### `PhyslibColdAtoms.Scattering.LongTail.exists_two_states`

**`S` changes little when the pulses reach all rungs.** The amplitudes `a`, `b` on the ladders start in the two states of each atom, as the wave of the colliding pair. Then there is a flight `b₂` with
the same start whose pulses reach only the two states, and long after the collision the two values of `S` differ by less than any `ζ > 8x` with `x = 30 K X (1 + 2X)`. The same holds with `ζ > 8(x + y)` for the
mean counts of trials `ω` with other amplitudes `g`, each off by at most the part `y` from those on the ladders.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.exists_two_states.{u_1, u_2}
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (M : PhyslibColdAtoms.Scattering.TwoMasses)
  {F : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hF : Continuous F) (hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume)
  {G : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G) {ρ₁ : Type u_1} {ρ₂ : Type u_2}
  [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂] {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ}
  (B : PhyslibColdAtoms.Scattering.BraggBeams) {C X K : ℝ} (P₀ : PhyslibColdAtoms.Scattering.Space3)
  {p p' : PhyslibColdAtoms.Scattering.Space3} (hp : p ≠ p') {T₁ T₂ σ ρ₀ ρ' : ℝ}
  (c₁ : (B.flying₁ M P₀ p p' T₁).Careful r₁ C X K) (c₂ : (B.flying₂ M P₀ p p' T₂).Careful r₂ C X K)
  (X0 : 0 ≤ X) (X1 : X ≤ 1) (h₁ : B.lasers.mirror₁.duration ≤ σ)
  (h₂ : B.lasers.mirror₂.duration ≤ σ) (j₁ : ρ₀ ≤ B.lasers.mirror₁.duration + T₁)
  (j₂ : ρ₀ ≤ B.lasers.mirror₂.duration + T₂)
  (k₁ : B.lasers.mirror₁.duration + T₁ + B.lasers.split₁.duration ≤ ρ')
  (k₂ : B.lasers.mirror₂.duration + T₂ + B.lasers.split₂.duration ≤ ρ') {w η : ℝ}
  (hw : 2 * (w + η) ≤ ‖p' - p‖)
  (held :
    0 <
      ∫ (P : PhyslibColdAtoms.Scattering.Space3) in Metric.ball P₀ w,
        PhyslibColdAtoms.Scattering.selWeight p p' (Metric.ball 0 η)
          ↑↑((PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) (F P)))
  {t : ℕ → ℝ} (ht : Filter.Tendsto t Filter.atTop Filter.atTop)
  {Φ : ℕ → PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hΦ :
    ∀ (n : ℕ),
      PhyslibColdAtoms.Scattering.IsWaveOfPair M (t n)
        (fun P => ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD ⋯ (t n)) (F P))) (Φ n))
  {a b :
    ℝ →
      ℝ →
        ℕ →
          ℝ →
            (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
              ↥(PhyslibColdAtoms.Scattering.Packet
                  (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                    PhyslibColdAtoms.Scattering.Space3))}
  (fly :
    ∀ (φ₁ φ₂ : ℝ) (n : ℕ),
      PhyslibColdAtoms.Scattering.LadderFlight (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) r₁
        r₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ n) (b φ₁ φ₂ n))
  (start :
    ∀ (φ₁ φ₂ : ℝ) (n : ℕ) (i : Fin 2 × Fin 2),
      ↑↑(a φ₁ φ₂ n 0 (PhyslibColdAtoms.Scattering.rung₂ i)) =ᵐ[MeasureTheory.volume] fun κ =>
        PhyslibQuantumMechanics.Bragg.ph
            (t n *
              (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) *
          PhyslibColdAtoms.Scattering.nearSelected p p'
            (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) (Φ n) i κ)
  (empty :
    ∀ (φ₁ φ₂ : ℝ) (n : ℕ) (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)),
      (∀ (i : Fin 2 × Fin 2), j ≠ PhyslibColdAtoms.Scattering.rung₂ i) → a φ₁ φ₂ n 0 j = 0) :
  ∃ a₂ b₂,
    (∀ (φ₁ φ₂ : ℝ) (n : ℕ),
        PhyslibColdAtoms.Scattering.PairFlight (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂)
          (t n) σ ρ₀ ρ' φ₁ φ₂ (a₂ φ₁ φ₂ n) (b₂ φ₁ φ₂ n)) ∧
      (∀ (φ₁ φ₂ : ℝ) (n : ℕ) (i : Fin 2 × Fin 2),
          ↑↑(a₂ φ₁ φ₂ n 0 i) =ᵐ[MeasureTheory.volume] fun κ =>
            PhyslibQuantumMechanics.Bragg.ph
                (t n *
                  (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 +
                    ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) *
              PhyslibColdAtoms.Scattering.nearSelected p p'
                (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) (Φ n) i κ) ∧
        ∀ (a₀ a₁ b₀ b₁ ζ y : ℝ),
          0 ≤ y →
            8 * (30 * (K * X) * (1 + 2 * X) + y) < ζ →
              ∀ᶠ (n : ℕ) in Filter.atTop,
                ∀ {Ω : Type} [inst : MeasurableSpace Ω] (ν : MeasureTheory.Measure Ω)
                  [MeasureTheory.IsProbabilityMeasure ν]
                  (g :
                    ℝ →
                      ℝ →
                        Ω →
                          Fin 2 × Fin 2 →
                            ↥(PhyslibColdAtoms.Scattering.Packet
                                (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                                  PhyslibColdAtoms.Scattering.Space3))),
                  (∀ (φ₁ φ₂ : ℝ) (ω : Ω),
                      (PhyslibColdAtoms.Scattering.sizeOf₂ fun i =>
                          g φ₁ φ₂ ω i - b φ₁ φ₂ n ρ' (PhyslibColdAtoms.Scattering.rung₂ i)) ≤
                        y * PhyslibColdAtoms.Scattering.sizeOf₂ (a φ₁ φ₂ n 0)) →
                    (∀ (φ₁ φ₂ : ℝ) (i j : Fin 2),
                        MeasureTheory.AEStronglyMeasurable
                          (fun ω =>
                            PhyslibColdAtoms.Scattering.counts
                              (PhyslibColdAtoms.Scattering.bothIn
                                (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)))
                              (g φ₁ φ₂ ω) i j)
                          ν) →
                      |PhyslibColdAtoms.Scattering.countCHSH
                              (fun φ₁ φ₂ i j =>
                                ∫ (ω : Ω),
                                  PhyslibColdAtoms.Scattering.counts
                                    (PhyslibColdAtoms.Scattering.bothIn
                                      (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)))
                                    (g φ₁ φ₂ ω) i j ∂ν)
                              a₀ a₁ b₀ b₁ -
                            PhyslibColdAtoms.Scattering.countCHSH
                              (fun φ₁ φ₂ =>
                                PhyslibColdAtoms.Scattering.counts
                                  (PhyslibColdAtoms.Scattering.bothIn
                                    (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)))
                                  (b₂ φ₁ φ₂ n ρ'))
                              a₀ a₁ b₀ b₁| <
                        ζ
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hF : Continuous F`
- `hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume`
- `hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G`
- `hp : p ≠ p'`
- `c₁ : (B.flying₁ M P₀ p p' T₁).Careful r₁ C X K`
- `c₂ : (B.flying₂ M P₀ p p' T₂).Careful r₂ C X K`
- `X0 : 0 ≤ X`
- `X1 : X ≤ 1`
- `h₁ : B.lasers.mirror₁.duration ≤ σ`
- `h₂ : B.lasers.mirror₂.duration ≤ σ`
- `j₁ : ρ₀ ≤ B.lasers.mirror₁.duration + T₁`
- `j₂ : ρ₀ ≤ B.lasers.mirror₂.duration + T₂`
- `k₁ : B.lasers.mirror₁.duration + T₁ + B.lasers.split₁.duration ≤ ρ'`
- `k₂ : B.lasers.mirror₂.duration + T₂ + B.lasers.split₂.duration ≤ ρ'`
- `hw : 2 * (w + η) ≤ ‖p' - p‖`
- `held : 0 < ∫ (P : PhyslibColdAtoms.Scattering.Space3) in Metric.ball P₀ w, PhyslibColdAtoms.Scattering.selWeight p p' (Metric.ball 0 η) ↑↑((PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) (F P))`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `hΦ : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.IsWaveOfPair M (t n) (fun P => ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD ⋯ (t n)) (F P))) (Φ n)`
- `fly : ∀ (φ₁ φ₂ : ℝ) (n : ℕ), PhyslibColdAtoms.Scattering.LadderFlight (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) r₁ r₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ n) (b φ₁ φ₂ n)`
- `start : ∀ (φ₁ φ₂ : ℝ) (n : ℕ) (i : Fin 2 × Fin 2), ↑↑(a φ₁ φ₂ n 0 (PhyslibColdAtoms.Scattering.rung₂ i)) =ᵐ[MeasureTheory.volume] fun κ => PhyslibQuantumMechanics.Bragg.ph (t n * (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) * PhyslibColdAtoms.Scattering.nearSelected p p' (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) (Φ n) i κ`
- `empty : ∀ (φ₁ φ₂ : ℝ) (n : ℕ) (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), (∀ (i : Fin 2 × Fin 2), j ≠ PhyslibColdAtoms.Scattering.rung₂ i) → a φ₁ φ₂ n 0 j = 0`

## C. Two Gaussian atoms

### `PhyslibColdAtoms.Scattering.SixTail.ladder_two_gaussian_chsh_stable`

**Two Gaussian atoms reach `2√2` also when the pulses drive every rung of the ladder, and small further errors cost little.** For any `δ > 0` there is a bound `ε₀` that depends only on `δ`. The pulses must
cost at most `ε₀` (`E.cost`, `E.mismatch`), and the product of `K`, their largest strength times their duration, and the amplitude `X` that one pulse sends astray must be at most `ε₀`. The amplitudes `g` of
the trials `ω` may be off from those on the ladders by the part `y ≤ ε₀`, and `S` comes from the mean counts. The window for the total momentum is narrower than half of the momentum that the lasers give. The number of
further rungs is any finite number, and doesn't enter the bounds.

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.ladder_two_gaussian_chsh_stable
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
                                                          {r₂ : ρ₂ → ℤ} {C X K y : ℝ}, 0 ≤ X → ⋯
```

Hypotheses:

- `H : PhyslibColdAtoms.Scattering.SixTail L D R κ₀`
- `h0 : L.outerSin 0 ≠ 0`
- `ha : L.scatteringLength ≠ 0`
- `hδ : 0 < «δ»`

### `PhyslibColdAtoms.Scattering.SixTail.ladder_two_gaussian_chsh_near_max`

**Two Gaussian atoms reach `2√2` also when the pulses drive every rung of the ladder.** For any `δ > 0` there is a bound `ε₀` that depends only on `δ`. The pulses must cost at most `ε₀`
(`E.cost`, `E.mismatch`), and the product of `K`, their largest strength times their duration, and the amplitude `X` that one pulse sends astray must be at most `ε₀`. The window for the total momentum is narrower than half of the
momentum that the lasers give. The number of further rungs is any finite number, and doesn't enter the bounds.

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.ladder_two_gaussian_chsh_near_max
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
                                                          {r₂ : ρ₂ → ℤ} {C X K : ℝ}, 0 ≤ X → ⋯
```

Hypotheses:

- `H : PhyslibColdAtoms.Scattering.SixTail L D R κ₀`
- `h0 : L.outerSin 0 ≠ 0`
- `ha : L.scatteringLength ≠ 0`
- `hδ : 0 < «δ»`
