# `S > 2√2 - δ` with pulse errors of the order `√δ`

Module `PhyslibColdAtoms.Scattering.SquareBell`, source [`PhyslibColdAtoms/Scattering/SquareBell.lean`](../../../PhyslibColdAtoms/Scattering/SquareBell.lean).

## Overview

`LadderBell` and `SweptBell` allow pulse errors of the order `δ`, whatever their cause. Real pulses can do better, because the lasers of one atom don't change what the outcome of the other atom says about the pair. So the
other rungs of the momentum ladder and a wander of the laser phases cost `S` only the square of the part `Z` by which they change the amplitudes, and `Z² ≤ δ/50` is enough for `S > 2√2 - δ`.

For pulses with the largest strength times duration `K` that send at most the amplitude `X` astray, in beams of at most the relative strength `C`, and an area `∫ Ω|ϑ| ≤ Y` for each pulse with the wander `ϑ`
of its phase, this part is `Z = (30 K + 20) X (1 + 2X) + 4 C Y` (`offBy`).

## Key results

* `SixTail.swept_two_gaussian_chsh_square` : **two Gaussian atoms reach `S > 2√2 - δ` for `Z² ≤ δ/50`**, for `S` from the mean counts over all wanders.
* `SixTail.ladder_two_gaussian_chsh_square` : the same without a wander.

## Hypotheses

Those of `SweptBell`, for `δ ≤ 1/5`, and that the wander of the lasers of one atom doesn't depend on the laser phase that is chosen for the other atom. The two wanders may have a common cause that differs from trial to trial.

### `PhyslibColdAtoms.Scattering.model_best`

When the pairs of ideal pulses have almost `S = 2√2` after long flights, so has the model.

```lean
theorem PhyslibColdAtoms.Scattering.model_best {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom}
  {B σ ρ₀ ρ' ε : ℝ} (I : PhyslibColdAtoms.Scattering.InTime A₁ A₂ B σ ρ₀ ρ')
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (mD : MeasurableSet D)
  {f :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (hf :
    ∀ (i : Fin 2 × Fin 2),
      ∀ᵐ (κ :
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3),
        κ ∉ D → ↑↑(f i) κ = 0)
  (f0 : 0 < PhyslibColdAtoms.Scattering.sizeOf₂ f) {t : ℕ → ℝ}
  (ht : Filter.Tendsto t Filter.atTop Filter.atTop)
  {a b :
    ℝ →
      ℝ →
        ℕ →
          ℝ →
            Fin 2 × Fin 2 →
              ↥(PhyslibColdAtoms.Scattering.Packet
                  (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                    PhyslibColdAtoms.Scattering.Space3))}
  (fly :
    ∀ (φ₁ φ₂ : ℝ) (n : ℕ),
      PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ n) (b φ₁ φ₂ n))
  (start :
    ∀ (φ₁ φ₂ : ℝ),
      Filter.Tendsto (fun n => ‖a φ₁ φ₂ n 0 - PhyslibColdAtoms.Scattering.freeStart A₁ A₂ (t n) f‖)
        Filter.atTop (nhds 0))
  {a₀ a₁ b₀ b₁ : ℝ}
  (near :
    ∀ᶠ (n : ℕ) in Filter.atTop,
      2 * √2 - ε <
        PhyslibColdAtoms.Scattering.countCHSH
          (fun φ₁ φ₂ i j => PhyslibColdAtoms.Scattering.countIn D (b φ₁ φ₂ n ρ' (i, j))) a₀ a₁ b₀
          b₁) :
  2 * √2 - ε ≤
    PhyslibColdAtoms.Scattering.countCHSH
      (fun φ₁ φ₂ i j =>
        ∫ (κ :
          PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3),
          PhyslibColdAtoms.Scattering.modelCount A₁ A₂ φ₁ φ₂ (fun n => ↑↑(f n)) 0 i j κ)
      a₀ a₁ b₀ b₁
```

Hypotheses:

- `I : PhyslibColdAtoms.Scattering.InTime A₁ A₂ B σ ρ₀ ρ'`
- `mD : MeasurableSet D`
- `hf : ∀ (i : Fin 2 × Fin 2), ∀ᵐ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), κ ∉ D → ↑↑(f i) κ = 0`
- `f0 : 0 < PhyslibColdAtoms.Scattering.sizeOf₂ f`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `fly : ∀ (φ₁ φ₂ : ℝ) (n : ℕ), PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ n) (b φ₁ φ₂ n)`
- `start : ∀ (φ₁ φ₂ : ℝ), Filter.Tendsto (fun n => ‖a φ₁ φ₂ n 0 - PhyslibColdAtoms.Scattering.freeStart A₁ A₂ (t n) f‖) Filter.atTop (nhds 0)`
- `near : ∀ᶠ (n : ℕ) in Filter.atTop, 2 * √2 - ε < PhyslibColdAtoms.Scattering.countCHSH (fun φ₁ φ₂ i j => PhyslibColdAtoms.Scattering.countIn D (b φ₁ φ₂ n ρ' (i, j))) a₀ a₁ b₀ b₁`

### `PhyslibColdAtoms.Scattering.AtomLasers.eventually_square_of_two`

The same as `AtomLasers.eventually_square`, from flights of the two states alone that end with almost `S = 2√2`.

```lean
theorem PhyslibColdAtoms.Scattering.AtomLasers.eventually_square_of_two {ρ₁ ρ₂ : Type} [Fintype ρ₁]
  [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂] {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom}
  {C₁ C₂ : Type} {B B₁ B₂ z σ ρ₀ ρ' : ℝ} {k₁ : PhyslibColdAtoms.Scattering.AtomLasers A₁ ρ₁ C₁ B₁}
  {k₂ : PhyslibColdAtoms.Scattering.AtomLasers A₂ ρ₂ C₂ B₂}
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (N : k₁.Near k₂ D σ ρ₀ ρ' z) (z0 : 0 ≤ z) (I : PhyslibColdAtoms.Scattering.InTime A₁ A₂ B σ ρ₀ ρ')
  (mD : MeasurableSet D)
  {f :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (hf :
    ∀ (i : Fin 2 × Fin 2),
      ∀ᵐ (κ :
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3),
        κ ∉ D → ↑↑(f i) κ = 0)
  (f0 : 0 < PhyslibColdAtoms.Scattering.sizeOf₂ f) {«δ» : ℝ} (δ0 : 0 < «δ») (δ1 : «δ» ≤ 1 / 5)
  (off : z ^ 2 ≤ «δ» / 50) {a₀ a₁ b₀ b₁ : ℝ} {t : ℕ → ℝ}
  (ht : Filter.Tendsto t Filter.atTop Filter.atTop)
  {ψ :
    ℕ →
      Fin 2 × Fin 2 →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (hψ :
    Filter.Tendsto (fun n => ‖ψ n - PhyslibColdAtoms.Scattering.freeStart A₁ A₂ (t n) f‖)
      Filter.atTop (nhds 0))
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
          PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ (t m) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ m)
            (b φ₁ φ₂ m)) →
        (∀ (φ₁ φ₂ : ℝ) (m : ℕ), a φ₁ φ₂ m 0 = ψ m) →
          ∀ᶠ (m : ℕ) in Filter.atTop,
            2 * √2 - «δ» / 5000 <
              PhyslibColdAtoms.Scattering.countCHSH
                (fun φ₁ φ₂ i j => PhyslibColdAtoms.Scattering.countIn D (b φ₁ φ₂ m ρ' (i, j))) a₀ a₁
                b₀ b₁)
  {Ω : Type} [MeasurableSpace Ω] (ν : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure ν] {d₁ : ℝ → ℕ → Ω → C₁} {d₂ : ℝ → ℕ → Ω → C₂}
  {a b :
    ℝ →
      ℝ →
        ℕ →
          Ω →
            ℝ →
              (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
                ↥(PhyslibColdAtoms.Scattering.Packet
                    (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                      PhyslibColdAtoms.Scattering.Space3))}
  (fly :
    ∀ (φ₁ φ₂ : ℝ) (m : ℕ) (ω : Ω),
      k₁.Flight k₂ (d₁ φ₁ m ω) (d₂ φ₂ m ω) (t m) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ m ω) (b φ₁ φ₂ m ω))
  (begins : ∀ (φ₁ φ₂ : ℝ) (m : ℕ) (ω : Ω), a φ₁ φ₂ m ω 0 = PhyslibColdAtoms.Scattering.extend (ψ m))
  (meas :
    ∀ (φ₁ φ₂ : ℝ) (m : ℕ) (i j : Fin 2),
      MeasureTheory.AEStronglyMeasurable
        (fun ω =>
          PhyslibColdAtoms.Scattering.countIn D
            (b φ₁ φ₂ m ω ρ' (PhyslibColdAtoms.Scattering.rung₂ (i, j))))
        ν) :
  ∀ᶠ (m : ℕ) in Filter.atTop,
    2 * √2 - «δ» <
      PhyslibColdAtoms.Scattering.countCHSH
        (fun φ₁ φ₂ i j =>
          ∫ (ω : Ω),
            PhyslibColdAtoms.Scattering.countIn D
              (b φ₁ φ₂ m ω ρ' (PhyslibColdAtoms.Scattering.rung₂ (i, j))) ∂ν)
        a₀ a₁ b₀ b₁
```

Hypotheses:

- `N : k₁.Near k₂ D σ ρ₀ ρ' z`
- `z0 : 0 ≤ z`
- `I : PhyslibColdAtoms.Scattering.InTime A₁ A₂ B σ ρ₀ ρ'`
- `mD : MeasurableSet D`
- `hf : ∀ (i : Fin 2 × Fin 2), ∀ᵐ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), κ ∉ D → ↑↑(f i) κ = 0`
- `f0 : 0 < PhyslibColdAtoms.Scattering.sizeOf₂ f`
- `δ0 : 0 < «δ»`
- `δ1 : «δ» ≤ 1 / 5`
- `off : z ^ 2 ≤ «δ» / 50`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `hψ : Filter.Tendsto (fun n => ‖ψ n - PhyslibColdAtoms.Scattering.freeStart A₁ A₂ (t n) f‖) Filter.atTop (nhds 0)`
- `two : ∀ {a b : ℝ → ℝ → ℕ → ℝ → Fin 2 × Fin 2 → ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3))}, (∀ (φ₁ φ₂ : ℝ) (m : ℕ), PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ (t m) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ m) (b φ₁ φ₂ m)) → (∀ (φ₁ φ₂ : ℝ) (m : ℕ), a φ₁ φ₂ m 0 = ψ m) → ∀ᶠ (m : ℕ) in Filter.atTop, 2 * √2 - «δ» / 5000 < PhyslibColdAtoms.Scattering.countCHSH (fun φ₁ φ₂ i j => PhyslibColdAtoms.Scattering.countIn D (b φ₁ φ₂ m ρ' (i, j))) a₀ a₁ b₀ b₁`
- `[MeasureTheory.IsProbabilityMeasure ν]`
- `fly : ∀ (φ₁ φ₂ : ℝ) (m : ℕ) (ω : Ω), k₁.Flight k₂ (d₁ φ₁ m ω) (d₂ φ₂ m ω) (t m) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ m ω) (b φ₁ φ₂ m ω)`
- `begins : ∀ (φ₁ φ₂ : ℝ) (m : ℕ) (ω : Ω), a φ₁ φ₂ m ω 0 = PhyslibColdAtoms.Scattering.extend (ψ m)`
- `meas : ∀ (φ₁ φ₂ : ℝ) (m : ℕ) (i j : Fin 2), MeasureTheory.AEStronglyMeasurable (fun ω => PhyslibColdAtoms.Scattering.countIn D (b φ₁ φ₂ m ω ρ' (PhyslibColdAtoms.Scattering.rung₂ (i, j)))) ν`

### `PhyslibColdAtoms.Scattering.LongTail.exists_final`

The part of the wave with the selected momenta, long after the collision.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.exists_final {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (M : PhyslibColdAtoms.Scattering.TwoMasses)
  {F : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume)
  {G : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G)
  (P₀ p p' : PhyslibColdAtoms.Scattering.Space3) {w η : ℝ}
  (held :
    0 <
      ∫ (P : PhyslibColdAtoms.Scattering.Space3) in Metric.ball P₀ w,
        PhyslibColdAtoms.Scattering.selWeight p p' (Metric.ball 0 η)
          ↑↑((PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) (F P)))
  (mE : MeasurableSet (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) :
  ∃ f,
    (f = fun i =>
        MeasureTheory.MemLp.toLp
          (PhyslibColdAtoms.Scattering.nearSelected p p'
            (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) G i)
          ⋯) ∧
      (∀ (i : Fin 2 × Fin 2),
          ∀ᵐ (κ :
            PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3),
            κ ∉
                PhyslibColdAtoms.Scattering.bothIn
                  (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) →
              ↑↑(f i) κ = 0) ∧
        0 < PhyslibColdAtoms.Scattering.sizeOf₂ f
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume`
- `hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G`
- `held : 0 < ∫ (P : PhyslibColdAtoms.Scattering.Space3) in Metric.ball P₀ w, PhyslibColdAtoms.Scattering.selWeight p p' (Metric.ball 0 η) ↑↑((PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) (F P))`
- `mE : MeasurableSet (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))`

### `PhyslibColdAtoms.Scattering.LongTail.lasers_square_chsh`

**`S` of a colliding pair with any lasers that are near ideal.** When all flights of the two states alone end with almost `S = 2√2` (`two`), the real lasers give `S > 2√2 - δ`, if they change the amplitudes by at most the part `z` and its
square is at most `δ/50`.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.lasers_square_chsh {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (M : PhyslibColdAtoms.Scattering.TwoMasses)
  {F : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hF : Continuous F) (hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume)
  {G : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G) {ρ₁ ρ₂ : Type} [Fintype ρ₁]
  [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂] (B : PhyslibColdAtoms.Scattering.BraggBeams)
  {C B₁ B₂ z : ℝ} (P₀ : PhyslibColdAtoms.Scattering.Space3)
  {p p' : PhyslibColdAtoms.Scattering.Space3} (hp : p ≠ p') {T₁ T₂ σ ρ₀ ρ' : ℝ} {C₁ C₂ : Type}
  {k₁ : PhyslibColdAtoms.Scattering.AtomLasers (B.flying₁ M P₀ p p' T₁) ρ₁ C₁ B₁}
  {k₂ : PhyslibColdAtoms.Scattering.AtomLasers (B.flying₂ M P₀ p p' T₂) ρ₂ C₂ B₂} (z0 : 0 ≤ z)
  (hC :
    ∀ (κ : PhyslibColdAtoms.Scattering.Space3),
      (B.flying₁ M P₀ p p' T₁).mirrorBeam.strength κ ≤ C ∧
        (B.flying₁ M P₀ p p' T₁).splitBeam.strength κ ≤ C ∧
          (B.flying₂ M P₀ p p' T₂).mirrorBeam.strength κ ≤ C ∧
            (B.flying₂ M P₀ p p' T₂).splitBeam.strength κ ≤ C)
  {«δ» : ℝ} (hδ : 0 < «δ») (hδ' : «δ» ≤ 1 / 5) (off : z ^ 2 ≤ «δ» / 50)
  (g₁ : B.lasers.mirror₁.duration ≤ σ) (g₂ : B.lasers.mirror₂.duration ≤ σ)
  (j₁ : ρ₀ ≤ B.lasers.mirror₁.duration + T₁) (j₂ : ρ₀ ≤ B.lasers.mirror₂.duration + T₂)
  (g₃ : B.lasers.mirror₁.duration + T₁ + B.lasers.split₁.duration ≤ ρ')
  (g₄ : B.lasers.mirror₂.duration + T₂ + B.lasers.split₂.duration ≤ ρ') {w η : ℝ}
  (N :
    k₁.Near k₂
      (PhyslibColdAtoms.Scattering.bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) σ ρ₀ ρ'
      z)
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
  {Ω : Type} [MeasurableSpace Ω] (ν : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure ν] {d₁ : ℝ → ℕ → Ω → C₁} {d₂ : ℝ → ℕ → Ω → C₂}
  {a b :
    ℝ →
      ℝ →
        ℕ →
          Ω →
            ℝ →
              (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
                ↥(PhyslibColdAtoms.Scattering.Packet
                    (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                      PhyslibColdAtoms.Scattering.Space3))}
  (fly :
    ∀ (φ₁ φ₂ : ℝ) (m : ℕ) (ω : Ω),
      k₁.Flight k₂ (d₁ φ₁ m ω) (d₂ φ₂ m ω) (t m) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ m ω) (b φ₁ φ₂ m ω))
  (start :
    ∀ (φ₁ φ₂ : ℝ) (m : ℕ) (ω : Ω) (i : Fin 2 × Fin 2),
      ↑↑(a φ₁ φ₂ m ω 0 (PhyslibColdAtoms.Scattering.rung₂ i)) =ᵐ[MeasureTheory.volume] fun κ =>
        PhyslibQuantumMechanics.Bragg.ph
            (t m *
              (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) *
          PhyslibColdAtoms.Scattering.nearSelected p p'
            (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) (Φ m) i κ)
  (empty :
    ∀ (φ₁ φ₂ : ℝ) (m : ℕ) (ω : Ω) (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)),
      (∀ (i : Fin 2 × Fin 2), j ≠ PhyslibColdAtoms.Scattering.rung₂ i) → a φ₁ φ₂ m ω 0 j = 0)
  (meas :
    ∀ (φ₁ φ₂ : ℝ) (m : ℕ) (i j : Fin 2),
      MeasureTheory.AEStronglyMeasurable
        (fun ω =>
          PhyslibColdAtoms.Scattering.countIn
            (PhyslibColdAtoms.Scattering.bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)))
            (b φ₁ φ₂ m ω ρ' (PhyslibColdAtoms.Scattering.rung₂ (i, j))))
        ν) :
  ∀ᶠ (m : ℕ) in Filter.atTop,
    2 * √2 - «δ» <
      PhyslibColdAtoms.Scattering.countCHSH
        (fun φ₁ φ₂ i j =>
          ∫ (ω : Ω),
            PhyslibColdAtoms.Scattering.countIn
              (PhyslibColdAtoms.Scattering.bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)))
              (b φ₁ φ₂ m ω ρ' (PhyslibColdAtoms.Scattering.rung₂ (i, j))) ∂ν)
        a₀ a₁ b₀ b₁
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hF : Continuous F`
- `hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume`
- `hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G`
- `hp : p ≠ p'`
- `z0 : 0 ≤ z`
- `hC : ∀ (κ : PhyslibColdAtoms.Scattering.Space3), (B.flying₁ M P₀ p p' T₁).mirrorBeam.strength κ ≤ C ∧ (B.flying₁ M P₀ p p' T₁).splitBeam.strength κ ≤ C ∧ (B.flying₂ M P₀ p p' T₂).mirrorBeam.strength κ ≤ C ∧ (B.flying₂ M P₀ p p' T₂).splitBeam.strength κ ≤ C`
- `hδ : 0 < «δ»`
- `hδ' : «δ» ≤ 1 / 5`
- `off : z ^ 2 ≤ «δ» / 50`
- `g₁ : B.lasers.mirror₁.duration ≤ σ`
- `g₂ : B.lasers.mirror₂.duration ≤ σ`
- `j₁ : ρ₀ ≤ B.lasers.mirror₁.duration + T₁`
- `j₂ : ρ₀ ≤ B.lasers.mirror₂.duration + T₂`
- `g₃ : B.lasers.mirror₁.duration + T₁ + B.lasers.split₁.duration ≤ ρ'`
- `g₄ : B.lasers.mirror₂.duration + T₂ + B.lasers.split₂.duration ≤ ρ'`
- `N : k₁.Near k₂ (PhyslibColdAtoms.Scattering.bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) σ ρ₀ ρ' z`
- `held : 0 < ∫ (P : PhyslibColdAtoms.Scattering.Space3) in Metric.ball P₀ w, PhyslibColdAtoms.Scattering.selWeight p p' (Metric.ball 0 η) ↑↑((PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) (F P))`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `hΦ : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.IsWaveOfPair M (t n) (fun P => ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD ⋯ (t n)) (F P))) (Φ n)`
- `two : ∀ {a b : ℝ → ℝ → ℕ → ℝ → Fin 2 × Fin 2 → ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3))}, (∀ (φ₁ φ₂ : ℝ) (m : ℕ), PhyslibColdAtoms.Scattering.PairFlight (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) (t m) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ m) (b φ₁ φ₂ m)) → (∀ (φ₁ φ₂ : ℝ) (m : ℕ) (i : Fin 2 × Fin 2), ↑↑(a φ₁ φ₂ m 0 i) =ᵐ[MeasureTheory.volume] fun κ => PhyslibQuantumMechanics.Bragg.ph (t m * (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) * PhyslibColdAtoms.Scattering.nearSelected p p' (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) (Φ m) i κ) → ∀ᶠ (m : ℕ) in Filter.atTop, 2 * √2 - «δ» / 5000 < PhyslibColdAtoms.Scattering.countCHSH (fun φ₁ φ₂ i j => PhyslibColdAtoms.Scattering.countIn (PhyslibColdAtoms.Scattering.bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) (b φ₁ φ₂ m ρ' (i, j))) a₀ a₁ b₀ b₁`
- `[MeasureTheory.IsProbabilityMeasure ν]`
- `fly : ∀ (φ₁ φ₂ : ℝ) (m : ℕ) (ω : Ω), k₁.Flight k₂ (d₁ φ₁ m ω) (d₂ φ₂ m ω) (t m) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ m ω) (b φ₁ φ₂ m ω)`
- `start : ∀ (φ₁ φ₂ : ℝ) (m : ℕ) (ω : Ω) (i : Fin 2 × Fin 2), ↑↑(a φ₁ φ₂ m ω 0 (PhyslibColdAtoms.Scattering.rung₂ i)) =ᵐ[MeasureTheory.volume] fun κ => PhyslibQuantumMechanics.Bragg.ph (t m * (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) * PhyslibColdAtoms.Scattering.nearSelected p p' (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) (Φ m) i κ`
- `empty : ∀ (φ₁ φ₂ : ℝ) (m : ℕ) (ω : Ω) (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), (∀ (i : Fin 2 × Fin 2), j ≠ PhyslibColdAtoms.Scattering.rung₂ i) → a φ₁ φ₂ m ω 0 j = 0`
- `meas : ∀ (φ₁ φ₂ : ℝ) (m : ℕ) (i j : Fin 2), MeasureTheory.AEStronglyMeasurable (fun ω => PhyslibColdAtoms.Scattering.countIn (PhyslibColdAtoms.Scattering.bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) (b φ₁ φ₂ m ω ρ' (PhyslibColdAtoms.Scattering.rung₂ (i, j)))) ν`

### `PhyslibColdAtoms.Scattering.LongTail.square_chsh`

**`S` of a colliding pair with real pulses.** When all flights of the two states alone end with almost `S = 2√2` (`two`), the real pulses give `S > 2√2 - δ`, if they change the amplitudes by at most the part `offBy` and its
square is at most `δ/50`.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.square_chsh {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (M : PhyslibColdAtoms.Scattering.TwoMasses)
  {F : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hF : Continuous F) (hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume)
  {G : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G) {ρ₁ ρ₂ : Type} [Fintype ρ₁]
  [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂] {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ}
  (B : PhyslibColdAtoms.Scattering.BraggBeams) {C X K Y : ℝ}
  (P₀ : PhyslibColdAtoms.Scattering.Space3) {p p' : PhyslibColdAtoms.Scattering.Space3}
  (hp : p ≠ p') {T₁ T₂ σ ρ₀ ρ' : ℝ} (c₁ : (B.flying₁ M P₀ p p' T₁).Careful r₁ C X K)
  (c₂ : (B.flying₂ M P₀ p p' T₂).Careful r₂ C X K) (X0 : 0 ≤ X) (X1 : X ≤ 1) {«δ» : ℝ}
  (hδ : 0 < «δ») (hδ' : «δ» ≤ 1 / 5)
  (off : PhyslibColdAtoms.Scattering.offBy C X K Y ^ 2 ≤ «δ» / 50)
  (g₁ : B.lasers.mirror₁.duration ≤ σ) (g₂ : B.lasers.mirror₂.duration ≤ σ)
  (j₁ : ρ₀ ≤ B.lasers.mirror₁.duration + T₁) (j₂ : ρ₀ ≤ B.lasers.mirror₂.duration + T₂)
  (g₃ : B.lasers.mirror₁.duration + T₁ + B.lasers.split₁.duration ≤ ρ')
  (g₄ : B.lasers.mirror₂.duration + T₂ + B.lasers.split₂.duration ≤ ρ') {w η : ℝ}
  (hη2 : 2 * (w + η) ≤ ‖p' - p‖)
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
  {Ω : Type} [MeasurableSpace Ω] (ν : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure ν] {d₁ d₂ : ℝ → ℕ → Ω → PhyslibColdAtoms.Scattering.Drift}
  (hW :
    ∀ (φ₁ φ₂ : ℝ) (m : ℕ) (ω : Ω),
      ((d₁ φ₁ m ω).both (d₂ φ₂ m ω)).Within (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) Y)
  {a b :
    ℝ →
      ℝ →
        ℕ →
          Ω →
            ℝ →
              (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
                ↥(PhyslibColdAtoms.Scattering.Packet
                    (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                      PhyslibColdAtoms.Scattering.Space3))}
  (fly :
    ∀ (φ₁ φ₂ : ℝ) (m : ℕ) (ω : Ω),
      PhyslibColdAtoms.Scattering.SweptFlight (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) r₁
        r₂ ((d₁ φ₁ m ω).both (d₂ φ₂ m ω)) (t m) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ m ω) (b φ₁ φ₂ m ω))
  (start :
    ∀ (φ₁ φ₂ : ℝ) (m : ℕ) (ω : Ω) (i : Fin 2 × Fin 2),
      ↑↑(a φ₁ φ₂ m ω 0 (PhyslibColdAtoms.Scattering.rung₂ i)) =ᵐ[MeasureTheory.volume] fun κ =>
        PhyslibQuantumMechanics.Bragg.ph
            (t m *
              (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) *
          PhyslibColdAtoms.Scattering.nearSelected p p'
            (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) (Φ m) i κ)
  (empty :
    ∀ (φ₁ φ₂ : ℝ) (m : ℕ) (ω : Ω) (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)),
      (∀ (i : Fin 2 × Fin 2), j ≠ PhyslibColdAtoms.Scattering.rung₂ i) → a φ₁ φ₂ m ω 0 j = 0)
  (meas :
    ∀ (φ₁ φ₂ : ℝ) (m : ℕ) (i j : Fin 2),
      MeasureTheory.AEStronglyMeasurable
        (fun ω =>
          PhyslibColdAtoms.Scattering.countIn
            (PhyslibColdAtoms.Scattering.bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)))
            (b φ₁ φ₂ m ω ρ' (PhyslibColdAtoms.Scattering.rung₂ (i, j))))
        ν) :
  ∀ᶠ (m : ℕ) in Filter.atTop,
    2 * √2 - «δ» <
      PhyslibColdAtoms.Scattering.countCHSH
        (fun φ₁ φ₂ i j =>
          ∫ (ω : Ω),
            PhyslibColdAtoms.Scattering.countIn
              (PhyslibColdAtoms.Scattering.bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)))
              (b φ₁ φ₂ m ω ρ' (PhyslibColdAtoms.Scattering.rung₂ (i, j))) ∂ν)
        a₀ a₁ b₀ b₁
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
- `hδ : 0 < «δ»`
- `hδ' : «δ» ≤ 1 / 5`
- `off : PhyslibColdAtoms.Scattering.offBy C X K Y ^ 2 ≤ «δ» / 50`
- `g₁ : B.lasers.mirror₁.duration ≤ σ`
- `g₂ : B.lasers.mirror₂.duration ≤ σ`
- `j₁ : ρ₀ ≤ B.lasers.mirror₁.duration + T₁`
- `j₂ : ρ₀ ≤ B.lasers.mirror₂.duration + T₂`
- `g₃ : B.lasers.mirror₁.duration + T₁ + B.lasers.split₁.duration ≤ ρ'`
- `g₄ : B.lasers.mirror₂.duration + T₂ + B.lasers.split₂.duration ≤ ρ'`
- `hη2 : 2 * (w + η) ≤ ‖p' - p‖`
- `held : 0 < ∫ (P : PhyslibColdAtoms.Scattering.Space3) in Metric.ball P₀ w, PhyslibColdAtoms.Scattering.selWeight p p' (Metric.ball 0 η) ↑↑((PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) (F P))`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `hΦ : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.IsWaveOfPair M (t n) (fun P => ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD ⋯ (t n)) (F P))) (Φ n)`
- `two : ∀ {a b : ℝ → ℝ → ℕ → ℝ → Fin 2 × Fin 2 → ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3))}, (∀ (φ₁ φ₂ : ℝ) (m : ℕ), PhyslibColdAtoms.Scattering.PairFlight (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) (t m) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ m) (b φ₁ φ₂ m)) → (∀ (φ₁ φ₂ : ℝ) (m : ℕ) (i : Fin 2 × Fin 2), ↑↑(a φ₁ φ₂ m 0 i) =ᵐ[MeasureTheory.volume] fun κ => PhyslibQuantumMechanics.Bragg.ph (t m * (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) * PhyslibColdAtoms.Scattering.nearSelected p p' (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) (Φ m) i κ) → ∀ᶠ (m : ℕ) in Filter.atTop, 2 * √2 - «δ» / 5000 < PhyslibColdAtoms.Scattering.countCHSH (fun φ₁ φ₂ i j => PhyslibColdAtoms.Scattering.countIn (PhyslibColdAtoms.Scattering.bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) (b φ₁ φ₂ m ρ' (i, j))) a₀ a₁ b₀ b₁`
- `[MeasureTheory.IsProbabilityMeasure ν]`
- `hW : ∀ (φ₁ φ₂ : ℝ) (m : ℕ) (ω : Ω), ((d₁ φ₁ m ω).both (d₂ φ₂ m ω)).Within (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) Y`
- `fly : ∀ (φ₁ φ₂ : ℝ) (m : ℕ) (ω : Ω), PhyslibColdAtoms.Scattering.SweptFlight (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) r₁ r₂ ((d₁ φ₁ m ω).both (d₂ φ₂ m ω)) (t m) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ m ω) (b φ₁ φ₂ m ω)`
- `start : ∀ (φ₁ φ₂ : ℝ) (m : ℕ) (ω : Ω) (i : Fin 2 × Fin 2), ↑↑(a φ₁ φ₂ m ω 0 (PhyslibColdAtoms.Scattering.rung₂ i)) =ᵐ[MeasureTheory.volume] fun κ => PhyslibQuantumMechanics.Bragg.ph (t m * (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) * PhyslibColdAtoms.Scattering.nearSelected p p' (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) (Φ m) i κ`
- `empty : ∀ (φ₁ φ₂ : ℝ) (m : ℕ) (ω : Ω) (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), (∀ (i : Fin 2 × Fin 2), j ≠ PhyslibColdAtoms.Scattering.rung₂ i) → a φ₁ φ₂ m ω 0 j = 0`
- `meas : ∀ (φ₁ φ₂ : ℝ) (m : ℕ) (i j : Fin 2), MeasureTheory.AEStronglyMeasurable (fun ω => PhyslibColdAtoms.Scattering.countIn (PhyslibColdAtoms.Scattering.bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) (b φ₁ φ₂ m ω ρ' (PhyslibColdAtoms.Scattering.rung₂ (i, j)))) ν`

### `PhyslibColdAtoms.Scattering.SixTail.swept_two_gaussian_chsh_square`

**Two Gaussian atoms reach `S > 2√2 - δ` with pulse errors of the order `√δ`.** The real pulses also reach any number of other rungs, and the laser phases wander, for each atom in a way of its own (`d₁`, `d₂`) that may
differ from trial to trial (`ω`). Together this changes the amplitudes by at most the part `offBy C X K Y = (30 K + 20) X (1 + 2X) + 4 C Y`. The square of this part may be up to `δ/50`. The cost of the pulse shapes on the two states has
to be at most `ε₀`, which depends only on `δ`, as in `swept_two_gaussian_chsh_near_max`.

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.swept_two_gaussian_chsh_square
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
- `hδ' : «δ» ≤ 1 / 5`

### `PhyslibColdAtoms.Scattering.SixTail.ladder_two_gaussian_chsh_square`

**Two Gaussian atoms on the whole ladders reach `S > 2√2 - δ` with pulse errors of the order `√δ`.** The same as `swept_two_gaussian_chsh_square` for lasers of constant frequency.

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.ladder_two_gaussian_chsh_square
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
- `hδ' : «δ» ≤ 1 / 5`
