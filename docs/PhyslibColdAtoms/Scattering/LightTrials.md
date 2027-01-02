# Several pairs in a trial, for atoms with excited states in beams of light

Module `PhyslibColdAtoms.Scattering.LightTrials`, source [`PhyslibColdAtoms/Scattering/LightTrials.lean`](../../../PhyslibColdAtoms/Scattering/LightTrials.lean).

## Overview

`LightBell` gets `S` for one pair in each trial. A real cloud gives several pairs at once, and the detectors can't tell which atoms belong together. This file adds these accidental coincidences for atoms with excited states that emit photons,
with the bounded force between the atoms of a pair.

## Key results

* `LightAtom.Even` : the coupling among the excited states and what they go on to has uniformly continuous profiles, `LightAtom.InField.even` : it does for an atom in the quantum field.
* `LongTail.forced_trials_chsh` : `S` from whole trials for any lasers that are near ideal.
* `SixTail.light_trials_two_gaussian_chsh_square` : **two Gaussian atoms with excited states reach `S > 2√2 - δ - ε - C' g/l` from whole trials with several pairs.**

## Hypotheses

Those of `LightBell` except that a trial may have any number of pairs, which are independent of each other and meet the same lasers in all trials, and beams that are uniformly continuous.

## A. Light has even beams

### `PhyslibColdAtoms.Scattering.uniformContinuous_sqrt_comp`

The square root of a uniformly continuous profile is uniformly continuous.

```lean
theorem PhyslibColdAtoms.Scattering.uniformContinuous_sqrt_comp.{u_1} {S : Type u_1} [PseudoMetricSpace S]
  {g : S → ℝ} (g0 : ∀ (v : S), 0 ≤ g v) (h : UniformContinuous g) :
  UniformContinuous fun v => √(g v)
```

Hypotheses:

- `g0 : ∀ (v : S), 0 ≤ g v`
- `h : UniformContinuous g`

### `PhyslibColdAtoms.Scattering.LightAtom.Even`

**The beams of the atom and all that couples the states around it have uniformly continuous profiles.**

```lean
structure PhyslibColdAtoms.Scattering.LightAtom.Even {ρ ε : Type} {r : ρ → ℤ} {m : ε → Option ℤ}
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} (ℓ : PhyslibColdAtoms.Scattering.LightAtom A r m) :
  Prop
```

Definition:

```lean
structure Even (ℓ : LightAtom A r m) : Prop where
  mirror : UniformContinuous A.mirrorBeam.strength
  split : UniformContinuous A.splitBeam.strength
  around : ∀ i j, UniformContinuous (ℓ.around.profile i j)
  around' : ∀ φ i j, UniformContinuous ((ℓ.around' φ).profile i j)
```

### `PhyslibColdAtoms.Scattering.LightAtom.uniformContinuous_mirrorProfile`

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.uniformContinuous_mirrorProfile
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} (h : UniformContinuous A.mirrorBeam.strength) :
  UniformContinuous fun v => √(A.mirrorProfile v)
```

Hypotheses:

- `h : UniformContinuous A.mirrorBeam.strength`

### `PhyslibColdAtoms.Scattering.LightAtom.uniformContinuous_splitProfile`

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.uniformContinuous_splitProfile
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} (h : UniformContinuous A.splitBeam.strength) :
  UniformContinuous fun v => √(A.splitProfile v)
```

Hypotheses:

- `h : UniformContinuous A.splitBeam.strength`

### `PhyslibColdAtoms.Scattering.LightAtom.uniformContinuous_light`

The lasers of light have uniformly continuous profiles when the beams do.

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.uniformContinuous_light {ρ ε : Type} {r : ρ → ℤ}
  {m : ε → Option ℤ} {F : PhyslibColdAtoms.Scattering.LightFields} {φ₁ φ₂ T s₀ : ℝ}
  {E : Fin 2 ⊕ ρ → PhyslibColdAtoms.Scattering.Space3 → ℝ}
  {Q : PhyslibColdAtoms.Scattering.Lasers ε PhyslibColdAtoms.Scattering.Space3}
  {h : PhyslibColdAtoms.Scattering.Space3 → ℝ} [DecidableEq ρ] [DecidableEq ε]
  (hQ : ∀ (i j : ε), UniformContinuous (Q.profile i j)) (uh : UniformContinuous h)
  (i j : Fin 2 ⊕ ρ ⊕ ε) :
  UniformContinuous ((PhyslibColdAtoms.Scattering.lightLasers F φ₁ φ₂ E Q r m T s₀ h).profile i j)
```

Hypotheses:

- `hQ : ∀ (i j : ε), UniformContinuous (Q.profile i j)`
- `uh : UniformContinuous h`

### `PhyslibColdAtoms.Scattering.LightAtom.Beams.uniform`

**The lasers of an atom in even beams have uniformly continuous profiles.**

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.Beams.uniform {ρ ε : Type} {r : ρ → ℤ} {m : ε → Option ℤ}
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} [Fintype ρ] [Fintype ε] [DecidableEq ρ]
  [DecidableEq ε] {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r m}
  {D₁ : Set PhyslibColdAtoms.Scattering.Space3} {B w w' V β Y gM gS : ℝ}
  (c : ℓ.Beams D₁ B w w' V β Y gM gS) (h : ℓ.Even) : c.lasers.Uniform ()
```

Hypotheses:

- `c : ℓ.Beams D₁ B w w' V β Y gM gS`
- `h : ℓ.Even`

### `PhyslibColdAtoms.Scattering.LightAtom.InField.even`

**An atom in the quantum field has even lasers** when its beams are even.

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.InField.even {ρ : Type} {r : ρ → ℤ}
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} {X Γ K : Type} [Fintype K] [DecidableEq K] {N : ℕ}
  {x : X → ℤ} {γ : Γ → ℤ} {M : PhyslibColdAtoms.Scattering.FieldModes K}
  {photon : PhyslibColdAtoms.Scattering.Space3}
  {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r (PhyslibColdAtoms.Scattering.dressedRung x)}
  (h : ℓ.InField M γ photon) (h₁ : UniformContinuous A.mirrorBeam.strength)
  (h₂ : UniformContinuous A.splitBeam.strength) : ℓ.Even
```

Hypotheses:

- `h : ℓ.InField M γ photon`
- `h₁ : UniformContinuous A.mirrorBeam.strength`
- `h₂ : UniformContinuous A.splitBeam.strength`

### `PhyslibColdAtoms.Scattering.careful_of_beams`

The selected momenta of a window are few enough for the bounds on light.

```lean
theorem PhyslibColdAtoms.Scattering.careful_of_beams {ρ₁ ρ₂ ε₁ ε₂ : Type} [Fintype ε₁] [Fintype ε₂]
  {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {m₁ : ε₁ → Option ℤ} {m₂ : ε₂ → Option ℤ}
  {B : PhyslibColdAtoms.Scattering.BraggBeams} {M : PhyslibColdAtoms.Scattering.TwoMasses}
  {P₀ p p' : PhyslibColdAtoms.Scattering.Space3} {T₁ T₂ w η : ℝ}
  {ℓ₁ : PhyslibColdAtoms.Scattering.LightAtom (B.flying₁ M P₀ p p' T₁) r₁ m₁}
  {ℓ₂ : PhyslibColdAtoms.Scattering.LightAtom (B.flying₂ M P₀ p p' T₂) r₂ m₂}
  {C w₁ w₁' V₁ β₁ Y₁ gM₁ gS₁ w₂ w₂' V₂ β₂ Y₂ gM₂ gS₂ : ℝ} (hp : p ≠ p')
  (hη2 : 2 * (w + η) ≤ ‖p' - p‖)
  (c₁ :
    ℓ₁.Beams
      ((fun κ => WithLp.fst κ) ''
        PhyslibColdAtoms.Scattering.bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)))
      C w₁ w₁' V₁ β₁ Y₁ gM₁ gS₁)
  (c₂ :
    ℓ₂.Beams
      ((fun κ => WithLp.snd κ) ''
        PhyslibColdAtoms.Scattering.bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)))
      C w₂ w₂' V₂ β₂ Y₂ gM₂ gS₂) :
  ℓ₁.Careful
      ((fun κ => WithLp.fst κ) ''
        PhyslibColdAtoms.Scattering.bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)))
      C w₁ w₁' V₁ β₁ Y₁ gM₁ gS₁ ∧
    ℓ₂.Careful
      ((fun κ => WithLp.snd κ) ''
        PhyslibColdAtoms.Scattering.bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)))
      C w₂ w₂' V₂ β₂ Y₂ gM₂ gS₂
```

Hypotheses:

- `hp : p ≠ p'`
- `hη2 : 2 * (w + η) ≤ ‖p' - p‖`
- `c₁ : ℓ₁.Beams ((fun κ => WithLp.fst κ) '' PhyslibColdAtoms.Scattering.bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) C w₁ w₁' V₁ β₁ Y₁ gM₁ gS₁`
- `c₂ : ℓ₂.Beams ((fun κ => WithLp.snd κ) '' PhyslibColdAtoms.Scattering.bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) C w₂ w₂' V₂ β₂ Y₂ gM₂ gS₂`

## B. The colliding pair

### `PhyslibColdAtoms.Scattering.LongTail.forced_trials_chsh`

**`S` of colliding pairs from whole trials, for lasers that are near ideal and with a force between the atoms.** `χ` is the wave of the whole pair at the start of the pulses. The detectors see the label `r₁`, `r₂` of each atom in another state, which may be any.
`S` loses at most `10 g a / p` to the accidental coincidences. `p` is the chance that a pair is selected, and `a` the chance that two atoms of different pairs have offsets that fit together, both long after the collision and before the pulses.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.forced_trials_chsh {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  [DecidableEq ρ₁] [DecidableEq ρ₂] {L : PhyslibColdAtoms.Scattering.LongTail} {D R : ℝ}
  (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (M : PhyslibColdAtoms.Scattering.TwoMasses)
  {F : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hF : Continuous F) (hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume)
  {G : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G)
  (B : PhyslibColdAtoms.Scattering.BraggBeams) {C B₁ B₂ z : ℝ}
  (P₀ : PhyslibColdAtoms.Scattering.Space3) {p p' : PhyslibColdAtoms.Scattering.Space3}
  (hp : p ≠ p') {T₁ T₂ σ ρ₀ ρ' : ℝ} {C₁ C₂ : Type}
  {k₁ : PhyslibColdAtoms.Scattering.AtomLasers (B.flying₁ M P₀ p p' T₁) ρ₁ C₁ B₁}
  {k₂ : PhyslibColdAtoms.Scattering.AtomLasers (B.flying₂ M P₀ p p' T₂) ρ₂ C₂ B₂} (z0 : 0 ≤ z)
  (r₁ : ρ₁ → ℤ) (r₂ : ρ₂ → ℤ) (W : PhyslibColdAtoms.Scattering.PairForce (Fin 2 ⊕ ρ₁) (Fin 2 ⊕ ρ₂))
  {α₁ α₂ : ℝ} (a0 : 0 < α₁)
  (kin₁ : ∀ (i : Fin 2 ⊕ ρ₁), PhyslibColdAtoms.Scattering.FlyingAtom.Kinetic₁ α₁ (k₁.energy i))
  (kin₂ : ∀ (i : Fin 2 ⊕ ρ₂), PhyslibColdAtoms.Scattering.FlyingAtom.Kinetic₁ α₂ (k₂.energy i))
  (hC :
    ∀ (κ : PhyslibColdAtoms.Scattering.Space3),
      (B.flying₁ M P₀ p p' T₁).mirrorBeam.strength κ ≤ C ∧
        (B.flying₁ M P₀ p p' T₁).splitBeam.strength κ ≤ C ∧
          (B.flying₂ M P₀ p p' T₂).mirrorBeam.strength κ ≤ C ∧
            (B.flying₂ M P₀ p p' T₂).splitBeam.strength κ ≤ C)
  {«δ» : ℝ} (hδ : 0 < «δ») (hδ' : «δ» ≤ 1 / 5) (off : z ^ 2 ≤ «δ» / 60)
  (g₁ : B.lasers.mirror₁.duration ≤ σ) (g₂ : B.lasers.mirror₂.duration ≤ σ)
  (j₁ : ρ₀ ≤ B.lasers.mirror₁.duration + T₁) (j₂ : ρ₀ ≤ B.lasers.mirror₂.duration + T₂)
  (g₃ : B.lasers.mirror₁.duration + T₁ + B.lasers.split₁.duration ≤ ρ')
  (g₄ : B.lasers.mirror₂.duration + T₂ + B.lasers.split₂.duration ≤ ρ') {w η : ℝ} (hw : 0 < w)
  (hη2 : 2 * (w + η) ≤ ‖p' - p‖)
  (N :
    k₁.Near k₂
      (PhyslibColdAtoms.Scattering.bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) σ ρ₀ ρ'
      z)
  (held :
    0 <
      ∫ (P : PhyslibColdAtoms.Scattering.Space3) in Metric.ball P₀ w,
        PhyslibColdAtoms.Scattering.selWeight p p' (Metric.ball 0 η)
          ↑↑((PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) (F P)))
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
            2 * √2 - «δ» / 6000 <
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
  {c₁ : C₁} {c₂ : C₂} (u₁ : k₁.Uniform c₁) (u₂ : k₂.Uniform c₂)
  {a c b :
    ℝ →
      ℝ →
        ℕ →
          ℝ →
            (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
              ↥(PhyslibColdAtoms.Scattering.Packet
                  (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                    PhyslibColdAtoms.Scattering.Space3))}
  (fly :
    ∀ (φ₁ φ₂ : ℝ) (m : ℕ),
      k₁.ForcedFlight k₂ W c₁ c₂ (t m) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ m) (c φ₁ φ₂ m) (b φ₁ φ₂ m))
  (begins : ∀ (φ₁ φ₂ : ℝ) (m : ℕ), a φ₁ φ₂ m 0 = PhyslibColdAtoms.Scattering.extend (χ m)) {ε g : ℝ}
  (ε0 : 0 < ε) (g0 : 0 ≤ g) :
  ∀ᶠ (m : ℕ) in Filter.atTop,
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
                                  (PhyslibColdAtoms.Scattering.LongTail.wholeFinal hR hD M hF2 hG P₀
                                    p p'))
                                (M.selected (Metric.closedBall P₀ w) (Metric.closedBall 0 η)) /
                            (PhyslibColdAtoms.Scattering.sizeOf₂ f ^ 2 *
                              PhyslibColdAtoms.Scattering.sizeOf₂
                                  (PhyslibColdAtoms.Scattering.extend
                                    (PhyslibColdAtoms.Scattering.LongTail.wholeFinal hR hD M hF2 hG
                                      P₀ p p')) ^
                                2) <
                        PhyslibColdAtoms.Scattering.trialS (MeasureTheory.Measure.dirac ()) ρ e₁ e₂
                          (fun φ₁ φ₂ x => PhyslibColdAtoms.Scattering.pairLaw r₁ r₂ (b φ₁ φ₂ m ρ'))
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
- `hp : p ≠ p'`
- `z0 : 0 ≤ z`
- `a0 : 0 < α₁`
- `kin₁ : ∀ (i : Fin 2 ⊕ ρ₁), PhyslibColdAtoms.Scattering.FlyingAtom.Kinetic₁ α₁ (k₁.energy i)`
- `kin₂ : ∀ (i : Fin 2 ⊕ ρ₂), PhyslibColdAtoms.Scattering.FlyingAtom.Kinetic₁ α₂ (k₂.energy i)`
- `hC : ∀ (κ : PhyslibColdAtoms.Scattering.Space3), (B.flying₁ M P₀ p p' T₁).mirrorBeam.strength κ ≤ C ∧ (B.flying₁ M P₀ p p' T₁).splitBeam.strength κ ≤ C ∧ (B.flying₂ M P₀ p p' T₂).mirrorBeam.strength κ ≤ C ∧ (B.flying₂ M P₀ p p' T₂).splitBeam.strength κ ≤ C`
- `hδ : 0 < «δ»`
- `hδ' : «δ» ≤ 1 / 5`
- `off : z ^ 2 ≤ «δ» / 60`
- `g₁ : B.lasers.mirror₁.duration ≤ σ`
- `g₂ : B.lasers.mirror₂.duration ≤ σ`
- `j₁ : ρ₀ ≤ B.lasers.mirror₁.duration + T₁`
- `j₂ : ρ₀ ≤ B.lasers.mirror₂.duration + T₂`
- `g₃ : B.lasers.mirror₁.duration + T₁ + B.lasers.split₁.duration ≤ ρ'`
- `g₄ : B.lasers.mirror₂.duration + T₂ + B.lasers.split₂.duration ≤ ρ'`
- `hw : 0 < w`
- `hη2 : 2 * (w + η) ≤ ‖p' - p‖`
- `N : k₁.Near k₂ (PhyslibColdAtoms.Scattering.bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) σ ρ₀ ρ' z`
- `held : 0 < ∫ (P : PhyslibColdAtoms.Scattering.Space3) in Metric.ball P₀ w, PhyslibColdAtoms.Scattering.selWeight p p' (Metric.ball 0 η) ↑↑((PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) (F P))`
- `mE : MeasurableSet (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))`
- `hf : f = fun i => MeasureTheory.MemLp.toLp (PhyslibColdAtoms.Scattering.nearSelected p p' (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) G i) ⋯`
- `offD : ∀ (i : Fin 2 × Fin 2), ∀ᵐ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), κ ∉ PhyslibColdAtoms.Scattering.bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) → ↑↑(f i) κ = 0`
- `f0 : 0 < PhyslibColdAtoms.Scattering.sizeOf₂ f`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `hΦ : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.IsWaveOfPair M (t n) (fun P => ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD ⋯ (t n)) (F P))) (Φ n)`
- `two : ∀ {a b : ℝ → ℝ → ℕ → ℝ → Fin 2 × Fin 2 → ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3))}, (∀ (φ₁ φ₂ : ℝ) (m : ℕ), PhyslibColdAtoms.Scattering.PairFlight (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) (t m) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ m) (b φ₁ φ₂ m)) → (∀ (φ₁ φ₂ : ℝ) (m : ℕ) (i : Fin 2 × Fin 2), ↑↑(a φ₁ φ₂ m 0 i) =ᵐ[MeasureTheory.volume] fun κ => PhyslibQuantumMechanics.Bragg.ph (t m * (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) * PhyslibColdAtoms.Scattering.nearSelected p p' (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) (Φ m) i κ) → ∀ᶠ (m : ℕ) in Filter.atTop, 2 * √2 - «δ» / 6000 < PhyslibColdAtoms.Scattering.countCHSH (fun φ₁ φ₂ i j => PhyslibColdAtoms.Scattering.countIn (PhyslibColdAtoms.Scattering.bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) (b φ₁ φ₂ m ρ' (i, j))) a₀ a₁ b₀ b₁`
- `start : ∀ (m : ℕ) (i : Fin 2 × Fin 2), ↑↑(χ m i) =ᵐ[MeasureTheory.volume] fun κ => PhyslibQuantumMechanics.Bragg.ph (t m * (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) * PhyslibColdAtoms.Scattering.nearSelected p p' (PhyslibColdAtoms.Scattering.cell M P₀ p p' i) (Φ m) i κ`
- `u₁ : k₁.Uniform c₁`
- `u₂ : k₂.Uniform c₂`
- `fly : ∀ (φ₁ φ₂ : ℝ) (m : ℕ), k₁.ForcedFlight k₂ W c₁ c₂ (t m) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ m) (c φ₁ φ₂ m) (b φ₁ φ₂ m)`
- `begins : ∀ (φ₁ φ₂ : ℝ) (m : ℕ), a φ₁ φ₂ m 0 = PhyslibColdAtoms.Scattering.extend (χ m)`
- `ε0 : 0 < ε`
- `g0 : 0 ≤ g`

### `PhyslibColdAtoms.Scattering.SixTail.near_trials_two_gaussian_chsh_square`

**Two Gaussian atoms reach `S > 2√2 - δ - ε - C' g/l` from whole trials with several pairs, for any lasers that are near ideal.** The lasers `k₁` and `k₂` change the amplitudes of a pair by at most the part `z` more than ideal pulses do, and `z²` may be up to
`δ/60`. All else is as in `light_trials_two_gaussian_chsh_square`, which is this theorem for light.

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.near_trials_two_gaussian_chsh_square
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
                                                            (B.sequence M).Fits E χ (q₁ + q₂)
                                                                (k • ↑n) (k • ↑n')
                                                                (Metric.ball (q₁ + q₂) w) r₀ →
                                                              ∀ {ρ₁ ρ₂ : Type} [inst : Fintype ρ₁]
                                                                [inst_1 : Fintype ρ₂]
                                                                [inst_2 : DecidableEq ρ₁], ⋯
```

Hypotheses:

- `H : PhyslibColdAtoms.Scattering.SixTail L D R κ₀`
- `h0 : L.outerSin 0 ≠ 0`
- `ha : L.scatteringLength ≠ 0`
- `hδ : 0 < «δ»`
- `hδ' : «δ» ≤ 1 / 5`

### `PhyslibColdAtoms.Scattering.SixTail.light_trials_two_gaussian_chsh_square`

**Two Gaussian atoms with excited states reach `S > 2√2 - δ - ε - C' g/l` from whole trials with several pairs.** Each trial holds any number of independent pairs, with the distribution `ρ`. All of them obey the equation of motion of whole atoms, with an
excited state in each momentum state, in the two light beams of each pulse. The excited states may go on to any other states, for instance by the emission of photons into a quantum field. `W` is a force between the atoms of a pair that acts at all times. The pulses
are off by `LightAtom.off`, and the square of what both atoms are off by may be up to `δ/60`.

The detectors register an atom with the probability `e₁` or `e₂` and see it on some rung. `d₁` and `d₂` are the rungs on which atoms in the other states seem to be, in whatever way. `S` comes from the mean numbers of coincidences, the accidental ones between atoms of different
pairs included.

The pulses start with the whole pair `χ'` after the collision. `g` bounds the mean of `n(n - 1)` divided by the mean of `n`, the mean number of other pairs that a pair has in its trial. `l` gives the widths `l s₁` and `l s₂` of the atoms, and `C'`
doesn't depend on `l`, on the size `η` of the selection or on the light.

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.light_trials_two_gaussian_chsh_square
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
                                                            (B.sequence M).Fits E χ (q₁ + q₂)
                                                                (k • ↑n) (k • ↑n')
                                                                (Metric.ball (q₁ + q₂) w) r₀ →
                                                              ∀ {ρ₁ ρ₂ ε₁ ε₂ : Type}
                                                                [inst : Fintype ρ₁]
                                                                [inst_1 : Fintype ρ₂]
                                                                [inst_2 : Fintype ε₁], ⋯
```

Hypotheses:

- `H : PhyslibColdAtoms.Scattering.SixTail L D R κ₀`
- `h0 : L.outerSin 0 ≠ 0`
- `ha : L.scatteringLength ≠ 0`
- `hδ : 0 < «δ»`
- `hδ' : «δ» ≤ 1 / 5`
