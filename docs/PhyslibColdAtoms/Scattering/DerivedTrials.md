# `S` near `2√2` from whole trials, with real pulses

Module `PhyslibColdAtoms.Scattering.DerivedTrials`, source [`PhyslibColdAtoms/Scattering/DerivedTrials.lean`](../../../PhyslibColdAtoms/Scattering/DerivedTrials.lean).

## Overview

An experiment repeats trials. Each trial holds several pairs, the detectors miss some atoms, and a coincidence can join two atoms of different pairs. This file joins this to the real pulses of `SquareBell`: every pair of a trial obeys
the equation of motion in the same laser beams, whose phases may wander from trial to trial, and `S` comes from the mean numbers of coincidences.

Most atoms of a trial don't have the selected momenta. They are part of the pairs here, on any rung and with any other offset, and they take part in the accidental coincidences.

## Key results

* `eventually_trials` : **what several pairs in a trial cost.** `S` loses at most `10 g p₁ p₂ / p` more than with one pair, where `g` is the mean number of other pairs for each pair, `p` the chance that a pair is selected, and `p₁`,
  `p₂` the chances that one atom alone has an offset that a selected pair can have. For `p = p₁ = p₂` this is `10 g p`: the pairs in a trial may be many as long as few of them are selected.
* `SixTail.trials_two_gaussian_chsh_square` : **two Gaussian atoms reach `S > 2√2 - δ - ε - 10 g p₁ p₂ / p` from whole trials**, with pulse errors of the order `√δ` and detectors that miss atoms.

## Hypotheses

Those of `SquareBell`, uniformly continuous beams, and pairs that are independent of each other. The rest of the wave settles to fixed momenta, up to phases, and has no atoms in the closed set of the selected offsets.

### `PhyslibColdAtoms.Scattering.Settles`

**How a start settles.** The part of the pair outside the selection is the packets `R` up to phases, after long flights.

```lean
structure PhyslibColdAtoms.Scattering.Settles {ι : Type} [Fintype ι]
  (rest :
    ℕ →
      ι →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3)))
  (R :
    ι →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3)))
  (k :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)) :
  Prop
```

Definition:

```lean
structure Settles {ι : Type} [Fintype ι] (rest : ℕ → ι → Packet (Both Space3 Space3)) (R : ι → Packet (Both Space3 Space3)) (k : Set (Both Space3 Space3)) : Prop where
  outside : ∀ j, ∀ᵐ κ, κ ∈ k → R j κ = 0
  phases : ∃ θ : ℕ → ι → Both Space3 Space3 → ℝ, (∀ n j, Measurable (θ n j)) ∧ Tendsto (fun n => sizeOf₂ (rest n - fun j => mult (fun κ => ph (θ n j κ)) (R j))) atTop (𝓝 0)
```

### `PhyslibColdAtoms.Scattering.Settles.eventually_size`

```lean
theorem PhyslibColdAtoms.Scattering.Settles.eventually_size {ι : Type} [Fintype ι]
  {rest :
    ℕ →
      ι →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  {R :
    ι →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  {k :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (h : PhyslibColdAtoms.Scattering.Settles rest R k) {e : ℝ} (he : 0 < e) :
  ∀ᶠ (n : ℕ) in Filter.atTop,
    PhyslibColdAtoms.Scattering.sizeOf₂ (rest n) ≤ PhyslibColdAtoms.Scattering.sizeOf₂ R + e
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Settles rest R k`
- `he : 0 < e`

### `PhyslibColdAtoms.Scattering.CountsNear`

What long enough flights have in common, for one choice of the two laser phases: the whole pair and its selected part give close counts, and at least the part `T` of the selected atoms is counted.

```lean
def PhyslibColdAtoms.Scattering.CountsNear {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁]
  [DecidableEq ρ₂] (A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom) (r₁ : ρ₁ → ℤ) (r₂ : ρ₂ → ℤ)
  (Y t σ ρ₀ ρ' φ₁ φ₂ : ℝ)
  (D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3))
  (x :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3)))
  (y :
    (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3)))
  (e T : ℝ) : Prop
```

Definition:

```lean
def CountsNear (A₁ A₂ : FlyingAtom) (r₁ : ρ₁ → ℤ) (r₂ : ρ₂ → ℤ) (Y t σ ρ₀ ρ' φ₁ φ₂ : ℝ) (D : Set (Both Space3 Space3)) (x : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) (y : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)) (e T : ℝ) : Prop :=
  ∀ {d₁ d₂ : Drift} {a b a' b' : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)}, (d₁.both d₂).Within A₁ A₂ Y → SweptFlight A₁ A₂ r₁ r₂ (d₁.both d₂) t σ ρ₀ ρ' φ₁ φ₂ a b →
    SweptFlight A₁ A₂ r₁ r₂ (d₁.both d₂) t σ ρ₀ ρ' φ₁ φ₂ a' b' → a 0 = extend x + y → a' 0 = extend x →
    (∀ j, |countIn D (b ρ' j) - countIn D (b' ρ' j)| ≤ e) ∧ T ≤ ∑ i, countIn D (b' ρ' (rung₂ i))
```

### `PhyslibColdAtoms.Scattering.AloneKept`

The atoms that have a selected offset by themselves don't become more during the flight, except by `e`.

```lean
def PhyslibColdAtoms.Scattering.AloneKept {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁]
  [DecidableEq ρ₂] (A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom) (r₁ : ρ₁ → ℤ) (r₂ : ρ₂ → ℤ)
  (t σ ρ₀ ρ' φ₁ φ₂ : ℝ) (K₁ K₂ : Set PhyslibColdAtoms.Scattering.Space3)
  (s :
    (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3)))
  (e : ℝ) : Prop
```

Definition:

```lean
def AloneKept (A₁ A₂ : FlyingAtom) (r₁ : ρ₁ → ℤ) (r₂ : ρ₂ → ℤ) (t σ ρ₀ ρ' φ₁ φ₂ : ℝ) (K₁ K₂ : Set Space3) (s : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)) (e : ℝ) : Prop :=
  ∀ {W : Wander} {a b : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)}, SweptFlight A₁ A₂ r₁ r₂ W t σ ρ₀ ρ' φ₁ φ₂ a b → a 0 = s →
    alone₁ K₁ (b ρ') ≤ alone₁ K₁ s + e ∧ alone₂ K₂ (b ρ') ≤ alone₂ K₂ s + e
```

### `PhyslibColdAtoms.Scattering.accidental_cost_le`

The cost of the accidental coincidences. `u` is the size of the selected part long after the collision, `s` its size at the start of the pulses.

```lean
theorem PhyslibColdAtoms.Scattering.accidental_cost_le {u ε x g Z V₁ V₂ s : ℝ} (u0 : 0 < u) (ε0 : 0 < ε)
  (hx : x ≤ ε * u / 80) (g0 : 0 ≤ g) (Z0 : 0 < Z) (s0 : 0 < s) (hs : s ≤ 26 / 25 * u + u / 100)
  (h₁ : 3 / 5 * u ≤ V₁) (h₂ : 3 / 5 * u ≤ V₂) :
  8 * ((8 * x + g * Z * ((V₁ + u / 200) / Z * ((V₂ + u / 200) / Z))) / (9 / 10 * u)) ≤
    ε + 10 * g * (V₁ * V₂) / (s * Z)
```

Hypotheses:

- `u0 : 0 < u`
- `ε0 : 0 < ε`
- `hx : x ≤ ε * u / 80`
- `g0 : 0 ≤ g`
- `Z0 : 0 < Z`
- `s0 : 0 < s`
- `hs : s ≤ 26 / 25 * u + u / 100`
- `h₁ : 3 / 5 * u ≤ V₁`
- `h₂ : 3 / 5 * u ≤ V₂`

### `PhyslibColdAtoms.Scattering.eventually_trials`

**What several pairs in each trial cost**, with real pulses. `f` is the selected part of the pair long after the collision and `R` the rest. When `g` times as many pairs of other pairs come as pairs, the accidental coincidences
cost `S` at most `10 g p₁ p₂ / p`. Here `p` is the chance that a pair is selected, and `p₁`, `p₂` are the chances that the first or the second atom alone has an offset in `K₁` or `K₂`, all at the start of the pulses.

```lean
theorem PhyslibColdAtoms.Scattering.eventually_trials {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  [DecidableEq ρ₁] [DecidableEq ρ₂] {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {r₁ : ρ₁ → ℤ}
  {r₂ : ρ₂ → ℤ} {B X K Y σ ρ₀ ρ' : ℝ}
  {E : Set (PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3)}
  (Q :
    PhyslibColdAtoms.Scattering.Sequence A₁ A₂ r₁ r₂ B X K Y σ ρ₀ ρ'
      (PhyslibColdAtoms.Scattering.bothIn E))
  (u : PhyslibColdAtoms.Scattering.UniformBeams A₁ A₂) (mE : MeasurableSet E)
  {k :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (ck : IsCompact k) (hk : PhyslibColdAtoms.Scattering.bothIn E ⊆ k)
  {K₁ K₂ : Set PhyslibColdAtoms.Scattering.Space3} (cK₁ : IsCompact K₁) (cK₂ : IsCompact K₂)
  (sub : E ⊆ K₁ ×ˢ K₂)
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
        κ ∉ PhyslibColdAtoms.Scattering.bothIn E → ↑↑(f i) κ = 0)
  (f0 : 0 < PhyslibColdAtoms.Scattering.sizeOf₂ f) {δ : ℝ} (δ0 : 0 < δ) (δ1 : δ ≤ 1 / 5)
  (off : PhyslibColdAtoms.Scattering.offBy B X K Y ^ 2 ≤ δ / 50) {a₀ a₁ b₀ b₁ : ℝ}
  (best :
    2 * √2 - δ / 5000 ≤
      PhyslibColdAtoms.Scattering.countCHSH
        (fun φ₁ φ₂ i j =>
          ∫ (κ :
            PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3),
            PhyslibColdAtoms.Scattering.modelCount A₁ A₂ φ₁ φ₂ (fun n => ↑↑(f n)) 0 i j κ)
        a₀ a₁ b₀ b₁)
  {t : ℕ → ℝ} (ht : Filter.Tendsto t Filter.atTop Filter.atTop)
  {ψ :
    ℕ →
      Fin 2 × Fin 2 →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (hψ :
    Filter.Tendsto (fun n => ‖ψ n - PhyslibColdAtoms.Scattering.freeStart A₁ A₂ (t n) f‖)
      Filter.atTop (nhds 0))
  {rest :
    ℕ →
      (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  {R :
    (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (hR : PhyslibColdAtoms.Scattering.Settles rest R k) {ε : ℝ} (ε0 : 0 < ε) :
  ∀ᶠ (n : ℕ) in Filter.atTop,
    ∀ {Ω : Type} [inst : MeasurableSpace Ω] (ν : MeasureTheory.Measure Ω)
      [MeasureTheory.IsProbabilityMeasure ν] {d₁ d₂ : ℝ → Ω → PhyslibColdAtoms.Scattering.Drift},
      (∀ (φ₁ φ₂ : ℝ) (ω : Ω), ((d₁ φ₁ ω).both (d₂ φ₂ ω)).Within A₁ A₂ Y) →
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
              PhyslibColdAtoms.Scattering.SweptFlight A₁ A₂ r₁ r₂ ((d₁ φ₁ ω).both (d₂ φ₂ ω)) (t n) σ
                ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ ω) (b φ₁ φ₂ ω)) →
            (∀ (φ₁ φ₂ : ℝ) (ω : Ω),
                a φ₁ φ₂ ω 0 = PhyslibColdAtoms.Scattering.extend (ψ n) + rest n) →
              (∀ (φ₁ φ₂ : ℝ) (i j : Fin 2),
                  MeasureTheory.AEStronglyMeasurable
                    (fun ω =>
                      PhyslibColdAtoms.Scattering.countIn (PhyslibColdAtoms.Scattering.bothIn E)
                        (b φ₁ φ₂ ω ρ' (PhyslibColdAtoms.Scattering.rung₂ (i, j))))
                    ν) →
                ∀ (ρ : MeasureTheory.Measure ℕ),
                  PhyslibColdAtoms.Scattering.meanPairs ρ ≠ 0 →
                    PhyslibColdAtoms.Scattering.meanPairs ρ ≠ ⊤ →
                      ∀ {g : ℝ},
                        0 ≤ g →
                          PhyslibColdAtoms.Scattering.meanOthers ρ ≤
                              ENNReal.ofReal g * PhyslibColdAtoms.Scattering.meanPairs ρ →
                            ∀ (e₁ e₂ : ENNReal),
                              e₁ ≠ 0 →
                                e₁ ≠ ⊤ →
                                  e₂ ≠ 0 →
                                    e₂ ≠ ⊤ →
                                      2 * √2 - δ - ε -
                                          10 * g *
                                              (PhyslibColdAtoms.Scattering.alone₁ K₁
                                                  (PhyslibColdAtoms.Scattering.extend (ψ n) +
                                                    rest n) *
                                                PhyslibColdAtoms.Scattering.alone₂ K₂
                                                  (PhyslibColdAtoms.Scattering.extend (ψ n) +
                                                    rest n)) /
                                            (PhyslibColdAtoms.Scattering.sizeOf₂ (ψ n) ^ 2 *
                                              PhyslibColdAtoms.Scattering.sizeOf₂
                                                  (PhyslibColdAtoms.Scattering.extend (ψ n) +
                                                    rest n) ^
                                                2) <
                                        PhyslibColdAtoms.Scattering.trialS ν ρ e₁ e₂
                                          (fun φ₁ φ₂ ω =>
                                            PhyslibColdAtoms.Scattering.pairLaw r₁ r₂
                                              (b φ₁ φ₂ ω ρ'))
                                          (PhyslibColdAtoms.Scattering.rungSet E) a₀ a₁ b₀ b₁
```

Hypotheses:

- `Q : PhyslibColdAtoms.Scattering.Sequence A₁ A₂ r₁ r₂ B X K Y σ ρ₀ ρ' (PhyslibColdAtoms.Scattering.bothIn E)`
- `u : PhyslibColdAtoms.Scattering.UniformBeams A₁ A₂`
- `mE : MeasurableSet E`
- `ck : IsCompact k`
- `hk : PhyslibColdAtoms.Scattering.bothIn E ⊆ k`
- `cK₁ : IsCompact K₁`
- `cK₂ : IsCompact K₂`
- `sub : E ⊆ K₁ ×ˢ K₂`
- `hf : ∀ (i : Fin 2 × Fin 2), ∀ᵐ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), κ ∉ PhyslibColdAtoms.Scattering.bothIn E → ↑↑(f i) κ = 0`
- `f0 : 0 < PhyslibColdAtoms.Scattering.sizeOf₂ f`
- `δ0 : 0 < δ`
- `δ1 : δ ≤ 1 / 5`
- `off : PhyslibColdAtoms.Scattering.offBy B X K Y ^ 2 ≤ δ / 50`
- `best : 2 * √2 - δ / 5000 ≤ PhyslibColdAtoms.Scattering.countCHSH (fun φ₁ φ₂ i j => ∫ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), PhyslibColdAtoms.Scattering.modelCount A₁ A₂ φ₁ φ₂ (fun n => ↑↑(f n)) 0 i j κ) a₀ a₁ b₀ b₁`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `hψ : Filter.Tendsto (fun n => ‖ψ n - PhyslibColdAtoms.Scattering.freeStart A₁ A₂ (t n) f‖) Filter.atTop (nhds 0)`
- `hR : PhyslibColdAtoms.Scattering.Settles rest R k`
- `ε0 : 0 < ε`

## The colliding pair

### `PhyslibColdAtoms.Scattering.isCompact_selected`

The closed set of the selected offsets is compact.

```lean
theorem PhyslibColdAtoms.Scattering.isCompact_selected (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (P₀ : PhyslibColdAtoms.Scattering.Space3) (w η : ℝ) :
  IsCompact
    (PhyslibColdAtoms.Scattering.bothIn
      (M.selected (Metric.closedBall P₀ w) (Metric.closedBall 0 η)))
```

### `PhyslibColdAtoms.Scattering.selected_mono`

```lean
theorem PhyslibColdAtoms.Scattering.selected_mono (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (P₀ : PhyslibColdAtoms.Scattering.Space3) (w η : ℝ) :
  PhyslibColdAtoms.Scattering.bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) ⊆
    PhyslibColdAtoms.Scattering.bothIn (M.selected (Metric.closedBall P₀ w) (Metric.closedBall 0 η))
```

### `PhyslibColdAtoms.Scattering.BraggBeams.Uniform`

The four laser beams are uniformly continuous.

```lean
structure PhyslibColdAtoms.Scattering.BraggBeams.Uniform (B : PhyslibColdAtoms.Scattering.BraggBeams) : Prop
```

Definition:

```lean
structure BraggBeams.Uniform (B : BraggBeams) : Prop where
  mirror₁ : UniformContinuous B.mirror₁.strength
  mirror₂ : UniformContinuous B.mirror₂.strength
  split₁ : UniformContinuous B.split₁.strength
  split₂ : UniformContinuous B.split₂.strength
```

### `PhyslibColdAtoms.Scattering.LongTail.trials_chsh`

**`S` of colliding pairs from whole trials, with real pulses.** The same as `square_chsh`, with the rest of each pair and with several pairs in each trial.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.trials_chsh {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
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
  (c₂ : (B.flying₂ M P₀ p p' T₂).Careful r₂ C X K) (X0 : 0 ≤ X) (X1 : X ≤ 1) (Y0 : 0 ≤ Y) {δ : ℝ}
  (hδ : 0 < δ) (hδ' : δ ≤ 1 / 5) (off : PhyslibColdAtoms.Scattering.offBy C X K Y ^ 2 ≤ δ / 50)
  (g₁ : B.lasers.mirror₁.duration ≤ σ) (g₂ : B.lasers.mirror₂.duration ≤ σ)
  (j₁ : ρ₀ ≤ B.lasers.mirror₁.duration + T₁) (j₂ : ρ₀ ≤ B.lasers.mirror₂.duration + T₂)
  (g₃ : B.lasers.mirror₁.duration + T₁ + B.lasers.split₁.duration ≤ ρ')
  (g₄ : B.lasers.mirror₂.duration + T₂ + B.lasers.split₂.duration ≤ ρ') {w η : ℝ}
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
            2 * √2 - δ / 5000 <
              PhyslibColdAtoms.Scattering.countCHSH
                (fun φ₁ φ₂ i j =>
                  PhyslibColdAtoms.Scattering.countIn
                    (PhyslibColdAtoms.Scattering.bothIn
                      (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)))
                    (b φ₁ φ₂ m ρ' (i, j)))
                a₀ a₁ b₀ b₁)
  {ψ :
    ℕ →
      Fin 2 × Fin 2 →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (start :
    ∀ (m : ℕ) (i : Fin 2 × Fin 2),
      ↑↑(ψ m i) =ᵐ[MeasureTheory.volume] fun κ =>
        PhyslibQuantumMechanics.Bragg.ph
            (t m *
              (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) *
          PhyslibColdAtoms.Scattering.nearSelected p p'
            (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) (Φ m) i κ)
  {rest :
    ℕ →
      (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  {R' :
    (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (hR' :
    PhyslibColdAtoms.Scattering.Settles rest R'
      (PhyslibColdAtoms.Scattering.bothIn
        (M.selected (Metric.closedBall P₀ w) (Metric.closedBall 0 η))))
  {ε : ℝ} (ε0 : 0 < ε) :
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
            (∀ (φ₁ φ₂ : ℝ) (ω : Ω),
                a φ₁ φ₂ ω 0 = PhyslibColdAtoms.Scattering.extend (ψ n) + rest n) →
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
                      ∀ {g : ℝ},
                        0 ≤ g →
                          PhyslibColdAtoms.Scattering.meanOthers ρ ≤
                              ENNReal.ofReal g * PhyslibColdAtoms.Scattering.meanPairs ρ →
                            ∀ (e₁ e₂ : ENNReal),
                              e₁ ≠ 0 →
                                e₁ ≠ ⊤ →
                                  e₂ ≠ 0 →
                                    e₂ ≠ ⊤ →
                                      2 * √2 - δ - ε -
                                          10 * g *
                                              (PhyslibColdAtoms.Scattering.alone₁
                                                  (Metric.closedBall (M.μ₁ • P₀) (M.μ₁ * w + η))
                                                  (PhyslibColdAtoms.Scattering.extend (ψ n) +
                                                    rest n) *
                                                PhyslibColdAtoms.Scattering.alone₂
                                                  (Metric.closedBall (M.μ₂ • P₀) (M.μ₂ * w + η))
                                                  (PhyslibColdAtoms.Scattering.extend (ψ n) +
                                                    rest n)) /
                                            (PhyslibColdAtoms.Scattering.sizeOf₂ (ψ n) ^ 2 *
                                              PhyslibColdAtoms.Scattering.sizeOf₂
                                                  (PhyslibColdAtoms.Scattering.extend (ψ n) +
                                                    rest n) ^
                                                2) <
                                        PhyslibColdAtoms.Scattering.trialS ν ρ e₁ e₂
                                          (fun φ₁ φ₂ ω =>
                                            PhyslibColdAtoms.Scattering.pairLaw r₁ r₂
                                              (b φ₁ φ₂ ω ρ'))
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
- `hδ : 0 < δ`
- `hδ' : δ ≤ 1 / 5`
- `off : PhyslibColdAtoms.Scattering.offBy C X K Y ^ 2 ≤ δ / 50`
- `g₁ : B.lasers.mirror₁.duration ≤ σ`
- `g₂ : B.lasers.mirror₂.duration ≤ σ`
- `j₁ : ρ₀ ≤ B.lasers.mirror₁.duration + T₁`
- `j₂ : ρ₀ ≤ B.lasers.mirror₂.duration + T₂`
- `g₃ : B.lasers.mirror₁.duration + T₁ + B.lasers.split₁.duration ≤ ρ'`
- `g₄ : B.lasers.mirror₂.duration + T₂ + B.lasers.split₂.duration ≤ ρ'`
- `hη2 : 2 * (w + η) ≤ ‖p' - p‖`
- `mE : MeasurableSet (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))`
- `hf : f = fun i => MeasureTheory.MemLp.toLp (PhyslibColdAtoms.Scattering.nearSelected p p' (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) G i) ⋯`
- `offD : ∀ (i : Fin 2 × Fin 2), ∀ᵐ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), κ ∉ PhyslibColdAtoms.Scattering.bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) → ↑↑(f i) κ = 0`
- `f0 : 0 < PhyslibColdAtoms.Scattering.sizeOf₂ f`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `hΦ : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.IsWaveOfPair M (t n) (fun P => ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD ⋯ (t n)) (F P))) (Φ n)`
- `two : ∀ {a b : ℝ → ℝ → ℕ → ℝ → Fin 2 × Fin 2 → ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3))}, (∀ (φ₁ φ₂ : ℝ) (m : ℕ), PhyslibColdAtoms.Scattering.PairFlight (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) (t m) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ m) (b φ₁ φ₂ m)) → (∀ (φ₁ φ₂ : ℝ) (m : ℕ) (i : Fin 2 × Fin 2), ↑↑(a φ₁ φ₂ m 0 i) =ᵐ[MeasureTheory.volume] fun κ => PhyslibQuantumMechanics.Bragg.ph (t m * (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) * PhyslibColdAtoms.Scattering.nearSelected p p' (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) (Φ m) i κ) → ∀ᶠ (m : ℕ) in Filter.atTop, 2 * √2 - δ / 5000 < PhyslibColdAtoms.Scattering.countCHSH (fun φ₁ φ₂ i j => PhyslibColdAtoms.Scattering.countIn (PhyslibColdAtoms.Scattering.bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) (b φ₁ φ₂ m ρ' (i, j))) a₀ a₁ b₀ b₁`
- `start : ∀ (m : ℕ) (i : Fin 2 × Fin 2), ↑↑(ψ m i) =ᵐ[MeasureTheory.volume] fun κ => PhyslibQuantumMechanics.Bragg.ph (t m * (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) * PhyslibColdAtoms.Scattering.nearSelected p p' (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) (Φ m) i κ`
- `hR' : PhyslibColdAtoms.Scattering.Settles rest R' (PhyslibColdAtoms.Scattering.bothIn (M.selected (Metric.closedBall P₀ w) (Metric.closedBall 0 η)))`
- `ε0 : 0 < ε`

### `PhyslibColdAtoms.Scattering.LongTail.settles_rest`

**The rest of a colliding pair settles**: the atoms with other offsets `E'` from the two states, among them those that scattered in other directions or not at all.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.settles_rest {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (M : PhyslibColdAtoms.Scattering.TwoMasses)
  {F : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hF : Continuous F) (hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume)
  {G : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G)
  (B : PhyslibColdAtoms.Scattering.BraggBeams) (P₀ p p' : PhyslibColdAtoms.Scattering.Space3)
  (T₁ T₂ : ℝ) {E' : Set (PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3)}
  (mE' : MeasurableSet E')
  {k :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (dis : Disjoint (PhyslibColdAtoms.Scattering.bothIn E') k) {t : ℕ → ℝ}
  (ht : Filter.Tendsto t Filter.atTop Filter.atTop)
  {Φ : ℕ → PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hΦ :
    ∀ (n : ℕ),
      PhyslibColdAtoms.Scattering.IsWaveOfPair M (t n)
        (fun P => ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD ⋯ (t n)) (F P))) (Φ n))
  {ψ :
    ℕ →
      Fin 2 × Fin 2 →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (start :
    ∀ (m : ℕ) (i : Fin 2 × Fin 2),
      ↑↑(ψ m i) =ᵐ[MeasureTheory.volume] fun κ =>
        PhyslibQuantumMechanics.Bragg.ph
            (t m *
              (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) *
          PhyslibColdAtoms.Scattering.nearSelected p p' E' (Φ m) i κ) :
  ∃ f,
    PhyslibColdAtoms.Scattering.Settles (fun m => PhyslibColdAtoms.Scattering.extend (ψ m))
      (PhyslibColdAtoms.Scattering.extend f) k
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hF : Continuous F`
- `hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume`
- `hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G`
- `mE' : MeasurableSet E'`
- `dis : Disjoint (PhyslibColdAtoms.Scattering.bothIn E') k`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `hΦ : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.IsWaveOfPair M (t n) (fun P => ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD ⋯ (t n)) (F P))) (Φ n)`
- `start : ∀ (m : ℕ) (i : Fin 2 × Fin 2), ↑↑(ψ m i) =ᵐ[MeasureTheory.volume] fun κ => PhyslibQuantumMechanics.Bragg.ph (t m * (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) * PhyslibColdAtoms.Scattering.nearSelected p p' E' (Φ m) i κ`

### `PhyslibColdAtoms.Scattering.SixTail.trials_two_gaussian_chsh_square`

**Two Gaussian atoms reach `S > 2√2 - δ - ε - 10 g p₁ p₂ / p` from whole trials with real pulses.** Each trial holds any number of independent pairs, with the distribution `ρ`. All of them obey the equation of motion in the same laser beams, whose
phases wander, for each kind of atom in a way of its own that may differ from trial to trial (`ω`). The detectors register an atom with the probability `e₁` or `e₂`, and `S` comes from the mean numbers of coincidences, the accidental ones
between atoms of different pairs included. The pulses change the amplitudes by at most the part `offBy C X K Y`, whose square may be up to `δ/50`. The rest of a pair may be anywhere outside the selection.

The accidental coincidences cost at most `10 g p₁ p₂ / p`, when the mean of `n(n - 1)` is `g` times the mean of `n`. Here `p` is the chance that a pair is selected, and `p₁`, `p₂` are the chances that the first or the second atom alone
has an offset that a selected pair can have, all before the pulses.

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.trials_two_gaussian_chsh_square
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
                                                    ∀ ε > 0,
                                                      ∀
                                                        (B :
                                                          PhyslibColdAtoms.Scattering.BraggBeams),
                                                        B.Uniform →
                                                          (B.sequence M).Fits E χ (q₁ + q₂) (k • ↑n)
                                                              (k • ↑n') (Metric.ball (q₁ + q₂) w)
                                                              r₀ →
                                                            ∀ {ρ₁ ρ₂ : Type} [inst : Fintype ρ₁]
                                                              [inst_1 : Fintype ρ₂]
                                                              [inst_2 : DecidableEq ρ₁]
                                                              [inst_3 : DecidableEq ρ₂]
                                                              {r₁ : ρ₁ → ℤ}, ⋯
```

Hypotheses:

- `H : PhyslibColdAtoms.Scattering.SixTail L D R κ₀`
- `h0 : L.outerSin 0 ≠ 0`
- `ha : L.scatteringLength ≠ 0`
- `hδ : 0 < δ`
- `hδ' : δ ≤ 1 / 5`
