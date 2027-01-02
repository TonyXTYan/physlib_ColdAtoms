# `S` near `2√2` from whole trials, with real pulses

Module `PhyslibColdAtoms.Scattering.DerivedTrials`, source [`PhyslibColdAtoms/Scattering/DerivedTrials.lean`](../../../PhyslibColdAtoms/Scattering/DerivedTrials.lean).

## Overview

An experiment repeats trials. Each trial holds several pairs, the detectors miss some atoms, and a coincidence can join two atoms of different pairs. This file joins this to the real pulses of `SquareBell`: every pair of a trial obeys
the equation of motion in the same laser beams, whose phases may wander from trial to trial, and `S` comes from the mean numbers of coincidences.

Most atoms of a trial don't have the selected momenta. They are part of the pairs here, on any rung and with any other offset, and they take part in the accidental coincidences.

## Key results

* `eventually_trials` : **what several pairs in a trial cost.** `S` loses at most `10 g a / p` more than with one pair, where `g` is the mean number of other pairs for each pair, `p` the chance that a pair is selected, and `a` the
  chance that two atoms of different pairs have offsets that fit together. The pairs in a trial may be many as long as accidental partners rarely fit.

`GaussianTrials` works out `a / p` for two Gaussian atoms.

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

### `PhyslibColdAtoms.Scattering.sizeOf₂_le_whole`

A part in `D` and a part outside of it: the whole is not smaller than the first part.

```lean
theorem PhyslibColdAtoms.Scattering.sizeOf₂_le_whole.{u_1, u_2} {S : Type u_1} {ι : Type u_2}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S]
  [BorelSpace S] [Fintype ι] {D : Set S} {x y : ι → ↥(PhyslibColdAtoms.Scattering.Packet S)}
  (hx : ∀ (j : ι), ∀ᵐ (κ : S), κ ∉ D → ↑↑(x j) κ = 0)
  (hy : ∀ (j : ι), ∀ᵐ (κ : S), κ ∈ D → ↑↑(y j) κ = 0) :
  PhyslibColdAtoms.Scattering.sizeOf₂ x ≤ PhyslibColdAtoms.Scattering.sizeOf₂ (x + y)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hx : ∀ (j : ι), ∀ᵐ (κ : S), κ ∉ D → ↑↑(x j) κ = 0`
- `hy : ∀ (j : ι), ∀ᵐ (κ : S), κ ∈ D → ↑↑(y j) κ = 0`

### `PhyslibColdAtoms.Scattering.tendsto_sizeOf₂_sub`

The size of amplitudes that come close to others of one size.

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_sizeOf₂_sub.{u_1, u_2} {S : Type u_1} {ι : Type u_2}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S]
  [BorelSpace S] [Fintype ι] {x y : ℕ → ι → ↥(PhyslibColdAtoms.Scattering.Packet S)} {s : ℝ}
  (h :
    Filter.Tendsto (fun n => PhyslibColdAtoms.Scattering.sizeOf₂ (x n - y n)) Filter.atTop (nhds 0))
  (hy : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.sizeOf₂ (y n) = s) :
  Filter.Tendsto (fun n => PhyslibColdAtoms.Scattering.sizeOf₂ (x n)) Filter.atTop (nhds s)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `h : Filter.Tendsto (fun n => PhyslibColdAtoms.Scattering.sizeOf₂ (x n - y n)) Filter.atTop (nhds 0)`
- `hy : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.sizeOf₂ (y n) = s`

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

### `PhyslibColdAtoms.Scattering.AccidentalBelow`

The accidental coincidences have at most the chance `α` during a flight.

```lean
def PhyslibColdAtoms.Scattering.AccidentalBelow {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  [DecidableEq ρ₁] [DecidableEq ρ₂] (A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom) (r₁ : ρ₁ → ℤ)
  (r₂ : ρ₂ → ℤ) (t σ ρ₀ ρ' φ₁ φ₂ : ℝ)
  (k : Set (PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3))
  (s :
    (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3)))
  (α : ℝ) : Prop
```

Definition:

```lean
def AccidentalBelow (A₁ A₂ : FlyingAtom) (r₁ : ρ₁ → ℤ) (r₂ : ρ₂ → ℤ) (t σ ρ₀ ρ' φ₁ φ₂ : ℝ) (k : Set (Space3 × Space3)) (s : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)) (α : ℝ) : Prop :=
  ∀ {W : Wander} {a b : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)}, SweptFlight A₁ A₂ r₁ r₂ W t σ ρ₀ ρ' φ₁ φ₂ a b → a 0 = s → accidental (b ρ') k ≤ α
```

### `PhyslibColdAtoms.Scattering.accidental_cost_le`

The cost of the accidental coincidences. `u` is the size of the selected part, `N` that of the whole pair, and `Z` that of the whole pair at the start of the pulses.

```lean
theorem PhyslibColdAtoms.Scattering.accidental_cost_le {u ε x g Z N a e : ℝ} (u0 : 0 < u)
  (hx : x ≤ ε * u / 160) (ε0 : 0 < ε) (g0 : 0 ≤ g) (N0 : 0 < N) (hZ : 9 / 10 * N ≤ Z) (a0 : 0 ≤ a)
  (e0 : 0 ≤ e) (he : 20 * g * e ≤ ε * (u * N)) :
  8 * ((8 * x + g * Z * ((a + e) / Z ^ 2)) / (9 / 10 * u)) ≤ ε + 10 * g * a / (u * N)
```

Hypotheses:

- `u0 : 0 < u`
- `hx : x ≤ ε * u / 160`
- `ε0 : 0 < ε`
- `g0 : 0 ≤ g`
- `N0 : 0 < N`
- `hZ : 9 / 10 * N ≤ Z`
- `a0 : 0 ≤ a`
- `e0 : 0 ≤ e`
- `he : 20 * g * e ≤ ε * (u * N)`

### `PhyslibColdAtoms.Scattering.eventually_trials`

**What several pairs in each trial cost**, with real pulses. `f` is the selected part of the pair long after the collision and `R` the rest. When `g` times as many pairs of other pairs come as pairs, the accidental coincidences
cost `S` at most `10 g a / p`. Here `p` is the chance that a pair is selected, and `a` the chance that two atoms of different pairs have offsets that fit together, in the closed set `k` of the selected offsets. Both are those before the
pulses.

```lean
theorem PhyslibColdAtoms.Scattering.eventually_trials {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  [DecidableEq ρ₁] [DecidableEq ρ₂] {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {r₁ : ρ₁ → ℤ}
  {r₂ : ρ₂ → ℤ} {B X K Y σ ρ₀ ρ' : ℝ}
  {E : Set (PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3)}
  (Q :
    PhyslibColdAtoms.Scattering.Sequence A₁ A₂ r₁ r₂ B X K Y σ ρ₀ ρ'
      (PhyslibColdAtoms.Scattering.bothIn E))
  (u : PhyslibColdAtoms.Scattering.UniformBeams A₁ A₂) (mE : MeasurableSet E)
  {k : Set (PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3)}
  (ck : IsCompact k) (hk : E ⊆ k)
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
  (f0 : 0 < PhyslibColdAtoms.Scattering.sizeOf₂ f) {«δ» : ℝ} (δ0 : 0 < «δ») (δ1 : «δ» ≤ 1 / 5)
  (off : PhyslibColdAtoms.Scattering.offBy B X K Y ^ 2 ≤ «δ» / 50) {a₀ a₁ b₀ b₁ : ℝ}
  (best :
    2 * √2 - «δ» / 5000 ≤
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
  (hR : PhyslibColdAtoms.Scattering.Settles rest R (PhyslibColdAtoms.Scattering.bothIn k)) {ε g : ℝ}
  (ε0 : 0 < ε) (g0 : 0 ≤ g) :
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
                                            (PhyslibColdAtoms.Scattering.extend f + R) k /
                                        (PhyslibColdAtoms.Scattering.sizeOf₂ f ^ 2 *
                                          PhyslibColdAtoms.Scattering.sizeOf₂
                                              (PhyslibColdAtoms.Scattering.extend f + R) ^
                                            2) <
                                    PhyslibColdAtoms.Scattering.trialS ν ρ e₁ e₂
                                      (fun φ₁ φ₂ ω =>
                                        PhyslibColdAtoms.Scattering.pairLaw r₁ r₂ (b φ₁ φ₂ ω ρ'))
                                      (PhyslibColdAtoms.Scattering.rungSet E) a₀ a₁ b₀ b₁
```

Hypotheses:

- `Q : PhyslibColdAtoms.Scattering.Sequence A₁ A₂ r₁ r₂ B X K Y σ ρ₀ ρ' (PhyslibColdAtoms.Scattering.bothIn E)`
- `u : PhyslibColdAtoms.Scattering.UniformBeams A₁ A₂`
- `mE : MeasurableSet E`
- `ck : IsCompact k`
- `hk : E ⊆ k`
- `hf : ∀ (i : Fin 2 × Fin 2), ∀ᵐ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), κ ∉ PhyslibColdAtoms.Scattering.bothIn E → ↑↑(f i) κ = 0`
- `f0 : 0 < PhyslibColdAtoms.Scattering.sizeOf₂ f`
- `δ0 : 0 < «δ»`
- `δ1 : «δ» ≤ 1 / 5`
- `off : PhyslibColdAtoms.Scattering.offBy B X K Y ^ 2 ≤ «δ» / 50`
- `best : 2 * √2 - «δ» / 5000 ≤ PhyslibColdAtoms.Scattering.countCHSH (fun φ₁ φ₂ i j => ∫ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), PhyslibColdAtoms.Scattering.modelCount A₁ A₂ φ₁ φ₂ (fun n => ↑↑(f n)) 0 i j κ) a₀ a₁ b₀ b₁`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `hψ : Filter.Tendsto (fun n => ‖ψ n - PhyslibColdAtoms.Scattering.freeStart A₁ A₂ (t n) f‖) Filter.atTop (nhds 0)`
- `hR : PhyslibColdAtoms.Scattering.Settles rest R (PhyslibColdAtoms.Scattering.bothIn k)`
- `ε0 : 0 < ε`
- `g0 : 0 ≤ g`

## The colliding pair

### `PhyslibColdAtoms.Scattering.isCompact_selected`

The closed set of the selected offsets is compact.

```lean
theorem PhyslibColdAtoms.Scattering.isCompact_selected (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (P₀ : PhyslibColdAtoms.Scattering.Space3) (w η : ℝ) :
  IsCompact (M.selected (Metric.closedBall P₀ w) (Metric.closedBall 0 η))
```

### `PhyslibColdAtoms.Scattering.selected_mono`

```lean
theorem PhyslibColdAtoms.Scattering.selected_mono (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (P₀ : PhyslibColdAtoms.Scattering.Space3) (w η : ℝ) :
  M.selected (Metric.ball P₀ w) (Metric.ball 0 η) ⊆
    M.selected (Metric.closedBall P₀ w) (Metric.closedBall 0 η)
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
