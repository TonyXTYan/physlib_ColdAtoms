# The counts of a pair on its ladders

Module `PhyslibColdAtoms.Scattering.LadderPairBell`, source [`PhyslibColdAtoms/Scattering/LadderPairBell.lean`](../../../PhyslibColdAtoms/Scattering/LadderPairBell.lean).

## Overview

The bound for the amplitudes in `LadderCounts` is a part of all amplitudes. Long after the collision nearly all pairs that start are counted, so it is the same part of the pairs that are counted. `CloseStates`
turns it into one for `S`.

## Key results

* `eventually_ladder_near` : **the amplitudes on the ladders and those of the two states differ by at most the part `30 K X (1 + 2X)`** of the pairs that are counted.

## Hypotheses

Those of `LadderCounts`. The detectors count atoms in the two states only.

### `PhyslibColdAtoms.Scattering.sizeOf₂_extend`

States without atoms add nothing.

```lean
theorem PhyslibColdAtoms.Scattering.sizeOf₂_extend.{u_1, u_2, u_3} {ρ₁ : Type u_1} {ρ₂ : Type u_2}
  [Fintype ρ₁] [Fintype ρ₂] {S : Type u_3} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S]
  (f : Fin 2 × Fin 2 → ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  PhyslibColdAtoms.Scattering.sizeOf₂ (PhyslibColdAtoms.Scattering.extend f) =
    PhyslibColdAtoms.Scattering.sizeOf₂ f
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`

### `PhyslibColdAtoms.Scattering.eventually_ladder_near`

**The amplitudes on the ladders and those of the two states** differ by at most the part `30 K X (1 + 2X)` of the pairs that are counted, long after the collision. By then hardly any of the pairs that
started are missing from the counts of the two states.

```lean
theorem PhyslibColdAtoms.Scattering.eventually_ladder_near.{u_1, u_2} {ρ₁ : Type u_1} {ρ₂ : Type u_2}
  [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂]
  {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {B X K : ℝ}
  (n₁ : A₁.p ≠ A₁.p') (n₂ : A₂.p ≠ A₂.p') (c₁ : A₁.Careful r₁ B X K) (c₂ : A₂.Careful r₂ B X K)
  (R₁ : 0 < A₁.recoil) (R₂ : 0 < A₂.recoil) (X0 : 0 ≤ X) (X1 : X ≤ 1)
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (mD : MeasurableSet D)
  (hD :
    ∀ κ ∈ D, |A₁.detuning (WithLp.fst κ)| ≤ A₁.recoil ∧ |A₂.detuning (WithLp.snd κ)| ≤ A₂.recoil)
  {φ₁ φ₂ σ ρ₀ ρ' : ℝ} (h₁ : A₁.mirror.duration ≤ σ) (h₂ : A₂.mirror.duration ≤ σ)
  (j₁ : ρ₀ ≤ A₁.mirror.duration + A₁.delay) (j₂ : ρ₀ ≤ A₂.mirror.duration + A₂.delay)
  (k₁ : A₁.mirror.duration + A₁.delay + A₁.split.duration ≤ ρ')
  (k₂ : A₂.mirror.duration + A₂.delay + A₂.split.duration ≤ ρ')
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
  (f0 : f ≠ 0) {t : ℕ → ℝ} (ht : Filter.Tendsto t Filter.atTop Filter.atTop)
  {a b :
    ℕ →
      ℝ →
        (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
          ↥(PhyslibColdAtoms.Scattering.Packet
              (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                PhyslibColdAtoms.Scattering.Space3))}
  (h :
    ∀ (n : ℕ), PhyslibColdAtoms.Scattering.LadderFlight A₁ A₂ r₁ r₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a n) (b n))
  {a₂ b₂ :
    ℕ →
      ℝ →
        Fin 2 × Fin 2 →
          ↥(PhyslibColdAtoms.Scattering.Packet
              (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                PhyslibColdAtoms.Scattering.Space3))}
  (h' : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a₂ n) (b₂ n))
  (same : ∀ (n : ℕ), a n 0 = PhyslibColdAtoms.Scattering.extend (a₂ n 0))
  (start :
    Filter.Tendsto
      (fun n =>
        ‖a₂ n 0 - fun i =>
            (PhyslibColdAtoms.Scattering.mult fun κ =>
                PhyslibQuantumMechanics.Bragg.ph
                  (-(t n * (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy i κ)))
              (f i)‖)
      Filter.atTop (nhds 0))
  {ε : ℝ} (hε : 0 < ε) :
  ∀ᶠ (n : ℕ) in Filter.atTop,
    0 < PhyslibColdAtoms.Scattering.total (PhyslibColdAtoms.Scattering.counts D (b₂ n ρ')) ∧
      PhyslibColdAtoms.Scattering.sizeOf₂ (a n 0) ≤
          (1 + ε) *
            √(PhyslibColdAtoms.Scattering.total (PhyslibColdAtoms.Scattering.counts D (b₂ n ρ'))) ∧
        (PhyslibColdAtoms.Scattering.sizeOf₂ fun i =>
            b n ρ' (PhyslibColdAtoms.Scattering.rung₂ i) - b₂ n ρ' i) ≤
          (30 * (K * X) * (1 + 2 * X) + ε) *
            √(PhyslibColdAtoms.Scattering.total (PhyslibColdAtoms.Scattering.counts D (b₂ n ρ')))
```

Hypotheses:

- `n₁ : A₁.p ≠ A₁.p'`
- `n₂ : A₂.p ≠ A₂.p'`
- `c₁ : A₁.Careful r₁ B X K`
- `c₂ : A₂.Careful r₂ B X K`
- `R₁ : 0 < A₁.recoil`
- `R₂ : 0 < A₂.recoil`
- `X0 : 0 ≤ X`
- `X1 : X ≤ 1`
- `mD : MeasurableSet D`
- `hD : ∀ κ ∈ D, |A₁.detuning (WithLp.fst κ)| ≤ A₁.recoil ∧ |A₂.detuning (WithLp.snd κ)| ≤ A₂.recoil`
- `h₁ : A₁.mirror.duration ≤ σ`
- `h₂ : A₂.mirror.duration ≤ σ`
- `j₁ : ρ₀ ≤ A₁.mirror.duration + A₁.delay`
- `j₂ : ρ₀ ≤ A₂.mirror.duration + A₂.delay`
- `k₁ : A₁.mirror.duration + A₁.delay + A₁.split.duration ≤ ρ'`
- `k₂ : A₂.mirror.duration + A₂.delay + A₂.split.duration ≤ ρ'`
- `hf : ∀ (i : Fin 2 × Fin 2), ∀ᵐ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), κ ∉ D → ↑↑(f i) κ = 0`
- `f0 : f ≠ 0`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `h : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.LadderFlight A₁ A₂ r₁ r₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a n) (b n)`
- `h' : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a₂ n) (b₂ n)`
- `same : ∀ (n : ℕ), a n 0 = PhyslibColdAtoms.Scattering.extend (a₂ n 0)`
- `start : Filter.Tendsto (fun n => ‖a₂ n 0 - fun i => (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-(t n * (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy i κ))) (f i)‖) Filter.atTop (nhds 0)`
- `hε : 0 < ε`
