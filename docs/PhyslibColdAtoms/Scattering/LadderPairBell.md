# The counts of a pair on its ladders, and `S`

Module `PhyslibColdAtoms.Scattering.LadderPairBell`, source [`PhyslibColdAtoms/Scattering/LadderPairBell.lean`](../../../PhyslibColdAtoms/Scattering/LadderPairBell.lean).

## Overview

Counts that change little change `S` little. So the bound for the amplitudes in `LadderCounts` becomes one for `S`.

## Key results

* `abs_countCHSH_sub_le` : `S` changes by at most `32 η` when each count changes by at most the part `η` of all counts.
* `eventually_ladder_counts` : **the counts on the ladders and those of the two states differ by at most the part `x(2 + x)`** of all pairs, for `x = 544 K X`.

## Hypotheses

Those of `LadderCounts`. The detectors count atoms in the two states only.

## A. Close counts have close values of `S`

### `PhyslibColdAtoms.Scattering.abs_corr_div_sub_le`

The correlation from counts.

```lean
theorem PhyslibColdAtoms.Scattering.abs_corr_div_sub_le {N N' : Fin 2 → Fin 2 → ℝ}
  (h0 : ∀ (i j : Fin 2), 0 ≤ N i j) {η T : ℝ} (hT : 0 < T)
  (eT : N' 0 0 + N' 0 1 + N' 1 0 + N' 1 1 = T) (h : ∀ (i j : Fin 2), |N i j - N' i j| ≤ η * T) :
  |PhyslibQuantumMechanics.Bell.corr N / (N 0 0 + N 0 1 + N 1 0 + N 1 1) -
        PhyslibQuantumMechanics.Bell.corr N' / (N' 0 0 + N' 0 1 + N' 1 0 + N' 1 1)| ≤
    8 * η
```

Hypotheses:

- `h0 : ∀ (i j : Fin 2), 0 ≤ N i j`
- `hT : 0 < T`
- `eT : N' 0 0 + N' 0 1 + N' 1 0 + N' 1 1 = T`
- `h : ∀ (i j : Fin 2), |N i j - N' i j| ≤ η * T`

### `PhyslibColdAtoms.Scattering.abs_countCHSH_sub_le`

**`S` changes by at most `32 η`** when each count changes by at most the part `η` of all counts.

```lean
theorem PhyslibColdAtoms.Scattering.abs_countCHSH_sub_le {N N' : ℝ → ℝ → Fin 2 → Fin 2 → ℝ}
  (h0 : ∀ (φ₁ φ₂ : ℝ) (i j : Fin 2), 0 ≤ N φ₁ φ₂ i j) {η a₀ a₁ b₀ b₁ : ℝ}
  (hT :
    ∀ φ₁ ∈ {a₀, a₁}, ∀ φ₂ ∈ {b₀, b₁}, 0 < N' φ₁ φ₂ 0 0 + N' φ₁ φ₂ 0 1 + N' φ₁ φ₂ 1 0 + N' φ₁ φ₂ 1 1)
  (h :
    ∀ φ₁ ∈ {a₀, a₁},
      ∀ φ₂ ∈ {b₀, b₁},
        ∀ (i j : Fin 2),
          |N φ₁ φ₂ i j - N' φ₁ φ₂ i j| ≤
            η * (N' φ₁ φ₂ 0 0 + N' φ₁ φ₂ 0 1 + N' φ₁ φ₂ 1 0 + N' φ₁ φ₂ 1 1)) :
  |PhyslibColdAtoms.Scattering.countCHSH N a₀ a₁ b₀ b₁ -
        PhyslibColdAtoms.Scattering.countCHSH N' a₀ a₁ b₀ b₁| ≤
    32 * η
```

Hypotheses:

- `h0 : ∀ (φ₁ φ₂ : ℝ) (i j : Fin 2), 0 ≤ N φ₁ φ₂ i j`
- `hT : ∀ φ₁ ∈ {a₀, a₁}, ∀ φ₂ ∈ {b₀, b₁}, 0 < N' φ₁ φ₂ 0 0 + N' φ₁ φ₂ 0 1 + N' φ₁ φ₂ 1 0 + N' φ₁ φ₂ 1 1`
- `h : ∀ φ₁ ∈ {a₀, a₁}, ∀ φ₂ ∈ {b₀, b₁}, ∀ (i j : Fin 2), |N φ₁ φ₂ i j - N' φ₁ φ₂ i j| ≤ η * (N' φ₁ φ₂ 0 0 + N' φ₁ φ₂ 0 1 + N' φ₁ φ₂ 1 0 + N' φ₁ φ₂ 1 1)`

## B. `S` on the ladders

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

### `PhyslibColdAtoms.Scattering.eventually_ladder_counts`

**The counts on the ladders and those of the two states** differ by at most the part `x(2 + x)` of all pairs, for `x = 544 K X`, long after the collision. By then
hardly any of the pairs that started are missing from the counts of the two states.

```lean
theorem PhyslibColdAtoms.Scattering.eventually_ladder_counts.{u_1, u_2} {ρ₁ : Type u_1} {ρ₂ : Type u_2}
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
    0 <
        PhyslibColdAtoms.Scattering.countIn D (b₂ n ρ' (0, 0)) +
              PhyslibColdAtoms.Scattering.countIn D (b₂ n ρ' (0, 1)) +
            PhyslibColdAtoms.Scattering.countIn D (b₂ n ρ' (1, 0)) +
          PhyslibColdAtoms.Scattering.countIn D (b₂ n ρ' (1, 1)) ∧
      PhyslibColdAtoms.Scattering.sizeOf₂ (a n 0) ^ 2 ≤
          (1 + ε) *
            (PhyslibColdAtoms.Scattering.countIn D (b₂ n ρ' (0, 0)) +
                  PhyslibColdAtoms.Scattering.countIn D (b₂ n ρ' (0, 1)) +
                PhyslibColdAtoms.Scattering.countIn D (b₂ n ρ' (1, 0)) +
              PhyslibColdAtoms.Scattering.countIn D (b₂ n ρ' (1, 1))) ∧
        ∀ (i j : Fin 2),
          |PhyslibColdAtoms.Scattering.countIn D
                  (b n ρ' (PhyslibColdAtoms.Scattering.rung₂ (i, j))) -
                PhyslibColdAtoms.Scattering.countIn D (b₂ n ρ' (i, j))| ≤
            (544 * (K * X) * (2 + 544 * (K * X)) + ε) *
              (PhyslibColdAtoms.Scattering.countIn D (b₂ n ρ' (0, 0)) +
                    PhyslibColdAtoms.Scattering.countIn D (b₂ n ρ' (0, 1)) +
                  PhyslibColdAtoms.Scattering.countIn D (b₂ n ρ' (1, 0)) +
                PhyslibColdAtoms.Scattering.countIn D (b₂ n ρ' (1, 1)))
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
