# The Bell test on two Gaussian atoms with Bragg pulses of any shape

Module `PhyslibColdAtoms.Scattering.PulsedGaussianBell`, source [`PhyslibColdAtoms/Scattering/PulsedGaussianBell.lean`](../../../PhyslibColdAtoms/Scattering/PulsedGaussianBell.lean).

## Overview

The Doppler shift of a pair comes from its total momentum, once the selections are small. It has the opposite sign for the two atoms. The
two splitting pulses have the same shape, so its first order drops out of `S` and the fourth order is left, with the area in time `J`
(`tipArea`) of the shape. A mirror pulse with the time `τ` (`missTime`) misses some atoms, in the second order. The bound of `TwoGaussianBell` goes down by these two terms.

## Key results

* `exists_pairPrice_le` : the price of the pulses for small selections, from the motion of the centre of mass.
* `short_pulses` : short pulses of any shape are cheap.
* `dopplerSpread` : the bound `X` on the mean square of the Doppler shift.
* `SixTail.pulsed_chsh_near_max` : slow pairs with any correlation of total and relative momentum.
* `SixTail.pulsed_two_gaussian_chsh` : **the bound on `S`** for two Gaussian atoms of any masses and widths,
  `S > 2√2(1 - 2β²/(1 - β)²) - ((1 + β)/(1 - β))² (18X(τ₁² + τ₂²) + 44X²J²) - δ`.
* `SixTail.pulsed_two_gaussian_chsh_near_max` : **`S > 2√2 - δ`** for slow pairs, narrow spreads of momenta and short enough pulses.

## Hypotheses

Those of `PulsedCollision` and `TwoGaussians`. The lasers are on resonance for the
mean total momentum, and the selections are small. The numbers `18` and `44` are not the best ones.

## A. The price for small selections

### `PhyslibColdAtoms.Scattering.shift_bounds`

The numbers for one atom, with the Doppler shift `v` of the centre and a small rest `e`.

```lean
theorem PhyslibColdAtoms.Scattering.shift_bounds (v e : ℝ) :
  33 / 2 * (v + e) ^ 2 ≤ 17 * v ^ 2 + 1000 * e ^ 2 ∧
    13 / 2 * (v + e) ^ 4 ≤ 7 * v ^ 4 + 2000000 * e ^ 4
```

### `PhyslibColdAtoms.Scattering.exists_pairPrice_le`

**The price of the pulses for small selections**: only the motion of the centre of mass is left.

```lean
theorem PhyslibColdAtoms.Scattering.exists_pairPrice_le (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (B : PhyslibColdAtoms.Scattering.BraggLasers) (P₀ q : PhyslibColdAtoms.Scattering.Space3)
  {κ ε : ℝ} (hε : 0 < ε) :
  ∃ r > 0,
    ∀ (P x : PhyslibColdAtoms.Scattering.Space3),
      ‖x‖ < r →
        PhyslibColdAtoms.Scattering.pairPrice M B κ P₀ q P x ≤
          17 * (B.mirror₁.missTime ^ 2 + B.mirror₂.missTime ^ 2) * M.centreShift P₀ q P ^ 2 +
              14 * B.split.tipArea ^ 2 * M.centreShift P₀ q P ^ 4 +
            ε
```

Hypotheses:

- `hε : 0 < ε`

### `PhyslibColdAtoms.Scattering.mean_price_le`

The mean of the price over the pairs, from the second and the fourth moment.

```lean
theorem PhyslibColdAtoms.Scattering.mean_price_le
  {ρ : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3}
  {v N b : PhyslibColdAtoms.Scattering.Space3 → ℝ} {C W X Y F a a' : ℝ} (cv : Continuous v)
  (iN : MeasureTheory.Integrable N ρ) (N0 : ∀ (P : PhyslibColdAtoms.Scattering.Space3), 0 ≤ N P)
  (Nb : ∀ (P : PhyslibColdAtoms.Scattering.Space3), N P ≤ C * b P ^ 2)
  (i1 : MeasureTheory.Integrable (fun P => v P ^ 2 * b P ^ 2) ρ)
  (i2 : MeasureTheory.Integrable (fun P => v P ^ 4 * b P ^ 2) ρ)
  (eW : ∫ (P : PhyslibColdAtoms.Scattering.Space3), N P ∂ρ = W) (hw : 0 < W) (a0 : 0 ≤ a)
  (a0' : 0 ≤ a') (M1 : ∫ (P : PhyslibColdAtoms.Scattering.Space3), v P ^ 2 * N P ∂ρ ≤ X * F * W)
  (M2 : ∫ (P : PhyslibColdAtoms.Scattering.Space3), v P ^ 4 * N P ∂ρ ≤ Y * F * W) (ε : ℝ) :
  (∫ (P : PhyslibColdAtoms.Scattering.Space3), (a * v P ^ 2 + a' * v P ^ 4 + ε) * N P ∂ρ) / W ≤
    F * (a * X + a' * Y) + ε
```

Hypotheses:

- `cv : Continuous v`
- `iN : MeasureTheory.Integrable N ρ`
- `N0 : ∀ (P : PhyslibColdAtoms.Scattering.Space3), 0 ≤ N P`
- `Nb : ∀ (P : PhyslibColdAtoms.Scattering.Space3), N P ≤ C * b P ^ 2`
- `i1 : MeasureTheory.Integrable (fun P => v P ^ 2 * b P ^ 2) ρ`
- `i2 : MeasureTheory.Integrable (fun P => v P ^ 4 * b P ^ 2) ρ`
- `eW : ∫ (P : PhyslibColdAtoms.Scattering.Space3), N P ∂ρ = W`
- `hw : 0 < W`
- `a0 : 0 ≤ a`
- `a0' : 0 ≤ a'`
- `M1 : ∫ (P : PhyslibColdAtoms.Scattering.Space3), v P ^ 2 * N P ∂ρ ≤ X * F * W`
- `M2 : ∫ (P : PhyslibColdAtoms.Scattering.Space3), v P ^ 4 * N P ∂ρ ≤ Y * F * W`

### `PhyslibColdAtoms.Scattering.price_numbers`

The numbers `18` and `44`.

```lean
theorem PhyslibColdAtoms.Scattering.price_numbers {F F' X y z : ℝ} (hX : 0 ≤ X) (hF0 : 0 ≤ F)
  (hF : F' ≤ 22 / 21 * F) (hy : 0 ≤ y) (hz : 0 ≤ z) :
  F' * (17 * y * X + 14 * z * (3 * X ^ 2)) ≤ F * (18 * X * y + 44 * X ^ 2 * z)
```

Hypotheses:

- `hX : 0 ≤ X`
- `hF0 : 0 ≤ F`
- `hF : F' ≤ 22 / 21 * F`
- `hy : 0 ≤ y`
- `hz : 0 ≤ z`

### `PhyslibColdAtoms.Scattering.short_pulses`

**Short pulses are cheap**: a mean square duration below this number is enough, whatever the shape.

```lean
theorem PhyslibColdAtoms.Scattering.short_pulses (B : PhyslibColdAtoms.Scattering.BraggLasers) {ε F X : ℝ}
  (_hε : 0 < ε) (F0 : 0 ≤ F) (X0 : 0 ≤ X) {V₀ : ℝ}
  (hV₀ : V₀ = min 1 (ε / (F * (46 * X + 68 * X ^ 2) + 1))) (g₀ : B.split.meanSquare < V₀)
  (g₁ : B.mirror₁.meanSquare < V₀) (g₂ : B.mirror₂.meanSquare < V₀) :
  F *
      (18 * X * (B.mirror₁.missTime ^ 2 + B.mirror₂.missTime ^ 2) +
        44 * X ^ 2 * B.split.tipArea ^ 2) ≤
    ε
```

Hypotheses:

- `_hε : 0 < ε`
- `F0 : 0 ≤ F`
- `X0 : 0 ≤ X`
- `hV₀ : V₀ = min 1 (ε / (F * (46 * X + 68 * X ^ 2) + 1))`
- `g₀ : B.split.meanSquare < V₀`
- `g₁ : B.mirror₁.meanSquare < V₀`
- `g₂ : B.mirror₂.meanSquare < V₀`

## B. Slow pairs

### `PhyslibColdAtoms.Scattering.MeanSquareBound`

**A bound `Y` on the mean of `v²`**, for a factor `v P` that depends on the total momentum: in the beam's atoms in the two directions
`n`, `n'` and in the scattered atoms. The wave `φ P` is below `b P`.

```lean
structure PhyslibColdAtoms.Scattering.MeanSquareBound
  (ρ : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  (φ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ)
  (b : PhyslibColdAtoms.Scattering.Space3 → ℝ) (k : ℝ)
  (n n' : ↑PhyslibColdAtoms.Scattering.Direction) (v : PhyslibColdAtoms.Scattering.Space3 → ℝ)
  (Y : ℝ) : Prop
```

Definition:

```lean
structure MeanSquareBound (ρ : Measure Space3) (φ : Space3 → Space3 → ℂ) (b : Space3 → ℝ) (k : ℝ) (n n' : Direction) (v : Space3 → ℝ)
    (Y : ℝ) : Prop where
  bound : Integrable (fun P => v P ^ 2 * b P ^ 2) ρ
  total : Integrable (fun P => v P ^ 2 * ∫ K, ‖φ P K‖ ^ 2) ρ
  beam : ∀ m ∈ ({n, n'} : Set Direction), ∫ P, v P ^ 2 * ‖φ P (k • (m : Space3))‖ ^ 2 ∂ρ ≤ Y * ∫ P, ‖φ P (k • (m : Space3))‖ ^ 2 ∂ρ
  scattered : ∫ P, v P ^ 2 * ‖∫ e : Direction, φ P (k • (e : Space3)) ∂solidAngle‖ ^ 2 ∂ρ ≤
    Y * ∫ P, ‖∫ e : Direction, φ P (k • (e : Space3)) ∂solidAngle‖ ^ 2 ∂ρ
```

### `PhyslibColdAtoms.Scattering.final_numbers`

The last step of the bound in numbers.

```lean
theorem PhyslibColdAtoms.Scattering.final_numbers {V β ε δ κ' F F' X y z I a a' : ℝ} (hδ : 0 < δ)
  (hκ' : κ' = δ / 32) (hV : 1 - 2 * ε ^ 2 / (1 - ε) ^ 2 ≤ V) (hV0 : 0 ≤ V) (hV1 : V ≤ 1)
  (hv : 2 * √2 * (1 - 2 * β ^ 2 / (1 - β) ^ 2) - δ / 2 < 2 * √2 * (1 - 2 * ε ^ 2 / (1 - ε) ^ 2))
  (hX : 0 ≤ X) (hF0 : 0 ≤ F) (hF : F' ≤ 22 / 21 * F) (hy : 0 ≤ y) (hz : 0 ≤ z) (ha : a = 17 * y)
  (ha' : a' = 14 * z) (hI : I ≤ F' * (a * X + a' * (3 * X ^ 2)) + δ / 8) :
  2 * √2 * (1 - 2 * β ^ 2 / (1 - β) ^ 2) - F * (18 * X * y + 44 * X ^ 2 * z) - δ ≤
    2 * √2 * ((1 + κ') * V - κ') - I - δ / 8
```

Hypotheses:

- `hδ : 0 < δ`
- `hκ' : κ' = δ / 32`
- `hV : 1 - 2 * ε ^ 2 / (1 - ε) ^ 2 ≤ V`
- `hV0 : 0 ≤ V`
- `hV1 : V ≤ 1`
- `hv : 2 * √2 * (1 - 2 * β ^ 2 / (1 - β) ^ 2) - δ / 2 < 2 * √2 * (1 - 2 * ε ^ 2 / (1 - ε) ^ 2)`
- `hX : 0 ≤ X`
- `hF0 : 0 ≤ F`
- `hF : F' ≤ 22 / 21 * F`
- `hy : 0 ≤ y`
- `hz : 0 ≤ z`
- `ha : a = 17 * y`
- `ha' : a' = 14 * z`
- `hI : I ≤ F' * (a * X + a' * (3 * X ^ 2)) + δ / 8`

### `PhyslibColdAtoms.Scattering.SixTail.pulsed_chsh_near_max`

**Slow pairs and real pulses**, with any correlation of total and relative momentum. `X` bounds the mean square of the Doppler
shift of the centre of mass, and `3X²` that of its fourth power, in the beam and in the scattered atoms.

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.pulsed_chsh_near_max {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R κ : ℝ} (H : PhyslibColdAtoms.Scattering.SixTail L D R κ) (h0 : L.outerSin 0 ≠ 0)
  (ha : L.scatteringLength ≠ 0) (A : ℝ) {β δ : ℝ} (hβ : 0 ≤ β) (hβ1 : β < 1) (hδ : 0 < δ) :
  ∃ k₀ > 0,
    ∀ {ρ : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3}
      {φ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
      (h : PhyslibColdAtoms.Scattering.IsPairWave ρ φ),
      ∀ k ∈ Set.Ioo 0 k₀,
        0 <
            ∫ (P : PhyslibColdAtoms.Scattering.Space3),
              ‖∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
                    φ P (k • ↑e) ∂PhyslibColdAtoms.Scattering.solidAngle‖ ^
                2 ∂ρ →
          (∀ (P : PhyslibColdAtoms.Scattering.Space3),
              ∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
                  ‖φ P (k • ↑e)‖ ∂PhyslibColdAtoms.Scattering.solidAngle ≤
                A *
                  ‖∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
                      φ P (k • ↑e) ∂PhyslibColdAtoms.Scattering.solidAngle‖) →
            ∀ (n n' : ↑PhyslibColdAtoms.Scattering.Direction),
              ∫ (P : PhyslibColdAtoms.Scattering.Space3), ‖φ P (k • ↑n)‖ ^ 2 ∂ρ ≤
                  (β * (k / (2 * Real.pi) * |L.scatteringLength|)) ^ 2 *
                    ∫ (P : PhyslibColdAtoms.Scattering.Space3),
                      ‖∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
                            φ P (k • ↑e) ∂PhyslibColdAtoms.Scattering.solidAngle‖ ^
                        2 ∂ρ →
                ∫ (P : PhyslibColdAtoms.Scattering.Space3), ‖φ P (k • ↑n')‖ ^ 2 ∂ρ ≤
                    (β * (k / (2 * Real.pi) * |L.scatteringLength|)) ^ 2 *
                      ∫ (P : PhyslibColdAtoms.Scattering.Space3),
                        ‖∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
                              φ P (k • ↑e) ∂PhyslibColdAtoms.Scattering.solidAngle‖ ^
                          2 ∂ρ →
                  ∀ (M : PhyslibColdAtoms.Scattering.TwoMasses)
                    (B : PhyslibColdAtoms.Scattering.BraggLasers)
                    (P₀ : PhyslibColdAtoms.Scattering.Space3)
                    {b : PhyslibColdAtoms.Scattering.Space3 → ℝ} {X : ℝ},
                    0 ≤ X →
                      (∀ (P K : PhyslibColdAtoms.Scattering.Space3), ‖φ P K‖ ≤ b P) →
                        MeasureTheory.Integrable (fun P => b P ^ 2) ρ →
                          PhyslibColdAtoms.Scattering.MeanSquareBound ρ φ b k n n'
                              (M.centreShift P₀ (k • ↑n' - k • ↑n)) X →
                            PhyslibColdAtoms.Scattering.MeanSquareBound ρ φ b k n n'
                                (fun P => M.centreShift P₀ (k • ↑n' - k • ↑n) P ^ 2) (3 * X ^ 2) →
                              ∃ η₀ > 0,
                                ∀ η ∈ Set.Ioo 0 η₀,
                                  ∃ α,
                                    ∀ᶠ (t : ℝ) in Filter.atTop,
                                      2 * √2 * (1 - 2 * β ^ 2 / (1 - β) ^ 2) -
                                            ((1 + β) / (1 - β)) ^ 2 *
                                              (18 * X *
                                                  (B.mirror₁.missTime ^ 2 +
                                                    B.mirror₂.missTime ^ 2) +
                                                44 * X ^ 2 * B.split.tipArea ^ 2) -
                                          δ <
                                        PhyslibColdAtoms.Scattering.pulsedCHSH M B ρ P₀ t
                                          (fun P =>
                                            ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight ⋯ ⋯ ⋯ t)
                                                  (MeasureTheory.MemLp.toLp (φ P) ⋯)))
                                          (k • ↑n) (k • ↑n') (Metric.ball 0 η) α (α + Real.pi / 2)
                                          (3 * Real.pi / 4) (5 * Real.pi / 4)
```

Hypotheses:

- `H : PhyslibColdAtoms.Scattering.SixTail L D R κ`
- `h0 : L.outerSin 0 ≠ 0`
- `ha : L.scatteringLength ≠ 0`
- `hβ : 0 ≤ β`
- `hβ1 : β < 1`
- `hδ : 0 < δ`

### `PhyslibColdAtoms.Scattering.dopplerSpread`

The bound on the mean square of the Doppler shift `ħq·(P - P₀)/(m₁ + m₂)` of two Gaussian atoms.

```lean
def PhyslibColdAtoms.Scattering.dopplerSpread (M : PhyslibColdAtoms.Scattering.TwoMasses) (s₁ s₂ k : ℝ)
  (q : PhyslibColdAtoms.Scattering.Space3) : ℝ
```

Definition:

```lean
noncomputable def _root_.PhyslibColdAtoms.Scattering.dopplerSpread (M : TwoMasses) (s₁ s₂ k : ℝ) (q : Space3) : ℝ :=
  (M.ħ * ‖q‖ / M.total) ^ 2 * totalSpread s₁ s₂ M.μ₁ M.μ₂ k
```

### `PhyslibColdAtoms.Scattering.SixTail.pulsed_two_gaussian_chsh`

**The Bell test on two Gaussian atoms with real Bragg pulses**, for any masses and widths. The atoms have the mean momenta `q₁`, `q₂`
and the widths `1/s₁`, `1/s₂`. The beam's share in both directions is at most `β < 1`, as in `two_gaussian_chsh`. The two
splitting pulses have the area in time `J`, the two mirror pulses the times `τ₁` and `τ₂`. With the mean square `X` of the Doppler shift,
`X = (ħ|q|/(m₁ + m₂))² (1/(4a) + 4k²(s₁²μ₁ - s₂²μ₂)²/a²)`, `a = s₁²μ₁² + s₂²μ₂²`, `q = k(n' - n)`, a slow enough pair gives
`S > 2√2(1 - 2β²/(1 - β)²) - ((1 + β)/(1 - β))² (18X(τ₁² + τ₂²) + 44X²J²) - δ`.

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.pulsed_two_gaussian_chsh
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R κ : ℝ}
  (H : PhyslibColdAtoms.Scattering.SixTail L D R κ) (h0 : L.outerSin 0 ≠ 0)
  (ha : L.scatteringLength ≠ 0) {β δ : ℝ} (hβ : 0 ≤ β) (hβ1 : β < 1) (hδ : 0 < δ) :
  ∃ k₀ > 0,
    ∀ k ∈ Set.Ioo 0 k₀,
      ∀ (M : PhyslibColdAtoms.Scattering.TwoMasses) (B : PhyslibColdAtoms.Scattering.BraggLasers)
        {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (q₁ q₂ : PhyslibColdAtoms.Scattering.Space3)
        (n₀ n n' : ↑PhyslibColdAtoms.Scattering.Direction),
        M.μ₂ • q₁ - M.μ₁ • q₂ = k • ↑n₀ →
          2 * ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2) *
                Real.exp
                  (-(PhyslibColdAtoms.Scattering.relativeWidthSq s₁ s₂ M.μ₁ M.μ₂ * k ^ 2 *
                      ‖↑n - ↑n₀‖ ^ 2)) ≤
              β * (k * |L.scatteringLength| * (1 - Real.exp (-(4 * ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2))))) →
            2 * ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2) *
                  Real.exp
                    (-(PhyslibColdAtoms.Scattering.relativeWidthSq s₁ s₂ M.μ₁ M.μ₂ * k ^ 2 *
                        ‖↑n' - ↑n₀‖ ^ 2)) ≤
                β *
                  (k * |L.scatteringLength| * (1 - Real.exp (-(4 * ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2))))) →
              ∃ η₀ > 0,
                ∀ η ∈ Set.Ioo 0 η₀,
                  ∃ α,
                    ∀ᶠ (t : ℝ) in Filter.atTop,
                      2 * √2 * (1 - 2 * β ^ 2 / (1 - β) ^ 2) -
                            ((1 + β) / (1 - β)) ^ 2 *
                              (18 *
                                    PhyslibColdAtoms.Scattering.dopplerSpread M s₁ s₂ k
                                      (k • ↑n' - k • ↑n) *
                                  (B.mirror₁.missTime ^ 2 + B.mirror₂.missTime ^ 2) +
                                44 *
                                    PhyslibColdAtoms.Scattering.dopplerSpread M s₁ s₂ k
                                        (k • ↑n' - k • ↑n) ^
                                      2 *
                                  B.split.tipArea ^ 2) -
                          δ <
                        PhyslibColdAtoms.Scattering.pulsedCHSH M B MeasureTheory.volume (q₁ + q₂) t
                          (fun P =>
                            ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight ⋯ ⋯ ⋯ t)
                                  (MeasureTheory.MemLp.toLp
                                    (PhyslibColdAtoms.Scattering.twoAtoms s₁ s₂ M.μ₁ M.μ₂ q₁ q₂ P)
                                    ⋯)))
                          (k • ↑n) (k • ↑n') (Metric.ball 0 η) α (α + Real.pi / 2) (3 * Real.pi / 4)
                          (5 * Real.pi / 4)
```

Hypotheses:

- `H : PhyslibColdAtoms.Scattering.SixTail L D R κ`
- `h0 : L.outerSin 0 ≠ 0`
- `ha : L.scatteringLength ≠ 0`
- `hβ : 0 ≤ β`
- `hβ1 : β < 1`
- `hδ : 0 < δ`

### `PhyslibColdAtoms.Scattering.SixTail.pulsed_two_gaussian_chsh_near_max`

**`S > 2√2 - δ` for two Gaussian atoms with real Bragg pulses**: for every `δ > 0`, any slow enough pair with a narrow enough
spread of momenta (both widths `1/s₁`, `1/s₂` reduced together, `l` large) and short enough pulses breaks the Bell inequality this
strongly, in any two directions other than the beam's.

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.pulsed_two_gaussian_chsh_near_max
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R κ : ℝ}
  (H : PhyslibColdAtoms.Scattering.SixTail L D R κ) (h0 : L.outerSin 0 ≠ 0)
  (ha : L.scatteringLength ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
  ∃ k₀ > 0,
    ∀ k ∈ Set.Ioo 0 k₀,
      ∀ (M : PhyslibColdAtoms.Scattering.TwoMasses) {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂)
        (q₁ q₂ : PhyslibColdAtoms.Scattering.Space3)
        (n₀ n n' : ↑PhyslibColdAtoms.Scattering.Direction),
        M.μ₂ • q₁ - M.μ₁ • q₂ = k • ↑n₀ →
          n ≠ n₀ →
            n' ≠ n₀ →
              ∃ l₀ > 0,
                ∀ {l : ℝ} (hl : 0 < l),
                  l₀ < l →
                    ∃ V₀ > 0,
                      ∀ (B : PhyslibColdAtoms.Scattering.BraggLasers),
                        B.split.meanSquare < V₀ →
                          B.mirror₁.meanSquare < V₀ →
                            B.mirror₂.meanSquare < V₀ →
                              ∃ η₀ > 0,
                                ∀ η ∈ Set.Ioo 0 η₀,
                                  ∃ α,
                                    ∀ᶠ (t : ℝ) in Filter.atTop,
                                      2 * √2 - δ <
                                        PhyslibColdAtoms.Scattering.pulsedCHSH M B
                                          MeasureTheory.volume (q₁ + q₂) t
                                          (fun P =>
                                            ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight ⋯ ⋯ ⋯ t)
                                                  (MeasureTheory.MemLp.toLp
                                                    (PhyslibColdAtoms.Scattering.twoAtoms (l * s₁)
                                                      (l * s₂) M.μ₁ M.μ₂ q₁ q₂ P)
                                                    ⋯)))
                                          (k • ↑n) (k • ↑n') (Metric.ball 0 η) α (α + Real.pi / 2)
                                          (3 * Real.pi / 4) (5 * Real.pi / 4)
```

Hypotheses:

- `H : PhyslibColdAtoms.Scattering.SixTail L D R κ`
- `h0 : L.outerSin 0 ≠ 0`
- `ha : L.scatteringLength ≠ 0`
- `hδ : 0 < δ`
