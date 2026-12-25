# The Bell test on two Gaussian atoms with Bragg pulses of any shape

Module `PhyslibColdAtoms.Scattering.PulsedGaussianBell`, source [`PhyslibColdAtoms/Scattering/PulsedGaussianBell.lean`](../../../PhyslibColdAtoms/Scattering/PulsedGaussianBell.lean).

## Overview

The Doppler shift of a pair comes from its total momentum, once the selections are small. It has the opposite sign for the two atoms. If the
two splitting pulses have the same shape and the area `π/2`, its first order drops out of `S` and the fourth order is left. A mirror pulse misses some
atoms, in the second order. A wrong area adds to the bias of a splitting pulse and to the amplitude that a mirror pulse misses. The bound of
`TwoGaussianBell` goes down by the squares of these numbers.

## Key results

* `exists_pairPrice_le` : the price of the pulses for small selections, from the motion of the centre of mass.
* `BraggLasers.exists_moments` : its mean over the pairs, from the size of the Doppler shift.
* `dopplerSpread` : the bound `X` on the mean square of the Doppler shift.
* `SixTail.pulsed_chsh_near_max` : slow pairs with any correlation of total and relative momentum.
* `SixTail.pulsed_two_gaussian_chsh` : **the bound on `S`** for two Gaussian atoms of any masses and widths, and pulses of any areas and shapes,
  `S > 2√2(1 - (1 + ω)2β²/(1 - β)²) - ((1 + β)/(1 - β))² cost(√X) - (3/2)(1 + 1/ω)G² - δ`.
* `SixTail.pulsed_two_gaussian_chsh_near_max` : **`S > 2√2 - δ`** for slow pairs, narrow spreads of momenta and good enough pulses.

## Hypotheses

Those of `PulsedCollision` and `TwoGaussians`. The lasers are on resonance for the
mean total momentum, and the selections are small. The numbers in the cost are not the best ones.

## A. The price for small selections

### `PhyslibColdAtoms.Scattering.shift_bounds`

The numbers for one atom, with the Doppler shift `v` of the centre and a small rest `e`.

```lean
theorem PhyslibColdAtoms.Scattering.shift_bounds {η τ : ℝ} (hη : 0 ≤ η) (hτ : 0 ≤ τ) (v e : ℝ) :
  33 / 2 * (η + |v + e| * τ) ^ 2 ≤ 17 * (η + |v| * τ) ^ 2 + 1000 * (e ^ 2 * τ ^ 2) ∧
    13 / 2 * (η + (v + e) ^ 2 * τ) ^ 2 ≤ 7 * (η + v ^ 2 * τ) ^ 2 + 2000000 * (e ^ 4 * τ ^ 2)
```

Hypotheses:

- `hη : 0 ≤ η`
- `hτ : 0 ≤ τ`

### `PhyslibColdAtoms.Scattering.exists_pairPrice_le`

**The price of the pulses for small selections**: only the motion of the centre of mass is left, and what is wrong with the pulses themselves.

```lean
theorem PhyslibColdAtoms.Scattering.exists_pairPrice_le (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (B : PhyslibColdAtoms.Scattering.BraggLasers) (P₀ q : PhyslibColdAtoms.Scattering.Space3)
  {κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε) :
  ∃ r > 0,
    ∀ (P x : PhyslibColdAtoms.Scattering.Space3),
      ‖x‖ < r →
        PhyslibColdAtoms.Scattering.pairPrice M B κ P₀ q P x ≤
          3 / 2 * (1 + 1 / κ) * B.mismatch ^ 2 +
                17 *
                  (PhyslibColdAtoms.Scattering.mirrorMiss B.mirror₁ (M.centreShift P₀ q P) ^ 2 +
                    PhyslibColdAtoms.Scattering.mirrorMiss B.mirror₂ (M.centreShift P₀ q P) ^ 2) +
              7 *
                (PhyslibColdAtoms.Scattering.splitBias B.split₁ (M.centreShift P₀ q P) ^ 2 +
                  PhyslibColdAtoms.Scattering.splitBias B.split₂ (M.centreShift P₀ q P) ^ 2) +
            ε
```

Hypotheses:

- `hκ : 0 < κ`
- `hε : 0 < ε`

### `PhyslibColdAtoms.Scattering.exists_even_split`

The linear part of a price goes into the second moment, for the size `d` of the Doppler shift.

```lean
theorem PhyslibColdAtoms.Scattering.exists_even_split {K d ε : ℝ} (hK : 0 ≤ K) (hd : 0 ≤ d) (hε : 0 < ε) :
  ∃ r > 0, ∀ (f : ℝ), 1 ≤ f → K * (r + f * d ^ 2 / r) ≤ f * (2 * K * d) + ε
```

Hypotheses:

- `hK : 0 ≤ K`
- `hd : 0 ≤ d`
- `hε : 0 < ε`

### `PhyslibColdAtoms.Scattering.BraggLasers.exists_moments`

**The price as a sum of moments**: for the size `d` of the Doppler shift, it is at most `a v² + a' v⁴ + c`, and the mean of that is at most the
cost of the pulses.

```lean
theorem PhyslibColdAtoms.Scattering.BraggLasers.exists_moments (B : PhyslibColdAtoms.Scattering.BraggLasers)
  {d : ℝ} (hd : 0 ≤ d) (κ : ℝ) {ε : ℝ} (hε : 0 < ε) :
  ∃ a a' c,
    0 ≤ a ∧
      0 ≤ a' ∧
        3 / 2 * (1 + 1 / κ) * B.mismatch ^ 2 ≤ c ∧
          (∀ (v : ℝ),
              3 / 2 * (1 + 1 / κ) * B.mismatch ^ 2 +
                    17 *
                      (PhyslibColdAtoms.Scattering.mirrorMiss B.mirror₁ v ^ 2 +
                        PhyslibColdAtoms.Scattering.mirrorMiss B.mirror₂ v ^ 2) +
                  7 *
                    (PhyslibColdAtoms.Scattering.splitBias B.split₁ v ^ 2 +
                      PhyslibColdAtoms.Scattering.splitBias B.split₂ v ^ 2) ≤
                a * v ^ 2 + a' * v ^ 4 + c) ∧
            ∀ (F F' : ℝ),
              1 ≤ F →
                F' ≤ 22 / 21 * F →
                  F' * (a * d ^ 2 + a' * (3 * (d ^ 2) ^ 2)) + c ≤
                    F * B.cost d + 3 / 2 * (1 + 1 / κ) * B.mismatch ^ 2 + ε
```

Hypotheses:

- `hd : 0 ≤ d`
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

### `PhyslibColdAtoms.Scattering.contrast_numbers`

What a share `K` of the contrast costs, in numbers.

```lean
theorem PhyslibColdAtoms.Scattering.contrast_numbers {V b e δ K : ℝ} (hK : 0 ≤ K) (hV : 1 - e ≤ V)
  (hv : 2 * √2 * (1 - b) - δ / (1 + K) / 2 < 2 * √2 * (1 - e)) :
  2 * √2 * (1 - (1 + K) * b) - δ / 2 ≤ 2 * √2 * ((1 + K) * V - K)
```

Hypotheses:

- `hK : 0 ≤ K`
- `hV : 1 - e ≤ V`
- `hv : 2 * √2 * (1 - b) - δ / (1 + K) / 2 < 2 * √2 * (1 - e)`

### `PhyslibColdAtoms.Scattering.price_numbers`

The last step of the bound in numbers.

```lean
theorem PhyslibColdAtoms.Scattering.price_numbers {u p g δ v I J c : ℝ} (hδ : 0 < δ) (h1 : u - δ / 2 ≤ v)
  (h2 : I ≤ J + (c + δ / 8)) (h3 : J + c ≤ p + g + δ / 8) : u - p - g - δ ≤ v - I - δ / 8
```

Hypotheses:

- `hδ : 0 < δ`
- `h1 : u - δ / 2 ≤ v`
- `h2 : I ≤ J + (c + δ / 8)`
- `h3 : J + c ≤ p + g + δ / 8`

### `PhyslibColdAtoms.Scattering.one_le_factor`

The factor of the price is at least one.

```lean
theorem PhyslibColdAtoms.Scattering.one_le_factor {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β < 1) :
  1 ≤ ((1 + β) / (1 - β)) ^ 2
```

Hypotheses:

- `hβ : 0 ≤ β`
- `hβ1 : β < 1`

### `PhyslibColdAtoms.Scattering.SixTail.pulsed_chsh_near_max`

**Slow pairs and real pulses**, with any correlation of total and relative momentum. `d²` bounds the mean square of the Doppler
shift of the centre of mass, and `3d⁴` that of its fourth power, in the beam and in the scattered atoms. `ω` shares the mismatch of the two
splitting pulses between the contrast and a price of its own.

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.pulsed_chsh_near_max {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R κ : ℝ} (H : PhyslibColdAtoms.Scattering.SixTail L D R κ) (h0 : L.outerSin 0 ≠ 0)
  (ha : L.scatteringLength ≠ 0) (A : ℝ) {β δ ω : ℝ} (hβ : 0 ≤ β) (hβ1 : β < 1) (hδ : 0 < δ)
  (hω : 0 < ω) :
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
                    {b : PhyslibColdAtoms.Scattering.Space3 → ℝ} {d : ℝ},
                    0 ≤ d →
                      (∀ (P K : PhyslibColdAtoms.Scattering.Space3), ‖φ P K‖ ≤ b P) →
                        MeasureTheory.Integrable (fun P => b P ^ 2) ρ →
                          PhyslibColdAtoms.Scattering.MeanSquareBound ρ φ b k n n'
                              (M.centreShift P₀ (k • ↑n' - k • ↑n)) (d ^ 2) →
                            PhyslibColdAtoms.Scattering.MeanSquareBound ρ φ b k n n'
                                (fun P => M.centreShift P₀ (k • ↑n' - k • ↑n) P ^ 2)
                                (3 * (d ^ 2) ^ 2) →
                              ∃ η₀ > 0,
                                ∀ η ∈ Set.Ioo 0 η₀,
                                  ∃ α,
                                    ∀ᶠ (t : ℝ) in Filter.atTop,
                                      2 * √2 * (1 - (1 + ω) * (2 * β ^ 2 / (1 - β) ^ 2)) -
                                              ((1 + β) / (1 - β)) ^ 2 * B.cost d -
                                            3 / 2 * (1 + 1 / ω) * B.mismatch ^ 2 -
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
- `hω : 0 < ω`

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
and the widths `1/s₁`, `1/s₂`. The beam's share in both directions is at most `β < 1`, as in `two_gaussian_chsh`. With the mean square `X` of the Doppler shift,
`X = (ħ|q|/(m₁ + m₂))² (1/(4a) + 4k²(s₁²μ₁ - s₂²μ₂)²/a²)`, `a = s₁²μ₁² + s₂²μ₂²`, `q = k(n' - n)`, a slow enough pair gives
`S > 2√2(1 - (1 + ω)2β²/(1 - β)²) - ((1 + β)/(1 - β))² cost(√X) - (3/2)(1 + 1/ω)G² - δ`, with the cost of the four pulses from `BraggLasers.cost` and
the mismatch `G` of the two splitting pulses. The areas of the pulses may have any value.

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.pulsed_two_gaussian_chsh
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R κ : ℝ}
  (H : PhyslibColdAtoms.Scattering.SixTail L D R κ) (h0 : L.outerSin 0 ≠ 0)
  (ha : L.scatteringLength ≠ 0) {β δ ω : ℝ} (hβ : 0 ≤ β) (hβ1 : β < 1) (hδ : 0 < δ) (hω : 0 < ω) :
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
                      2 * √2 * (1 - (1 + ω) * (2 * β ^ 2 / (1 - β) ^ 2)) -
                              ((1 + β) / (1 - β)) ^ 2 *
                                B.cost
                                  √(PhyslibColdAtoms.Scattering.dopplerSpread M s₁ s₂ k
                                      (k • ↑n' - k • ↑n)) -
                            3 / 2 * (1 + 1 / ω) * B.mismatch ^ 2 -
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
- `hω : 0 < ω`

### `PhyslibColdAtoms.Scattering.SixTail.pulsed_two_gaussian_chsh_near_max`

**`S > 2√2 - δ` for two Gaussian atoms with real Bragg pulses**: for every `δ > 0`, any slow enough pair with a narrow enough
spread of momenta (both widths `1/s₁`, `1/s₂` reduced together, `l` large) and good enough pulses breaks the Bell inequality this
strongly. Good enough means short, with areas close to `π/2` and `π`, and with nearly equal splitting pulses. This holds in any two directions other than the beam's.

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
                        B.Within V₀ →
                          ∃ η₀ > 0,
                            ∀ η ∈ Set.Ioo 0 η₀,
                              ∃ α,
                                ∀ᶠ (t : ℝ) in Filter.atTop,
                                  2 * √2 - δ <
                                    PhyslibColdAtoms.Scattering.pulsedCHSH M B MeasureTheory.volume
                                      (q₁ + q₂) t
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
