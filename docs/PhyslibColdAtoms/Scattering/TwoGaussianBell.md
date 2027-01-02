# The Bell test on two Gaussian atoms

Module `PhyslibColdAtoms.Scattering.TwoGaussianBell`, source [`PhyslibColdAtoms/Scattering/TwoGaussianBell.lean`](../../../PhyslibColdAtoms/Scattering/TwoGaussianBell.lean).

## Overview

Two Gaussian atoms of any masses and widths collide. Their total and relative momentum are correlated in general. At low
energy this costs nothing in the scattered atoms, and it only makes the beam wider in the relative momentum: `σ` takes the place of
`s` in the beam's share of the atoms in the two directions.

## Key results

* `integral_beam` : the beam's atoms in one direction, summed over the total momentum.
* `integral_scattered_ge` : a lower bound for the scattered ones.
* `two_atoms_share`, `exists_narrow_share` : the beam's share of the atoms in one direction, and how it falls with the spread.
* `SixTail.two_gaussian_chsh` : **the bound on `S`**, with the beam's share
  `β = 2(sk)² e^{-(σk)²|n - n₀|²} / (k|a|(1 - e^{-4(sk)²}))`, `s² = s₁² + s₂²`, `1/σ² = μ₂²/s₁² + μ₁²/s₂²`.
* `SixTail.two_gaussian_chsh_near_max` : **`S > 2√2 - δ`** for slow pairs with narrow enough spreads of momenta, in any two
  directions other than the beam's.

## Hypotheses

Those of `PairBell` and `TwoGaussians`: a hard core and the whole `1/r⁶` tail are allowed, the pulses are ideal for every total
momentum and act long after the collision, there is one pair in each trial, and the selections are small.

## A. The beam and the scattered atoms, summed over the total momentum

### `PhyslibColdAtoms.Scattering.pairAmp`

The wave of two Gaussian atoms as a real number.

```lean
def PhyslibColdAtoms.Scattering.pairAmp (s₁ s₂ μ₁ μ₂ : ℝ)
  (q₁ q₂ P K : PhyslibColdAtoms.Scattering.Space3) : ℝ
```

Definition:

```lean
noncomputable def pairAmp (s₁ s₂ μ₁ μ₂ : ℝ) (q₁ q₂ P K : Space3) : ℝ :=
  Real.exp (-pairExponent s₁ s₂ μ₁ μ₂ (P - (q₁ + q₂)) (K - (μ₂ • q₁ - μ₁ • q₂)))
```

### `PhyslibColdAtoms.Scattering.continuous_pairAmp`

```lean
theorem PhyslibColdAtoms.Scattering.continuous_pairAmp.{u_1} {s₁ s₂ μ₁ μ₂ : ℝ}
  (q₁ q₂ : PhyslibColdAtoms.Scattering.Space3) {α : Type u_1} [TopologicalSpace α]
  {f g : α → PhyslibColdAtoms.Scattering.Space3} (hf : Continuous f) (hg : Continuous g) :
  Continuous fun a => PhyslibColdAtoms.Scattering.pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ (f a) (g a)
```

Hypotheses:

- `hf : Continuous f`
- `hg : Continuous g`

### `PhyslibColdAtoms.Scattering.pairAmp_pos`

```lean
theorem PhyslibColdAtoms.Scattering.pairAmp_pos {s₁ s₂ μ₁ μ₂ : ℝ}
  (q₁ q₂ P K : PhyslibColdAtoms.Scattering.Space3) :
  0 < PhyslibColdAtoms.Scattering.pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P K
```

### `PhyslibColdAtoms.Scattering.pairNumber`

The number that all sums over the total momentum have in common.

```lean
def PhyslibColdAtoms.Scattering.pairNumber (s₁ s₂ μ₁ μ₂ : ℝ) : ℝ
```

Definition:

```lean
noncomputable def pairNumber (s₁ s₂ μ₁ μ₂ : ℝ) : ℝ :=
  ∫ Q : Space3, Real.exp (-(2 * (s₁ ^ 2 * μ₁ ^ 2 + s₂ ^ 2 * μ₂ ^ 2) * ‖Q‖ ^ 2))
```

### `PhyslibColdAtoms.Scattering.pairNumber_pos`

```lean
theorem PhyslibColdAtoms.Scattering.pairNumber_pos {s₁ s₂ μ₁ μ₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂)
  (hμ : μ₁ + μ₂ = 1) : 0 < PhyslibColdAtoms.Scattering.pairNumber s₁ s₂ μ₁ μ₂
```

Hypotheses:

- `h₁ : 0 < s₁`
- `h₂ : 0 < s₂`
- `hμ : μ₁ + μ₂ = 1`

### `PhyslibColdAtoms.Scattering.integral_pairAmp_mul`

**Two relative momenta, summed over the total momentum.**

```lean
theorem PhyslibColdAtoms.Scattering.integral_pairAmp_mul {s₁ s₂ μ₁ μ₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂)
  (hμ : μ₁ + μ₂ = 1) (q₁ q₂ K K' : PhyslibColdAtoms.Scattering.Space3) :
  ∫ (P : PhyslibColdAtoms.Scattering.Space3),
      PhyslibColdAtoms.Scattering.pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P K *
        PhyslibColdAtoms.Scattering.pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P K' =
    PhyslibColdAtoms.Scattering.pairNumber s₁ s₂ μ₁ μ₂ *
      Real.exp
        (-(PhyslibColdAtoms.Scattering.relativeWidthSq s₁ s₂ μ₁ μ₂ *
                ‖K - (μ₂ • q₁ - μ₁ • q₂) + (K' - (μ₂ • q₁ - μ₁ • q₂))‖ ^ 2 /
              2 +
            (s₁ ^ 2 + s₂ ^ 2) * ‖K - (μ₂ • q₁ - μ₁ • q₂) - (K' - (μ₂ • q₁ - μ₁ • q₂))‖ ^ 2 / 2))
```

Hypotheses:

- `h₁ : 0 < s₁`
- `h₂ : 0 < s₂`
- `hμ : μ₁ + μ₂ = 1`

### `PhyslibColdAtoms.Scattering.pairAmp_le`

```lean
theorem PhyslibColdAtoms.Scattering.pairAmp_le {s₁ s₂ μ₁ μ₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂)
  (hμ : μ₁ + μ₂ = 1) (q₁ q₂ P K : PhyslibColdAtoms.Scattering.Space3) :
  PhyslibColdAtoms.Scattering.pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P K ≤
    Real.exp (-(s₁ ^ 2 * s₂ ^ 2 / (s₁ ^ 2 + s₂ ^ 2) * ‖P - (q₁ + q₂)‖ ^ 2))
```

Hypotheses:

- `h₁ : 0 < s₁`
- `h₂ : 0 < s₂`
- `hμ : μ₁ + μ₂ = 1`

### `PhyslibColdAtoms.Scattering.norm_ray_sub`

```lean
theorem PhyslibColdAtoms.Scattering.norm_ray_sub {μ₁ μ₂ : ℝ} (q₁ q₂ : PhyslibColdAtoms.Scattering.Space3)
  {k : ℝ} (hk : 0 < k) {n₀ : ↑PhyslibColdAtoms.Scattering.Direction}
  (hq : μ₂ • q₁ - μ₁ • q₂ = k • ↑n₀) (e : ↑PhyslibColdAtoms.Scattering.Direction) :
  ‖k • ↑e - (μ₂ • q₁ - μ₁ • q₂)‖ ^ 2 = k ^ 2 * ‖↑e - ↑n₀‖ ^ 2
```

Hypotheses:

- `hk : 0 < k`
- `hq : μ₂ • q₁ - μ₁ • q₂ = k • ↑n₀`

### `PhyslibColdAtoms.Scattering.integral_beam`

The beam's atoms in one direction, summed over the total momentum.

```lean
theorem PhyslibColdAtoms.Scattering.integral_beam {s₁ s₂ μ₁ μ₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂)
  (hμ : μ₁ + μ₂ = 1) (q₁ q₂ : PhyslibColdAtoms.Scattering.Space3) {k : ℝ} (hk : 0 < k)
  {n₀ : ↑PhyslibColdAtoms.Scattering.Direction} (hq : μ₂ • q₁ - μ₁ • q₂ = k • ↑n₀)
  (n : ↑PhyslibColdAtoms.Scattering.Direction) :
  ∫ (P : PhyslibColdAtoms.Scattering.Space3),
      PhyslibColdAtoms.Scattering.pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • ↑n) ^ 2 =
    PhyslibColdAtoms.Scattering.pairNumber s₁ s₂ μ₁ μ₂ *
      Real.exp
          (-(PhyslibColdAtoms.Scattering.relativeWidthSq s₁ s₂ μ₁ μ₂ * k ^ 2 * ‖↑n - ↑n₀‖ ^ 2)) ^
        2
```

Hypotheses:

- `h₁ : 0 < s₁`
- `h₂ : 0 < s₂`
- `hμ : μ₁ + μ₂ = 1`
- `hk : 0 < k`
- `hq : μ₂ • q₁ - μ₁ • q₂ = k • ↑n₀`

### `PhyslibColdAtoms.Scattering.integral_scattered_ge`

**The scattered atoms, summed over the total momentum**: at least those of a beam with the width `√(s₁² + s₂²)`.

```lean
theorem PhyslibColdAtoms.Scattering.integral_scattered_ge {s₁ s₂ μ₁ μ₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂)
  (hμ : μ₁ + μ₂ = 1) (q₁ q₂ : PhyslibColdAtoms.Scattering.Space3) {k : ℝ} (hk : 0 < k)
  {n₀ : ↑PhyslibColdAtoms.Scattering.Direction} (hq : μ₂ • q₁ - μ₁ • q₂ = k • ↑n₀) :
  PhyslibColdAtoms.Scattering.pairNumber s₁ s₂ μ₁ μ₂ *
      (∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
          Real.exp
            (-((s₁ ^ 2 + s₂ ^ 2) * k ^ 2 *
                ‖↑e - ↑n₀‖ ^ 2)) ∂PhyslibColdAtoms.Scattering.solidAngle) ^
        2 ≤
    ∫ (P : PhyslibColdAtoms.Scattering.Space3),
      (∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
          PhyslibColdAtoms.Scattering.pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P
            (k • ↑e) ∂PhyslibColdAtoms.Scattering.solidAngle) ^
        2
```

Hypotheses:

- `h₁ : 0 < s₁`
- `h₂ : 0 < s₂`
- `hμ : μ₁ + μ₂ = 1`
- `hk : 0 < k`
- `hq : μ₂ • q₁ - μ₁ • q₂ = k • ↑n₀`

### `PhyslibColdAtoms.Scattering.norm_integral_twoAtoms`

The atoms of the beam that scatter into one direction, for each total momentum.

```lean
theorem PhyslibColdAtoms.Scattering.norm_integral_twoAtoms {s₁ s₂ μ₁ μ₂ : ℝ} (hμ : μ₁ + μ₂ = 1)
  (q₁ q₂ : PhyslibColdAtoms.Scattering.Space3) (k : ℝ) (P : PhyslibColdAtoms.Scattering.Space3) :
  ‖∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
        PhyslibColdAtoms.Scattering.twoAtoms s₁ s₂ μ₁ μ₂ q₁ q₂ P
          (k • ↑e) ∂PhyslibColdAtoms.Scattering.solidAngle‖ =
    ∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
      PhyslibColdAtoms.Scattering.pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P
        (k • ↑e) ∂PhyslibColdAtoms.Scattering.solidAngle
```

Hypotheses:

- `hμ : μ₁ + μ₂ = 1`

### `PhyslibColdAtoms.Scattering.integral_twoAtoms_le`

The number of pairs with the total momentum `P` falls off like a Gaussian.

```lean
theorem PhyslibColdAtoms.Scattering.integral_twoAtoms_le {s₁ s₂ μ₁ μ₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂)
  (hμ : μ₁ + μ₂ = 1) (q₁ q₂ : PhyslibColdAtoms.Scattering.Space3) :
  ∃ C,
    ∀ (P : PhyslibColdAtoms.Scattering.Space3),
      ∫ (K : PhyslibColdAtoms.Scattering.Space3),
          ‖PhyslibColdAtoms.Scattering.twoAtoms s₁ s₂ μ₁ μ₂ q₁ q₂ P K‖ ^ 2 ≤
        C * Real.exp (-(s₁ ^ 2 * s₂ ^ 2 / (s₁ ^ 2 + s₂ ^ 2) * ‖P - (q₁ + q₂)‖ ^ 2)) ^ 2
```

Hypotheses:

- `h₁ : 0 < s₁`
- `h₂ : 0 < s₂`
- `hμ : μ₁ + μ₂ = 1`

### `PhyslibColdAtoms.Scattering.two_atoms_share`

**The beam's share for two Gaussian atoms**, in the form that slow pairs of any wave need.

```lean
theorem PhyslibColdAtoms.Scattering.two_atoms_share {L : PhyslibColdAtoms.Scattering.LongTail}
  (ha : L.scatteringLength ≠ 0) {s₁ s₂ μ₁ μ₂ k β : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (hμ : μ₁ + μ₂ = 1)
  (q₁ q₂ : PhyslibColdAtoms.Scattering.Space3) (hk0 : 0 < k)
  {n₀ : ↑PhyslibColdAtoms.Scattering.Direction} (hq : μ₂ • q₁ - μ₁ • q₂ = k • ↑n₀) :
  0 <
      ∫ (P : PhyslibColdAtoms.Scattering.Space3),
        ‖∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
              PhyslibColdAtoms.Scattering.twoAtoms s₁ s₂ μ₁ μ₂ q₁ q₂ P
                (k • ↑e) ∂PhyslibColdAtoms.Scattering.solidAngle‖ ^
          2 ∧
    (∀ (P : PhyslibColdAtoms.Scattering.Space3),
        ∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
            ‖PhyslibColdAtoms.Scattering.twoAtoms s₁ s₂ μ₁ μ₂ q₁ q₂ P
                (k • ↑e)‖ ∂PhyslibColdAtoms.Scattering.solidAngle ≤
          1 *
            ‖∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
                PhyslibColdAtoms.Scattering.twoAtoms s₁ s₂ μ₁ μ₂ q₁ q₂ P
                  (k • ↑e) ∂PhyslibColdAtoms.Scattering.solidAngle‖) ∧
      ∀ (m : ↑PhyslibColdAtoms.Scattering.Direction),
        2 * ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2) *
              Real.exp
                (-(PhyslibColdAtoms.Scattering.relativeWidthSq s₁ s₂ μ₁ μ₂ * k ^ 2 *
                    ‖↑m - ↑n₀‖ ^ 2)) ≤
            β * (k * |L.scatteringLength| * (1 - Real.exp (-(4 * ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2))))) →
          ∫ (P : PhyslibColdAtoms.Scattering.Space3),
              ‖PhyslibColdAtoms.Scattering.twoAtoms s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • ↑m)‖ ^ 2 ≤
            (β * (k / (2 * Real.pi) * |L.scatteringLength|)) ^ 2 *
              ∫ (P : PhyslibColdAtoms.Scattering.Space3),
                ‖∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
                      PhyslibColdAtoms.Scattering.twoAtoms s₁ s₂ μ₁ μ₂ q₁ q₂ P
                        (k • ↑e) ∂PhyslibColdAtoms.Scattering.solidAngle‖ ^
                  2
```

Hypotheses:

- `ha : L.scatteringLength ≠ 0`
- `h₁ : 0 < s₁`
- `h₂ : 0 < s₂`
- `hμ : μ₁ + μ₂ = 1`
- `hk0 : 0 < k`
- `hq : μ₂ • q₁ - μ₁ • q₂ = k • ↑n₀`

### `PhyslibColdAtoms.Scattering.exists_narrow_share`

With a narrow enough spread of momenta the beam's share is as small as one likes, in any two directions other than its own.

```lean
theorem PhyslibColdAtoms.Scattering.exists_narrow_share {L : PhyslibColdAtoms.Scattering.LongTail}
  (ha : L.scatteringLength ≠ 0) {s₁ s₂ μ₁ μ₂ k β : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (hμ : μ₁ + μ₂ = 1)
  (hk0 : 0 < k) {n₀ n n' : ↑PhyslibColdAtoms.Scattering.Direction} (hn : n ≠ n₀) (hn' : n' ≠ n₀)
  (hβ : 0 < β) :
  ∃ l₀ > 0,
    ∀ (l : ℝ),
      l₀ < l →
        2 * (((l * s₁) ^ 2 + (l * s₂) ^ 2) * k ^ 2) *
              Real.exp
                (-(PhyslibColdAtoms.Scattering.relativeWidthSq (l * s₁) (l * s₂) μ₁ μ₂ * k ^ 2 *
                    ‖↑n - ↑n₀‖ ^ 2)) ≤
            β *
              (k * |L.scatteringLength| *
                (1 - Real.exp (-(4 * (((l * s₁) ^ 2 + (l * s₂) ^ 2) * k ^ 2))))) ∧
          2 * (((l * s₁) ^ 2 + (l * s₂) ^ 2) * k ^ 2) *
              Real.exp
                (-(PhyslibColdAtoms.Scattering.relativeWidthSq (l * s₁) (l * s₂) μ₁ μ₂ * k ^ 2 *
                    ‖↑n' - ↑n₀‖ ^ 2)) ≤
            β *
              (k * |L.scatteringLength| *
                (1 - Real.exp (-(4 * (((l * s₁) ^ 2 + (l * s₂) ^ 2) * k ^ 2)))))
```

Hypotheses:

- `ha : L.scatteringLength ≠ 0`
- `h₁ : 0 < s₁`
- `h₂ : 0 < s₂`
- `hμ : μ₁ + μ₂ = 1`
- `hk0 : 0 < k`
- `hn : n ≠ n₀`
- `hn' : n' ≠ n₀`
- `hβ : 0 < β`

## B. The Bell test

### `PhyslibColdAtoms.Scattering.SixTail.two_gaussian_chsh`

**The Bell test on two Gaussian atoms**, of any masses and any widths. The atoms have the momenta `p₁`, `p₂` with the
amplitude `e^{-s₁²|p₁ - q₁|²} e^{-s₂²|p₂ - q₂|²}`, and `kn₀ = μ₂q₁ - μ₁q₂` is the mean relative momentum, with
`μᵢ = mᵢ/(m₁ + m₂)`. With `s² = s₁² + s₂²` and the width of the relative momentum `1/σ² = μ₂²/s₁² + μ₁²/s₂²` the beam has at most the
share `2(sk)² e^{-(σk)²|n - n₀|²} / (k|a|(1 - e^{-4(sk)²}))` in the direction `n`. If this is at most `β < 1` in both directions, a
slow enough pair gives `S > 2√2 (1 - 2β²/(1 - β)²) - δ`.

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.two_gaussian_chsh {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R κ : ℝ} (H : PhyslibColdAtoms.Scattering.SixTail L D R κ) (h0 : L.outerSin 0 ≠ 0)
  (ha : L.scatteringLength ≠ 0) {β «δ» : ℝ} (hβ : 0 ≤ β) (hβ1 : β < 1) (hδ : 0 < «δ») :
  ∃ k₀ > 0,
    ∀ k ∈ Set.Ioo 0 k₀,
      ∀ {s₁ s₂ μ₁ μ₂ c : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (hμ : μ₁ + μ₂ = 1) (hc : 0 < c)
        (q₁ q₂ : PhyslibColdAtoms.Scattering.Space3)
        (n₀ n n' : ↑PhyslibColdAtoms.Scattering.Direction),
        μ₂ • q₁ - μ₁ • q₂ = k • ↑n₀ →
          2 * ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2) *
                Real.exp
                  (-(PhyslibColdAtoms.Scattering.relativeWidthSq s₁ s₂ μ₁ μ₂ * k ^ 2 *
                      ‖↑n - ↑n₀‖ ^ 2)) ≤
              β * (k * |L.scatteringLength| * (1 - Real.exp (-(4 * ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2))))) →
            2 * ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2) *
                  Real.exp
                    (-(PhyslibColdAtoms.Scattering.relativeWidthSq s₁ s₂ μ₁ μ₂ * k ^ 2 *
                        ‖↑n' - ↑n₀‖ ^ 2)) ≤
                β *
                  (k * |L.scatteringLength| * (1 - Real.exp (-(4 * ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2))))) →
              ∃ η₀ > 0,
                ∀ η ∈ Set.Ioo 0 η₀,
                  ∃ α,
                    ∀ᶠ (t : ℝ) in Filter.atTop,
                      2 * √2 * (1 - 2 * β ^ 2 / (1 - β) ^ 2) - «δ» <
                        PhyslibColdAtoms.Scattering.pairCHSH MeasureTheory.volume c t
                          (fun P =>
                            ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight ⋯ ⋯ hc t)
                                  (MeasureTheory.MemLp.toLp
                                    (PhyslibColdAtoms.Scattering.twoAtoms s₁ s₂ μ₁ μ₂ q₁ q₂ P) ⋯)))
                          (k • ↑n) (k • ↑n') (Metric.ball 0 η) α (α + Real.pi / 2) (3 * Real.pi / 4)
                          (5 * Real.pi / 4)
```

Hypotheses:

- `H : PhyslibColdAtoms.Scattering.SixTail L D R κ`
- `h0 : L.outerSin 0 ≠ 0`
- `ha : L.scatteringLength ≠ 0`
- `hβ : 0 ≤ β`
- `hβ1 : β < 1`
- `hδ : 0 < «δ»`

### `PhyslibColdAtoms.Scattering.SixTail.two_gaussian_chsh_near_max`

**`S > 2√2 - δ` for two Gaussian atoms**, however their total and relative momentum are correlated: for every `δ > 0`, any
slow enough pair with a narrow enough spread of momenta (both widths `1/s₁`, `1/s₂` reduced together, `l` large) breaks the Bell
inequality this strongly, in any two directions other than the beam's.

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.two_gaussian_chsh_near_max
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R κ : ℝ}
  (H : PhyslibColdAtoms.Scattering.SixTail L D R κ) (h0 : L.outerSin 0 ≠ 0)
  (ha : L.scatteringLength ≠ 0) {«δ» : ℝ} (hδ : 0 < «δ») :
  ∃ k₀ > 0,
    ∀ k ∈ Set.Ioo 0 k₀,
      ∀ {s₁ s₂ μ₁ μ₂ c : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (hμ : μ₁ + μ₂ = 1) (hc : 0 < c)
        (q₁ q₂ : PhyslibColdAtoms.Scattering.Space3)
        (n₀ n n' : ↑PhyslibColdAtoms.Scattering.Direction),
        μ₂ • q₁ - μ₁ • q₂ = k • ↑n₀ →
          n ≠ n₀ →
            n' ≠ n₀ →
              ∃ l₀ > 0,
                ∀ {l : ℝ} (hl : 0 < l),
                  l₀ < l →
                    ∃ η₀ > 0,
                      ∀ η ∈ Set.Ioo 0 η₀,
                        ∃ α,
                          ∀ᶠ (t : ℝ) in Filter.atTop,
                            2 * √2 - «δ» <
                              PhyslibColdAtoms.Scattering.pairCHSH MeasureTheory.volume c t
                                (fun P =>
                                  ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight ⋯ ⋯ hc t)
                                        (MeasureTheory.MemLp.toLp
                                          (PhyslibColdAtoms.Scattering.twoAtoms (l * s₁) (l * s₂) μ₁
                                            μ₂ q₁ q₂ P)
                                          ⋯)))
                                (k • ↑n) (k • ↑n') (Metric.ball 0 η) α (α + Real.pi / 2)
                                (3 * Real.pi / 4) (5 * Real.pi / 4)
```

Hypotheses:

- `H : PhyslibColdAtoms.Scattering.SixTail L D R κ`
- `h0 : L.outerSin 0 ≠ 0`
- `ha : L.scatteringLength ≠ 0`
- `hδ : 0 < «δ»`
