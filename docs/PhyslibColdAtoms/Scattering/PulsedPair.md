# A Bell test in which every pulse is a real one

Module `PhyslibColdAtoms.Scattering.PulsedPair`, source [`PhyslibColdAtoms/Scattering/PulsedPair.lean`](../../../PhyslibColdAtoms/Scattering/PulsedPair.lean).

## Overview

A pair flies apart, meets a mirror pulse, flies on and meets the splitting pulse. The pulses are Bragg pulses of any shape with a Doppler
shift. For an atom with a given momentum the whole sequence is one `2 × 2` matrix, so the counts are those of `PacketBell` with
matrices that depend on the total momentum `P` and the offset `x`.

## Key results

* `mirror_facts` : a mirror pulse with a flight after it, against the ideal one.
* `bias_mul_le`, `norm_turn_mul_sub_le` : what the mirror does to the measurement.
* `chsh_point_ge` : **the price of real pulses for one momentum of the atoms**.
* `labelPulseCorr`, `label_chsh_ge` : the same for all momenta together.

## Hypotheses

The pair is found only in the two selected pairs of momenta. Atoms with one momentum of each pair are left out.

## A. The mirror

### `PhyslibColdAtoms.Scattering.bias_turn_mul`

The measurement after a splitting pulse `S` and a matrix `T` before it.

```lean
theorem PhyslibColdAtoms.Scattering.bias_turn_mul {S : Matrix (Fin 2) (Fin 2) ℂ}
  (hS : S ∈ Matrix.unitaryGroup (Fin 2) ℂ) (T : Matrix (Fin 2) (Fin 2) ℂ) :
  PhyslibColdAtoms.Scattering.pulseBias (S * T) =
      PhyslibColdAtoms.Scattering.pulseBias S * (Complex.normSq (T 0 0) - Complex.normSq (T 1 0)) +
        2 * ((starRingEnd ℂ) (T 0 0) * T 1 0 * PhyslibColdAtoms.Scattering.pulseTurn S).re ∧
    PhyslibColdAtoms.Scattering.pulseTurn (S * T) =
      (starRingEnd ℂ) (T 0 0) *
          (↑(PhyslibColdAtoms.Scattering.pulseBias S) * T 0 1 +
            PhyslibColdAtoms.Scattering.pulseTurn S * T 1 1) +
        (starRingEnd ℂ) (T 1 0) *
          ((starRingEnd ℂ) (PhyslibColdAtoms.Scattering.pulseTurn S) * T 0 1 -
            ↑(PhyslibColdAtoms.Scattering.pulseBias S) * T 1 1)
```

Hypotheses:

- `hS : S ∈ Matrix.unitaryGroup (Fin 2) ℂ`

### `PhyslibColdAtoms.Scattering.IsMirror`

A matrix that swaps the two momenta up to the amplitude `ζ`, with the phase `e` between the two ways.

```lean
structure PhyslibColdAtoms.Scattering.IsMirror (T : Matrix (Fin 2) (Fin 2) ℂ) (ζ : ℝ) (e : ℂ) : Prop
```

Definition:

```lean
structure IsMirror (T : Matrix (Fin 2) (Fin 2) ℂ) (ζ : ℝ) (e : ℂ) : Prop where
  nonneg : 0 ≤ ζ
  le_one : ζ ≤ 1
  zero : ‖T 0 0‖ ≤ ζ
  one : ‖T 1 1‖ ≤ ζ
  up : ‖T 1 0‖ ≤ 1
  down : ‖T 0 1‖ ≤ 1
  phase : ‖conj (T 1 0) * T 0 1 - e‖ ≤ ζ ^ 2
```

### `PhyslibColdAtoms.Scattering.bias_mul_le`

```lean
theorem PhyslibColdAtoms.Scattering.bias_mul_le {S T : Matrix (Fin 2) (Fin 2) ℂ} {ζ : ℝ} {e : ℂ}
  (hS : S ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hT : PhyslibColdAtoms.Scattering.IsMirror T ζ e) :
  |PhyslibColdAtoms.Scattering.pulseBias (S * T)| ≤
    |PhyslibColdAtoms.Scattering.pulseBias S| + 2 * ζ
```

Hypotheses:

- `hS : S ∈ Matrix.unitaryGroup (Fin 2) ℂ`
- `hT : PhyslibColdAtoms.Scattering.IsMirror T ζ e`

### `PhyslibColdAtoms.Scattering.norm_turn_mul_sub_le`

```lean
theorem PhyslibColdAtoms.Scattering.norm_turn_mul_sub_le {S T : Matrix (Fin 2) (Fin 2) ℂ} {ζ : ℝ} {e : ℂ}
  (hS : S ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hT : PhyslibColdAtoms.Scattering.IsMirror T ζ e) :
  ‖PhyslibColdAtoms.Scattering.pulseTurn (S * T) -
        (starRingEnd ℂ) (PhyslibColdAtoms.Scattering.pulseTurn S) * e‖ ≤
    2 * ζ ^ 2 + 2 * |PhyslibColdAtoms.Scattering.pulseBias S| * ζ
```

Hypotheses:

- `hS : S ∈ Matrix.unitaryGroup (Fin 2) ℂ`
- `hT : PhyslibColdAtoms.Scattering.IsMirror T ζ e`

### `PhyslibColdAtoms.Scattering.mirrorMiss`

The amplitude that a mirror pulse with the detuning `Δ` misses at most: the part from a wrong area, and the part from the detuning.

```lean
def PhyslibColdAtoms.Scattering.mirrorMiss (S : PhyslibQuantumMechanics.Bragg.PulseShape) (Δ : ℝ) : ℝ
```

Definition:

```lean
noncomputable def mirrorMiss (S : PulseShape) (Δ : ℝ) : ℝ := |Real.cos (S.area / 2)| + |Δ| * S.missTime
```

### `PhyslibColdAtoms.Scattering.splitBias`

The bias of a splitting pulse with the detuning `Δ` at most: the part from a wrong area, and the part from the detuning.

```lean
def PhyslibColdAtoms.Scattering.splitBias (S : PhyslibQuantumMechanics.Bragg.PulseShape) (Δ : ℝ) : ℝ
```

Definition:

```lean
noncomputable def splitBias (S : PulseShape) (Δ : ℝ) : ℝ := |Real.cos S.area| + Δ ^ 2 * S.tipArea
```

### `PhyslibColdAtoms.Scattering.mirrorMiss_nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.mirrorMiss_nonneg (S : PhyslibQuantumMechanics.Bragg.PulseShape)
  (Δ : ℝ) : 0 ≤ PhyslibColdAtoms.Scattering.mirrorMiss S Δ
```

### `PhyslibColdAtoms.Scattering.splitBias_nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.splitBias_nonneg (S : PhyslibQuantumMechanics.Bragg.PulseShape)
  (Δ : ℝ) : 0 ≤ PhyslibColdAtoms.Scattering.splitBias S Δ
```

### `PhyslibColdAtoms.Scattering.mirror_facts`

**A real mirror pulse and the flight after it**, with the phases `d₀`, `d₁` of the two momenta. The pulse has any area and any shape
that is the same forwards and backwards in time.

```lean
theorem PhyslibColdAtoms.Scattering.mirror_facts {S : PhyslibQuantumMechanics.Bragg.PulseShape}
  (hS' : S.IsSymmetric) (Δ χ : ℝ) {d₀ d₁ : ℂ} (h₀ : ‖d₀‖ = 1) (h₁ : ‖d₁‖ = 1) :
  ∃ ζ ≤ PhyslibColdAtoms.Scattering.mirrorMiss S Δ,
    PhyslibColdAtoms.Scattering.IsMirror
      (!![d₀, 0; 0, d₁] * PhyslibColdAtoms.Scattering.wholePulse S Δ χ) ζ
      ((starRingEnd ℂ) d₁ * d₀ * PhyslibQuantumMechanics.Bragg.ph (-(2 * χ)))
```

Hypotheses:

- `hS' : S.IsSymmetric`
- `h₀ : ‖d₀‖ = 1`
- `h₁ : ‖d₁‖ = 1`

## B. One momentum of the atoms

### `PhyslibColdAtoms.Scattering.norm_add_sub_le`

```lean
theorem PhyslibColdAtoms.Scattering.norm_add_sub_le {x y : ℂ} {m : ℝ} (hx : ‖x‖ ≤ m) (hy : ‖y‖ ≤ m) :
  ‖x + y‖ + ‖x - y‖ ≤ 2 * √2 * m
```

Hypotheses:

- `hx : ‖x‖ ≤ m`
- `hy : ‖y‖ ≤ m`

### `PhyslibColdAtoms.Scattering.norm_chsh_sub_le`

The CHSH sum of products of two turns moves by at most `2√2` times the errors of both.

```lean
theorem PhyslibColdAtoms.Scattering.norm_chsh_sub_le {x₀ x₁ y₀ y₁ X₀ X₁ Y₀ Y₁ : ℂ} {d d' : ℝ}
  (hx₀ : ‖x₀ - X₀‖ ≤ d) (hx₁ : ‖x₁ - X₁‖ ≤ d) (hy₀ : ‖y₀ - Y₀‖ ≤ d') (hy₁ : ‖y₁ - Y₁‖ ≤ d')
  (n₀ : ‖y₀‖ ≤ 1) (n₁ : ‖y₁‖ ≤ 1) (N₀ : ‖X₀‖ ≤ 1) (N₁ : ‖X₁‖ ≤ 1) :
  ‖x₀ * (y₀ + y₁) + x₁ * (y₀ - y₁) - (X₀ * (Y₀ + Y₁) + X₁ * (Y₀ - Y₁))‖ ≤ 2 * √2 * (d + d')
```

Hypotheses:

- `hx₀ : ‖x₀ - X₀‖ ≤ d`
- `hx₁ : ‖x₁ - X₁‖ ≤ d`
- `hy₀ : ‖y₀ - Y₀‖ ≤ d'`
- `hy₁ : ‖y₁ - Y₁‖ ≤ d'`
- `n₀ : ‖y₀‖ ≤ 1`
- `n₁ : ‖y₁‖ ≤ 1`
- `N₀ : ‖X₀‖ ≤ 1`
- `N₁ : ‖X₁‖ ≤ 1`

### `PhyslibColdAtoms.Scattering.neg_le_chsh_bias`

```lean
theorem PhyslibColdAtoms.Scattering.neg_le_chsh_bias {x₀ x₁ y₀ y₁ b b' : ℝ} (hx₀ : |x₀| ≤ b)
  (hx₁ : |x₁| ≤ b) (hy₀ : |y₀| ≤ b') (hy₁ : |y₁| ≤ b') :
  -(b ^ 2 + b' ^ 2) ≤ x₀ * (y₀ + y₁) + x₁ * (y₀ - y₁)
```

Hypotheses:

- `hx₀ : |x₀| ≤ b`
- `hx₁ : |x₁| ≤ b`
- `hy₀ : |y₀| ≤ b'`
- `hy₁ : |y₁| ≤ b'`

### `PhyslibColdAtoms.Scattering.chsh_ph`

The CHSH sum of a fringe at the best phases.

```lean
theorem PhyslibColdAtoms.Scattering.chsh_ph (Z : ℂ) (α : ℝ) :
  PhyslibQuantumMechanics.Bell.bellS
      (fun φA φB => -(2 * (PhyslibQuantumMechanics.Bragg.ph (φA + φB) * Z).re)) α (α + Real.pi / 2)
      (3 * Real.pi / 4) (5 * Real.pi / 4) =
    2 * √2 * (2 * (PhyslibQuantumMechanics.Bragg.ph α * Z).re)
```

### `PhyslibColdAtoms.Scattering.im_cost`

The part of the coherence that a phase turns away costs at most a share of what is missing already.

```lean
theorem PhyslibColdAtoms.Scattering.im_cost {g : ℂ} {N θ κ : ℝ} (hκ : 0 < κ) (hg : 2 * ‖g‖ ≤ N) :
  2 * (|θ| * |g.im|) ≤ κ * (N - 2 * g.re) + θ ^ 2 * N / (2 * κ)
```

Hypotheses:

- `hκ : 0 < κ`
- `hg : 2 * ‖g‖ ≤ N`

### `PhyslibColdAtoms.Scattering.pulsePrice`

**What the real pulses cost in `S`**: the difference `g` of the turns of the two splitting pulses, the bounds `b`, `b'`
for their biases, and `a`, `a'` for the amplitudes that the two mirror pulses miss. For two atoms with opposite detunings and splitting pulses of the
same shape `g = 0`.

```lean
def PhyslibColdAtoms.Scattering.pulsePrice (κ g b b' a a' : ℝ) : ℝ
```

Definition:

```lean
noncomputable def pulsePrice (κ g b b' a a' : ℝ) : ℝ :=
  Real.sqrt 2 * (1 + 1 / κ) * g ^ 2 + 33 / 2 * (a ^ 2 + a' ^ 2) + 13 / 2 * (b ^ 2 + b' ^ 2)
```

### `PhyslibColdAtoms.Scattering.pulsePrice_nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.pulsePrice_nonneg {κ : ℝ} (hκ : 0 < κ) (g b b' a a' : ℝ) :
  0 ≤ PhyslibColdAtoms.Scattering.pulsePrice κ g b b' a a'
```

Hypotheses:

- `hκ : 0 < κ`

### `PhyslibColdAtoms.Scattering.price_single`

The numbers for one atom.

```lean
theorem PhyslibColdAtoms.Scattering.price_single {ζ β b a' : ℝ} (h0 : 0 ≤ ζ) (h1 : ζ ≤ a') (h2 : 0 ≤ β)
  (h3 : β ≤ b) :
  2 * √2 * (2 * ζ ^ 2 + 2 * β * ζ) + (β + 2 * ζ) ^ 2 + √2 * β ^ 2 ≤ 33 / 2 * a' ^ 2 + 13 / 2 * b ^ 2
```

Hypotheses:

- `h0 : 0 ≤ ζ`
- `h1 : ζ ≤ a'`
- `h2 : 0 ≤ β`
- `h3 : β ≤ b`

### `PhyslibColdAtoms.Scattering.splitters_ge`

The splitting pulses alone.

```lean
theorem PhyslibColdAtoms.Scattering.splitters_ge {S S' : PhyslibQuantumMechanics.Bragg.PulseShape}
  (hS : S.duration = S'.duration) {κ N : ℝ} (hκ : 0 < κ) (a b : ℝ) {g : ℂ} (ng : 2 * ‖g‖ ≤ N) :
  (1 + κ) * (2 * g.re) - κ * N -
      ((S.bias a ^ 2 + S'.bias b ^ 2) / 2 + (|a + b| * S.duration + S.mismatch S') ^ 2 / 2 +
          (|a + b| * S.duration + S.mismatch S') ^ 2 / (2 * κ)) *
        N ≤
    2 * ((starRingEnd ℂ) (S.turn a * S'.turn b) * g).re
```

Hypotheses:

- `hS : S.duration = S'.duration`
- `hκ : 0 < κ`
- `ng : 2 * ‖g‖ ≤ N`

### `PhyslibColdAtoms.Scattering.mirrors_ge`

The mirrors: the coherent part of the CHSH sum.

```lean
theorem PhyslibColdAtoms.Scattering.mirrors_ge {x₀ x₁ y₀ y₁ zA zB eA eB c : ℂ} {d d' N α α₁ f₀ f₁ : ℝ}
  (hα : α₁ = α + Real.pi / 2) (hf₀ : f₀ = 3 * Real.pi / 4) (hf₁ : f₁ = 5 * Real.pi / 4)
  (hx₀ : ‖x₀ - Complex.I * PhyslibQuantumMechanics.Bragg.ph α * (starRingEnd ℂ) zA * eA‖ ≤ d)
  (hx₁ : ‖x₁ - Complex.I * PhyslibQuantumMechanics.Bragg.ph α₁ * (starRingEnd ℂ) zA * eA‖ ≤ d)
  (hy₀ : ‖y₀ - Complex.I * PhyslibQuantumMechanics.Bragg.ph f₀ * (starRingEnd ℂ) zB * eB‖ ≤ d')
  (hy₁ : ‖y₁ - Complex.I * PhyslibQuantumMechanics.Bragg.ph f₁ * (starRingEnd ℂ) zB * eB‖ ≤ d')
  (n₀ : ‖y₀‖ ≤ 1) (n₁ : ‖y₁‖ ≤ 1) (hz : ‖zA‖ ≤ 1) (hA : ‖eA‖ = 1) (hc : 2 * ‖c‖ ≤ N) :
  2 * √2 *
        (2 *
          ((starRingEnd ℂ) (zA * zB) * (PhyslibQuantumMechanics.Bragg.ph α * (eA * eB * c))).re) -
      2 * √2 * (d + d') * N ≤
    2 * (x₀ * y₀ * c).re + 2 * (x₀ * y₁ * c).re + 2 * (x₁ * y₀ * c).re - 2 * (x₁ * y₁ * c).re
```

Hypotheses:

- `hα : α₁ = α + Real.pi / 2`
- `hf₀ : f₀ = 3 * Real.pi / 4`
- `hf₁ : f₁ = 5 * Real.pi / 4`
- `hx₀ : ‖x₀ - Complex.I * PhyslibQuantumMechanics.Bragg.ph α * (starRingEnd ℂ) zA * eA‖ ≤ d`
- `hx₁ : ‖x₁ - Complex.I * PhyslibQuantumMechanics.Bragg.ph α₁ * (starRingEnd ℂ) zA * eA‖ ≤ d`
- `hy₀ : ‖y₀ - Complex.I * PhyslibQuantumMechanics.Bragg.ph f₀ * (starRingEnd ℂ) zB * eB‖ ≤ d'`
- `hy₁ : ‖y₁ - Complex.I * PhyslibQuantumMechanics.Bragg.ph f₁ * (starRingEnd ℂ) zB * eB‖ ≤ d'`
- `n₀ : ‖y₀‖ ≤ 1`
- `n₁ : ‖y₁‖ ≤ 1`
- `hz : ‖zA‖ ≤ 1`
- `hA : ‖eA‖ = 1`
- `hc : 2 * ‖c‖ ≤ N`

### `PhyslibColdAtoms.Scattering.chsh_point_ge`

**One momentum of the atoms**: the CHSH sum with real pulses. The branches have the amplitudes `u`, `w`, with
`N = |u|² + |w|²`, and `e` is the phase of the way through the mirrors. The splitting pulses `S` and `S'` may have different shapes and any
areas.

```lean
theorem PhyslibColdAtoms.Scattering.chsh_point_ge {S S' : PhyslibQuantumMechanics.Bragg.PulseShape}
  (hS : S.duration = S'.duration) {ΔA ΔB a' b' κ : ℝ} (hκ : 0 < κ)
  {TA TB : Matrix (Fin 2) (Fin 2) ℂ} (hTB : TB ∈ Matrix.unitaryGroup (Fin 2) ℂ) {ζA ζB : ℝ}
  {eA eB : ℂ} (mA : PhyslibColdAtoms.Scattering.IsMirror TA ζA eA)
  (mB : PhyslibColdAtoms.Scattering.IsMirror TB ζB eB) (nA : ‖eA‖ = 1) (nB : ‖eB‖ = 1)
  (zA : ζA ≤ a') (zB : ζB ≤ b') (u w : ℂ) (α : ℝ) :
  2 * √2 *
        ((1 + κ) *
            (2 * (PhyslibQuantumMechanics.Bragg.ph α * (eA * eB * ((starRingEnd ℂ) u * w))).re) -
          κ * (‖u‖ ^ 2 + ‖w‖ ^ 2)) -
      PhyslibColdAtoms.Scattering.pulsePrice κ (|ΔA + ΔB| * S.duration + S.mismatch S')
          (PhyslibColdAtoms.Scattering.splitBias S ΔA) (PhyslibColdAtoms.Scattering.splitBias S' ΔB)
          a' b' *
        (‖u‖ ^ 2 + ‖w‖ ^ 2) ≤
    PhyslibQuantumMechanics.Bell.bellS
      (fun φA φB =>
        PhyslibColdAtoms.Scattering.pulseBias
                (PhyslibColdAtoms.Scattering.wholePulse S ΔA φA * TA) *
              PhyslibColdAtoms.Scattering.pulseBias
                (PhyslibColdAtoms.Scattering.wholePulse S' ΔB φB * TB) *
            (‖u‖ ^ 2 + ‖w‖ ^ 2) +
          2 *
            (PhyslibColdAtoms.Scattering.pulseTurn
                    (PhyslibColdAtoms.Scattering.wholePulse S ΔA φA * TA) *
                  PhyslibColdAtoms.Scattering.pulseTurn
                    (PhyslibColdAtoms.Scattering.wholePulse S' ΔB φB * TB) *
                ((starRingEnd ℂ) u * w)).re)
      α (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4)
```

Hypotheses:

- `hS : S.duration = S'.duration`
- `hκ : 0 < κ`
- `hTB : TB ∈ Matrix.unitaryGroup (Fin 2) ℂ`
- `mA : PhyslibColdAtoms.Scattering.IsMirror TA ζA eA`
- `mB : PhyslibColdAtoms.Scattering.IsMirror TB ζB eB`
- `nA : ‖eA‖ = 1`
- `nB : ‖eB‖ = 1`
- `zA : ζA ≤ a'`
- `zB : ζB ≤ b'`

## C. All momenta together

### `PhyslibColdAtoms.Scattering.labelPulseCorr`

The correlation of pairs with a label `P` that nobody records, for pulses that depend on the label too.

```lean
def PhyslibColdAtoms.Scattering.labelPulseCorr.{u_1, u_2} {Λ : Type u_1} {X : Type u_2}
  [MeasurableSpace Λ] [MeasurableSpace X] (ρ : MeasureTheory.Measure Λ)
  (ν : MeasureTheory.Measure X) (U V : Λ → X → Matrix (Fin 2) (Fin 2) ℂ) (u w : Λ → X → ℂ) : ℝ
```

Definition:

```lean
noncomputable def labelPulseCorr (ρ : Measure Λ) (ν : Measure X) (U V : Λ → X → Matrix (Fin 2) (Fin 2) ℂ) (u w : Λ → X → ℂ) : ℝ :=
  (∫ P, branchWeight ν (u P) (w P) * packetCorr ν (U P) (V P) (u P) (w P) ∂ρ) / ∫ P, branchWeight ν (u P) (w P) ∂ρ
```

### `PhyslibColdAtoms.Scattering.labelPulseCorr_const`

For pulses that don't depend on the label it is `labelCorr`.

```lean
theorem PhyslibColdAtoms.Scattering.labelPulseCorr_const.{u_1, u_2} {Λ : Type u_1} {X : Type u_2}
  [MeasurableSpace Λ] [MeasurableSpace X] {ρ : MeasureTheory.Measure Λ}
  {ν : MeasureTheory.Measure X} (U V : X → Matrix (Fin 2) (Fin 2) ℂ) (u w : Λ → X → ℂ) :
  PhyslibColdAtoms.Scattering.labelPulseCorr ρ ν (fun x => U) (fun x => V) u w =
    PhyslibColdAtoms.Scattering.labelCorr ρ ν U V u w
```

### `PhyslibColdAtoms.Scattering.pointCorr`

The correlation of one offset times its weight.

```lean
def PhyslibColdAtoms.Scattering.pointCorr (U V : Matrix (Fin 2) (Fin 2) ℂ) (u w : ℂ) : ℝ
```

Definition:

```lean
noncomputable def pointCorr (U V : Matrix (Fin 2) (Fin 2) ℂ) (u w : ℂ) : ℝ :=
  pulseBias U * pulseBias V * (‖u‖ ^ 2 + ‖w‖ ^ 2) + 2 * (pulseTurn U * pulseTurn V * (conj u * w)).re
```

### `PhyslibColdAtoms.Scattering.abs_pointCorr_le`

```lean
theorem PhyslibColdAtoms.Scattering.abs_pointCorr_le {U V : Matrix (Fin 2) (Fin 2) ℂ}
  (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin 2) ℂ) (u w : ℂ) :
  |PhyslibColdAtoms.Scattering.pointCorr U V u w| ≤ 2 * (‖u‖ ^ 2 + ‖w‖ ^ 2)
```

Hypotheses:

- `hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ`
- `hV : V ∈ Matrix.unitaryGroup (Fin 2) ℂ`

### `PhyslibColdAtoms.Scattering.integrable_pointCorr`

```lean
theorem PhyslibColdAtoms.Scattering.integrable_pointCorr.{u_2} {X : Type u_2} [MeasurableSpace X]
  {ν : MeasureTheory.Measure X} {U V : X → Matrix (Fin 2) (Fin 2) ℂ} {u w : X → ℂ}
  (hU : ∀ (x : X), U x ∈ Matrix.unitaryGroup (Fin 2) ℂ)
  (hV : ∀ (x : X), V x ∈ Matrix.unitaryGroup (Fin 2) ℂ)
  (mU : ∀ (i j : Fin 2), MeasureTheory.AEStronglyMeasurable (fun x => U x i j) ν)
  (mV : ∀ (i j : Fin 2), MeasureTheory.AEStronglyMeasurable (fun x => V x i j) ν)
  (hu : MeasureTheory.MemLp u 2 ν) (hw : MeasureTheory.MemLp w 2 ν) :
  MeasureTheory.Integrable (fun x => PhyslibColdAtoms.Scattering.pointCorr (U x) (V x) (u x) (w x))
    ν
```

Hypotheses:

- `hU : ∀ (x : X), U x ∈ Matrix.unitaryGroup (Fin 2) ℂ`
- `hV : ∀ (x : X), V x ∈ Matrix.unitaryGroup (Fin 2) ℂ`
- `mU : ∀ (i j : Fin 2), MeasureTheory.AEStronglyMeasurable (fun x => U x i j) ν`
- `mV : ∀ (i j : Fin 2), MeasureTheory.AEStronglyMeasurable (fun x => V x i j) ν`
- `hu : MeasureTheory.MemLp u 2 ν`
- `hw : MeasureTheory.MemLp w 2 ν`

### `PhyslibColdAtoms.Scattering.weight_mul_packetCorr`

```lean
theorem PhyslibColdAtoms.Scattering.weight_mul_packetCorr.{u_2} {X : Type u_2} [MeasurableSpace X]
  {ν : MeasureTheory.Measure X} {U V : X → Matrix (Fin 2) (Fin 2) ℂ} {u w : X → ℂ}
  (hU : ∀ (x : X), U x ∈ Matrix.unitaryGroup (Fin 2) ℂ)
  (hV : ∀ (x : X), V x ∈ Matrix.unitaryGroup (Fin 2) ℂ)
  (mU : ∀ (i j : Fin 2), MeasureTheory.AEStronglyMeasurable (fun x => U x i j) ν)
  (mV : ∀ (i j : Fin 2), MeasureTheory.AEStronglyMeasurable (fun x => V x i j) ν)
  (hu : MeasureTheory.MemLp u 2 ν) (hw : MeasureTheory.MemLp w 2 ν) :
  PhyslibColdAtoms.Scattering.branchWeight ν u w *
      PhyslibColdAtoms.Scattering.packetCorr ν U V u w =
    ∫ (x : X), PhyslibColdAtoms.Scattering.pointCorr (U x) (V x) (u x) (w x) ∂ν
```

Hypotheses:

- `hU : ∀ (x : X), U x ∈ Matrix.unitaryGroup (Fin 2) ℂ`
- `hV : ∀ (x : X), V x ∈ Matrix.unitaryGroup (Fin 2) ℂ`
- `mU : ∀ (i j : Fin 2), MeasureTheory.AEStronglyMeasurable (fun x => U x i j) ν`
- `mV : ∀ (i j : Fin 2), MeasureTheory.AEStronglyMeasurable (fun x => V x i j) ν`
- `hu : MeasureTheory.MemLp u 2 ν`
- `hw : MeasureTheory.MemLp w 2 ν`

### `PhyslibColdAtoms.Scattering.label_chsh_ge`

**From one momentum to all of them.** If the CHSH sum of each momentum is at least that of the overlap `o` minus the price
`q`, then so is `S`, with the mean of the price over the pairs.

```lean
theorem PhyslibColdAtoms.Scattering.label_chsh_ge.{u_1, u_2} {Λ : Type u_1} {X : Type u_2}
  [MeasurableSpace Λ] [MeasurableSpace X] {ρ : MeasureTheory.Measure Λ}
  {ν : MeasureTheory.Measure X} {U V : ℝ → Λ → X → Matrix (Fin 2) (Fin 2) ℂ} {u w : Λ → X → ℂ}
  (hU : ∀ (φ : ℝ) (P : Λ) (x : X), U φ P x ∈ Matrix.unitaryGroup (Fin 2) ℂ)
  (hV : ∀ (φ : ℝ) (P : Λ) (x : X), V φ P x ∈ Matrix.unitaryGroup (Fin 2) ℂ)
  (mU :
    ∀ (φ : ℝ) (P : Λ) (i j : Fin 2), MeasureTheory.AEStronglyMeasurable (fun x => U φ P x i j) ν)
  (mV :
    ∀ (φ : ℝ) (P : Λ) (i j : Fin 2), MeasureTheory.AEStronglyMeasurable (fun x => V φ P x i j) ν)
  (hu : ∀ (P : Λ), MeasureTheory.MemLp (u P) 2 ν) (hw : ∀ (P : Λ), MeasureTheory.MemLp (w P) 2 ν)
  (hJ :
    ∀ (φA φB : ℝ),
      MeasureTheory.Integrable
        (fun P =>
          ∫ (x : X), PhyslibColdAtoms.Scattering.pointCorr (U φA P x) (V φB P x) (u P x) (w P x) ∂ν)
        ρ)
  {o : Λ → X → ℂ} (io : ∀ (P : Λ), MeasureTheory.Integrable (o P) ν)
  (iO : MeasureTheory.Integrable (fun P => ∫ (x : X), o P x ∂ν) ρ)
  (iW :
    MeasureTheory.Integrable (fun P => PhyslibColdAtoms.Scattering.branchWeight ν (u P) (w P)) ρ)
  {q : Λ → ℝ}
  (iq :
    MeasureTheory.Integrable (fun P => q P * PhyslibColdAtoms.Scattering.branchWeight ν (u P) (w P))
      ρ)
  {κ : ℝ} {z : ℂ} {a₀ a₁ b₀ b₁ : ℝ}
  (point :
    ∀ (P : Λ),
      ∀ᵐ (x : X) ∂ν,
        2 * √2 * ((1 + κ) * (2 * (z * o P x).re) - κ * (‖u P x‖ ^ 2 + ‖w P x‖ ^ 2)) -
            q P * (‖u P x‖ ^ 2 + ‖w P x‖ ^ 2) ≤
          PhyslibQuantumMechanics.Bell.bellS
            (fun φA φB =>
              PhyslibColdAtoms.Scattering.pointCorr (U φA P x) (V φB P x) (u P x) (w P x))
            a₀ a₁ b₀ b₁)
  (h0 : 0 < ∫ (P : Λ), PhyslibColdAtoms.Scattering.branchWeight ν (u P) (w P) ∂ρ) :
  2 * √2 *
        ((1 + κ) *
            (2 * (z * ∫ (P : Λ), ∫ (x : X), o P x ∂ν ∂ρ).re /
              ∫ (P : Λ), PhyslibColdAtoms.Scattering.branchWeight ν (u P) (w P) ∂ρ) -
          κ) -
      (∫ (P : Λ), q P * PhyslibColdAtoms.Scattering.branchWeight ν (u P) (w P) ∂ρ) /
        ∫ (P : Λ), PhyslibColdAtoms.Scattering.branchWeight ν (u P) (w P) ∂ρ ≤
    PhyslibQuantumMechanics.Bell.bellS
      (fun φA φB => PhyslibColdAtoms.Scattering.labelPulseCorr ρ ν (U φA) (V φB) u w) a₀ a₁ b₀ b₁
```

Hypotheses:

- `hU : ∀ (φ : ℝ) (P : Λ) (x : X), U φ P x ∈ Matrix.unitaryGroup (Fin 2) ℂ`
- `hV : ∀ (φ : ℝ) (P : Λ) (x : X), V φ P x ∈ Matrix.unitaryGroup (Fin 2) ℂ`
- `mU : ∀ (φ : ℝ) (P : Λ) (i j : Fin 2), MeasureTheory.AEStronglyMeasurable (fun x => U φ P x i j) ν`
- `mV : ∀ (φ : ℝ) (P : Λ) (i j : Fin 2), MeasureTheory.AEStronglyMeasurable (fun x => V φ P x i j) ν`
- `hu : ∀ (P : Λ), MeasureTheory.MemLp (u P) 2 ν`
- `hw : ∀ (P : Λ), MeasureTheory.MemLp (w P) 2 ν`
- `hJ : ∀ (φA φB : ℝ), MeasureTheory.Integrable (fun P => ∫ (x : X), PhyslibColdAtoms.Scattering.pointCorr (U φA P x) (V φB P x) (u P x) (w P x) ∂ν) ρ`
- `io : ∀ (P : Λ), MeasureTheory.Integrable (o P) ν`
- `iO : MeasureTheory.Integrable (fun P => ∫ (x : X), o P x ∂ν) ρ`
- `iW : MeasureTheory.Integrable (fun P => PhyslibColdAtoms.Scattering.branchWeight ν (u P) (w P)) ρ`
- `iq : MeasureTheory.Integrable (fun P => q P * PhyslibColdAtoms.Scattering.branchWeight ν (u P) (w P)) ρ`
- `point : ∀ (P : Λ), ∀ᵐ (x : X) ∂ν, 2 * √2 * ((1 + κ) * (2 * (z * o P x).re) - κ * (‖u P x‖ ^ 2 + ‖w P x‖ ^ 2)) - q P * (‖u P x‖ ^ 2 + ‖w P x‖ ^ 2) ≤ PhyslibQuantumMechanics.Bell.bellS (fun φA φB => PhyslibColdAtoms.Scattering.pointCorr (U φA P x) (V φB P x) (u P x) (w P x)) a₀ a₁ b₀ b₁`
- `h0 : 0 < ∫ (P : Λ), PhyslibColdAtoms.Scattering.branchWeight ν (u P) (w P) ∂ρ`

### `PhyslibColdAtoms.Scattering.tendsto_bounded_mul`

A bounded factor that is continuous in the label keeps a family of waves continuous in the mean square.

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_bounded_mul.{u_2, u_3} {X : Type u_2} [MeasurableSpace X]
  {ν : MeasureTheory.Measure X} {Λ : Type u_3} [TopologicalSpace Λ] [FirstCountableTopology Λ]
  {k f : Λ → X → ℂ} (hk : ∀ (P : Λ) (x : X), ‖k P x‖ ≤ 1)
  (mk : ∀ (P : Λ), MeasureTheory.AEStronglyMeasurable (k P) ν)
  (ck : ∀ (x : X), Continuous fun P => k P x) (hf : ∀ (P : Λ), MeasureTheory.MemLp (f P) 2 ν)
  (tf :
    ∀ (P₀ : Λ), Filter.Tendsto (fun P => ∫ (x : X), ‖f P x - f P₀ x‖ ^ 2 ∂ν) (nhds P₀) (nhds 0)) :
  (∀ (P : Λ), MeasureTheory.MemLp (fun x => k P x * f P x) 2 ν) ∧
    ∀ (P₀ : Λ),
      Filter.Tendsto (fun P => ∫ (x : X), ‖k P x * f P x - k P₀ x * f P₀ x‖ ^ 2 ∂ν) (nhds P₀)
        (nhds 0)
```

Hypotheses:

- `[FirstCountableTopology Λ]`
- `hk : ∀ (P : Λ) (x : X), ‖k P x‖ ≤ 1`
- `mk : ∀ (P : Λ), MeasureTheory.AEStronglyMeasurable (k P) ν`
- `ck : ∀ (x : X), Continuous fun P => k P x`
- `hf : ∀ (P : Λ), MeasureTheory.MemLp (f P) 2 ν`
- `tf : ∀ (P₀ : Λ), Filter.Tendsto (fun P => ∫ (x : X), ‖f P x - f P₀ x‖ ^ 2 ∂ν) (nhds P₀) (nhds 0)`

### `PhyslibColdAtoms.Scattering.continuous_pointCorr`

The correlations of all offsets change continuously with the pulses and, in the mean square, with the branches.

```lean
theorem PhyslibColdAtoms.Scattering.continuous_pointCorr.{u_2, u_3} {X : Type u_2} [MeasurableSpace X]
  {ν : MeasureTheory.Measure X} {Λ : Type u_3} [TopologicalSpace Λ] [FirstCountableTopology Λ]
  {U V : Λ → X → Matrix (Fin 2) (Fin 2) ℂ}
  (hU : ∀ (P : Λ) (x : X), U P x ∈ Matrix.unitaryGroup (Fin 2) ℂ)
  (hV : ∀ (P : Λ) (x : X), V P x ∈ Matrix.unitaryGroup (Fin 2) ℂ)
  (mU : ∀ (P : Λ) (i j : Fin 2), MeasureTheory.AEStronglyMeasurable (fun x => U P x i j) ν)
  (mV : ∀ (P : Λ) (i j : Fin 2), MeasureTheory.AEStronglyMeasurable (fun x => V P x i j) ν)
  (cU : ∀ (x : X) (i j : Fin 2), Continuous fun P => U P x i j)
  (cV : ∀ (x : X) (i j : Fin 2), Continuous fun P => V P x i j) {u w : Λ → X → ℂ}
  (hu : ∀ (P : Λ), MeasureTheory.MemLp (u P) 2 ν) (hw : ∀ (P : Λ), MeasureTheory.MemLp (w P) 2 ν)
  (tu : ∀ (P₀ : Λ), Filter.Tendsto (fun P => ∫ (x : X), ‖u P x - u P₀ x‖ ^ 2 ∂ν) (nhds P₀) (nhds 0))
  (tw :
    ∀ (P₀ : Λ), Filter.Tendsto (fun P => ∫ (x : X), ‖w P x - w P₀ x‖ ^ 2 ∂ν) (nhds P₀) (nhds 0)) :
  Continuous fun P =>
    ∫ (x : X), PhyslibColdAtoms.Scattering.pointCorr (U P x) (V P x) (u P x) (w P x) ∂ν
```

Hypotheses:

- `[FirstCountableTopology Λ]`
- `hU : ∀ (P : Λ) (x : X), U P x ∈ Matrix.unitaryGroup (Fin 2) ℂ`
- `hV : ∀ (P : Λ) (x : X), V P x ∈ Matrix.unitaryGroup (Fin 2) ℂ`
- `mU : ∀ (P : Λ) (i j : Fin 2), MeasureTheory.AEStronglyMeasurable (fun x => U P x i j) ν`
- `mV : ∀ (P : Λ) (i j : Fin 2), MeasureTheory.AEStronglyMeasurable (fun x => V P x i j) ν`
- `cU : ∀ (x : X) (i j : Fin 2), Continuous fun P => U P x i j`
- `cV : ∀ (x : X) (i j : Fin 2), Continuous fun P => V P x i j`
- `hu : ∀ (P : Λ), MeasureTheory.MemLp (u P) 2 ν`
- `hw : ∀ (P : Λ), MeasureTheory.MemLp (w P) 2 ν`
- `tu : ∀ (P₀ : Λ), Filter.Tendsto (fun P => ∫ (x : X), ‖u P x - u P₀ x‖ ^ 2 ∂ν) (nhds P₀) (nhds 0)`
- `tw : ∀ (P₀ : Λ), Filter.Tendsto (fun P => ∫ (x : X), ‖w P x - w P₀ x‖ ^ 2 ∂ν) (nhds P₀) (nhds 0)`
