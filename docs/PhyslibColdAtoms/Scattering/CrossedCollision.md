# The Bell test on a collision with every pair that the detectors see

Module `PhyslibColdAtoms.Scattering.CrossedCollision`, source [`PhyslibColdAtoms/Scattering/CrossedCollision.lean`](../../../PhyslibColdAtoms/Scattering/CrossedCollision.lean).

## Overview

The first atom is found near `p` or `p'`, the second near `-p` or `-p'`. All four combinations count. For a crossed one the total momentum
is off by the momentum `q = p' - p` of the laser, and the relative momentum lies between `p` and `p'`, inside the sphere. The total
momentum is found in a window `W`.

## Key results

* `atomWave`, `atomWave_eq` : the wave of a pair in the momenta of the two atoms.
* `windowCHSH` : `S` from the four outcomes, for all pairs with a total momentum in `W`, with splitting pulses that may come late. The lasers are any
  `PulseSequence`, so each path of an atom may see the strength of the beams where it is.
* `windowTotal_eq`, `driftCHSH_gt` : the lasers don't change the number of pairs, so **lasers that drift from trial to trial give the mean of `S`**.
* `label_four_ge` : from one momentum of the atoms to all of them.
* `LongTail.window_chsh_ge` : the bound at each time after the collision.
* `LongTail.eventually_window_chsh` : **the bound long after the collision**.

## Hypotheses

The pulses of `LaserBeams` and one pair in each trial. The time of flight after the mirror pulse differs from the one before it by a fixed `T₁` for the
first atom and `T₂` for the second. A laser couples each momentum of an atom to one other momentum. An atom outside all the selected momenta gives no click, and the pair is not counted.

## A. Sums over the label and the offset

### `PhyslibColdAtoms.Scattering.HasSum₂`

The sum of `f P x` over the label `P` and the offset `x` is finite.

```lean
structure PhyslibColdAtoms.Scattering.HasSum₂.{u_1, u_2} {Λ : Type u_1} {X : Type u_2} [MeasurableSpace Λ]
  [MeasurableSpace X] (ρ : MeasureTheory.Measure Λ) (ν : MeasureTheory.Measure X) (f : Λ → X → ℝ) :
  Prop
```

Definition:

```lean
structure HasSum₂ (ρ : Measure Λ) (ν : Measure X) (f : Λ → X → ℝ) : Prop where
  slice : ∀ P, Integrable (f P) ν
  all : Integrable (fun P => ∫ x, f P x ∂ν) ρ
```

### `PhyslibColdAtoms.Scattering.sum₂`

The sum of `f P x` over the label `P` and the offset `x`.

```lean
def PhyslibColdAtoms.Scattering.sum₂.{u_1, u_2} {Λ : Type u_1} {X : Type u_2} [MeasurableSpace Λ]
  [MeasurableSpace X] (ρ : MeasureTheory.Measure Λ) (ν : MeasureTheory.Measure X) (f : Λ → X → ℝ) :
  ℝ
```

Definition:

```lean
noncomputable def sum₂ (ρ : Measure Λ) (ν : Measure X) (f : Λ → X → ℝ) : ℝ := ∫ P, ∫ x, f P x ∂ν ∂ρ
```

### `PhyslibColdAtoms.Scattering.HasSum₂.sum`

```lean
theorem PhyslibColdAtoms.Scattering.HasSum₂.sum.{u_1, u_2, u_3} {Λ : Type u_1} {X : Type u_2}
  [MeasurableSpace Λ] [MeasurableSpace X] {ρ : MeasureTheory.Measure Λ}
  {ν : MeasureTheory.Measure X} {ι : Type u_3} (s : Finset ι) {F : ι → Λ → X → ℝ}
  (h : ∀ (i : ι), PhyslibColdAtoms.Scattering.HasSum₂ ρ ν (F i)) :
  PhyslibColdAtoms.Scattering.HasSum₂ ρ ν fun P x => ∑ i ∈ s, F i P x
```

Hypotheses:

- `h : ∀ (i : ι), PhyslibColdAtoms.Scattering.HasSum₂ ρ ν (F i)`

### `PhyslibColdAtoms.Scattering.HasSum₂.add`

```lean
theorem PhyslibColdAtoms.Scattering.HasSum₂.add.{u_1, u_2} {Λ : Type u_1} {X : Type u_2} [MeasurableSpace Λ]
  [MeasurableSpace X] {ρ : MeasureTheory.Measure Λ} {ν : MeasureTheory.Measure X} {f g : Λ → X → ℝ}
  (hf : PhyslibColdAtoms.Scattering.HasSum₂ ρ ν f)
  (hg : PhyslibColdAtoms.Scattering.HasSum₂ ρ ν g) :
  (PhyslibColdAtoms.Scattering.HasSum₂ ρ ν fun P x => f P x + g P x) ∧
    (PhyslibColdAtoms.Scattering.sum₂ ρ ν fun P x => f P x + g P x) =
      PhyslibColdAtoms.Scattering.sum₂ ρ ν f + PhyslibColdAtoms.Scattering.sum₂ ρ ν g
```

Hypotheses:

- `hf : PhyslibColdAtoms.Scattering.HasSum₂ ρ ν f`
- `hg : PhyslibColdAtoms.Scattering.HasSum₂ ρ ν g`

### `PhyslibColdAtoms.Scattering.HasSum₂.const_mul`

```lean
theorem PhyslibColdAtoms.Scattering.HasSum₂.const_mul.{u_1, u_2} {Λ : Type u_1} {X : Type u_2}
  [MeasurableSpace Λ] [MeasurableSpace X] {ρ : MeasureTheory.Measure Λ}
  {ν : MeasureTheory.Measure X} {f : Λ → X → ℝ} (hf : PhyslibColdAtoms.Scattering.HasSum₂ ρ ν f)
  (c : ℝ) :
  (PhyslibColdAtoms.Scattering.HasSum₂ ρ ν fun P x => c * f P x) ∧
    (PhyslibColdAtoms.Scattering.sum₂ ρ ν fun P x => c * f P x) =
      c * PhyslibColdAtoms.Scattering.sum₂ ρ ν f
```

Hypotheses:

- `hf : PhyslibColdAtoms.Scattering.HasSum₂ ρ ν f`

### `PhyslibColdAtoms.Scattering.sum₂_mono`

```lean
theorem PhyslibColdAtoms.Scattering.sum₂_mono.{u_1, u_2} {Λ : Type u_1} {X : Type u_2} [MeasurableSpace Λ]
  [MeasurableSpace X] {ρ : MeasureTheory.Measure Λ} {ν : MeasureTheory.Measure X} {f g : Λ → X → ℝ}
  (hf : PhyslibColdAtoms.Scattering.HasSum₂ ρ ν f) (hg : PhyslibColdAtoms.Scattering.HasSum₂ ρ ν g)
  (h : ∀ᵐ (P : Λ) ∂ρ, ∀ᵐ (x : X) ∂ν, f P x ≤ g P x) :
  PhyslibColdAtoms.Scattering.sum₂ ρ ν f ≤ PhyslibColdAtoms.Scattering.sum₂ ρ ν g
```

Hypotheses:

- `hf : PhyslibColdAtoms.Scattering.HasSum₂ ρ ν f`
- `hg : PhyslibColdAtoms.Scattering.HasSum₂ ρ ν g`
- `h : ∀ᵐ (P : Λ) ∂ρ, ∀ᵐ (x : X) ∂ν, f P x ≤ g P x`

### `PhyslibColdAtoms.Scattering.dilute`

The numbers of `label_four_ge`: crossed pairs also dilute the others.

```lean
theorem PhyslibColdAtoms.Scattering.dilute {T A D E Q C : ℝ} (hD : 0 < D) (hE : 0 ≤ E) (hQ : 0 ≤ Q)
  (hC : 0 ≤ C) {r : ℝ} (hr : 0 ≤ r) (hA : A ≤ r) (h : A * D - Q - C * E ≤ T) :
  A - Q / D - (C + r) * (E / D) ≤ T / (D + E)
```

Hypotheses:

- `hD : 0 < D`
- `hE : 0 ≤ E`
- `hQ : 0 ≤ Q`
- `hC : 0 ≤ C`
- `hr : 0 ≤ r`
- `hA : A ≤ r`
- `h : A * D - Q - C * E ≤ T`

### `PhyslibColdAtoms.Scattering.label_four_ge`

**From one momentum to all of them**, with crossed pairs. `N` counts the Bell pairs, `N'` the crossed ones, `c` is the correlation
of one momentum, and `Q` the price of the pulses.

```lean
theorem PhyslibColdAtoms.Scattering.label_four_ge.{u_1, u_2} {Λ : Type u_1} {X : Type u_2}
  [MeasurableSpace Λ] [MeasurableSpace X] {ρ : MeasureTheory.Measure Λ}
  {ν : MeasureTheory.Measure X} {g : Λ → X → ℝ} {c : ℝ → ℝ → Λ → X → ℝ} {N N' Q : Λ → X → ℝ}
  (hc : ∀ (φ φ' : ℝ), PhyslibColdAtoms.Scattering.HasSum₂ ρ ν (c φ φ'))
  (hg : PhyslibColdAtoms.Scattering.HasSum₂ ρ ν g) (hN : PhyslibColdAtoms.Scattering.HasSum₂ ρ ν N)
  (hN' : PhyslibColdAtoms.Scattering.HasSum₂ ρ ν N')
  (hQ : PhyslibColdAtoms.Scattering.HasSum₂ ρ ν Q) {C κ a₀ a₁ b₀ b₁ : ℝ} (hC : 0 ≤ C)
  (point :
    ∀ᵐ (P : Λ) ∂ρ,
      ∀ᵐ (x : X) ∂ν,
        2 * √2 * ((1 + κ) * g P x - κ * N P x) - Q P x - C * N' P x ≤
          PhyslibQuantumMechanics.Bell.bellS (fun φ φ' => c φ φ' P x) a₀ a₁ b₀ b₁)
  (h0 : 0 < PhyslibColdAtoms.Scattering.sum₂ ρ ν N)
  (h0' : 0 ≤ PhyslibColdAtoms.Scattering.sum₂ ρ ν N')
  (hQ0 : 0 ≤ PhyslibColdAtoms.Scattering.sum₂ ρ ν Q)
  (hle :
    (1 + κ) * (PhyslibColdAtoms.Scattering.sum₂ ρ ν g / PhyslibColdAtoms.Scattering.sum₂ ρ ν N) -
        κ ≤
      1) :
  2 * √2 *
          ((1 + κ) *
              (PhyslibColdAtoms.Scattering.sum₂ ρ ν g / PhyslibColdAtoms.Scattering.sum₂ ρ ν N) -
            κ) -
        PhyslibColdAtoms.Scattering.sum₂ ρ ν Q / PhyslibColdAtoms.Scattering.sum₂ ρ ν N -
      (C + 2 * √2) *
        (PhyslibColdAtoms.Scattering.sum₂ ρ ν N' / PhyslibColdAtoms.Scattering.sum₂ ρ ν N) ≤
    PhyslibQuantumMechanics.Bell.bellS
      (fun φ φ' =>
        PhyslibColdAtoms.Scattering.sum₂ ρ ν (c φ φ') /
          (PhyslibColdAtoms.Scattering.sum₂ ρ ν N + PhyslibColdAtoms.Scattering.sum₂ ρ ν N'))
      a₀ a₁ b₀ b₁
```

Hypotheses:

- `hc : ∀ (φ φ' : ℝ), PhyslibColdAtoms.Scattering.HasSum₂ ρ ν (c φ φ')`
- `hg : PhyslibColdAtoms.Scattering.HasSum₂ ρ ν g`
- `hN : PhyslibColdAtoms.Scattering.HasSum₂ ρ ν N`
- `hN' : PhyslibColdAtoms.Scattering.HasSum₂ ρ ν N'`
- `hQ : PhyslibColdAtoms.Scattering.HasSum₂ ρ ν Q`
- `hC : 0 ≤ C`
- `point : ∀ᵐ (P : Λ) ∂ρ, ∀ᵐ (x : X) ∂ν, 2 * √2 * ((1 + κ) * g P x - κ * N P x) - Q P x - C * N' P x ≤ PhyslibQuantumMechanics.Bell.bellS (fun φ φ' => c φ φ' P x) a₀ a₁ b₀ b₁`
- `h0 : 0 < PhyslibColdAtoms.Scattering.sum₂ ρ ν N`
- `h0' : 0 ≤ PhyslibColdAtoms.Scattering.sum₂ ρ ν N'`
- `hQ0 : 0 ≤ PhyslibColdAtoms.Scattering.sum₂ ρ ν Q`
- `hle : (1 + κ) * (PhyslibColdAtoms.Scattering.sum₂ ρ ν g / PhyslibColdAtoms.Scattering.sum₂ ρ ν N) - κ ≤ 1`

### `PhyslibColdAtoms.Scattering.tendsto_add_sq`

Sums of families that are continuous in the mean square are so too.

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_add_sq.{u_1, u_2} {Λ : Type u_1} {X : Type u_2}
  [TopologicalSpace Λ] [MeasurableSpace X] {ν : MeasureTheory.Measure X} {f g : Λ → X → ℂ}
  (hf : ∀ (P : Λ), MeasureTheory.MemLp (f P) 2 ν) (hg : ∀ (P : Λ), MeasureTheory.MemLp (g P) 2 ν)
  (tf : ∀ (P₀ : Λ), Filter.Tendsto (fun P => ∫ (x : X), ‖f P x - f P₀ x‖ ^ 2 ∂ν) (nhds P₀) (nhds 0))
  (tg :
    ∀ (P₀ : Λ), Filter.Tendsto (fun P => ∫ (x : X), ‖g P x - g P₀ x‖ ^ 2 ∂ν) (nhds P₀) (nhds 0)) :
  (∀ (P : Λ), MeasureTheory.MemLp (fun x => f P x + g P x) 2 ν) ∧
    ∀ (P₀ : Λ),
      Filter.Tendsto (fun P => ∫ (x : X), ‖f P x + g P x - (f P₀ x + g P₀ x)‖ ^ 2 ∂ν) (nhds P₀)
        (nhds 0)
```

Hypotheses:

- `hf : ∀ (P : Λ), MeasureTheory.MemLp (f P) 2 ν`
- `hg : ∀ (P : Λ), MeasureTheory.MemLp (g P) 2 ν`
- `tf : ∀ (P₀ : Λ), Filter.Tendsto (fun P => ∫ (x : X), ‖f P x - f P₀ x‖ ^ 2 ∂ν) (nhds P₀) (nhds 0)`
- `tg : ∀ (P₀ : Λ), Filter.Tendsto (fun P => ∫ (x : X), ‖g P x - g P₀ x‖ ^ 2 ∂ν) (nhds P₀) (nhds 0)`

## B. The wave of a pair and `S`

### `PhyslibColdAtoms.Scattering.atomWave`

The wave of a pair in the momenta `k₁`, `k₂` of the two atoms, a time `t` after the collision. `Ψ P` is the relative wave for the
total momentum `P`, which has the phase of the flight of the centre of mass.

```lean
def PhyslibColdAtoms.Scattering.atomWave (M : PhyslibColdAtoms.Scattering.TwoMasses) (t : ℝ)
  (Ψ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ)
  (k₁ k₂ : PhyslibColdAtoms.Scattering.Space3) : ℂ
```

Definition:

```lean
noncomputable def atomWave (t : ℝ) (Ψ : Space3 → Space3 → ℂ) (k₁ k₂ : Space3) : ℂ :=
  energyPhase (M.ħ / (2 * M.total)) t ‖k₁ + k₂‖ * momenta (Ψ (k₁ + k₂)) (M.μ₂ • k₁ - M.μ₁ • k₂)
```

### `PhyslibColdAtoms.Scattering.atomWave_eq`

For the offsets `μ₁P + a` and `μ₂P - b` the total momentum is `P + a - b`, and the relative one is `μ₂a + μ₁b`.

```lean
theorem PhyslibColdAtoms.Scattering.atomWave_eq (M : PhyslibColdAtoms.Scattering.TwoMasses) (t : ℝ)
  (Ψ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ)
  (P a b : PhyslibColdAtoms.Scattering.Space3) :
  PhyslibColdAtoms.Scattering.atomWave M t Ψ (M.μ₁ • P + a) (M.μ₂ • P - b) =
    PhyslibColdAtoms.Scattering.energyPhase (M.ħ / (2 * M.total)) t ‖P + (a - b)‖ *
      PhyslibColdAtoms.Scattering.momenta (Ψ (P + (a - b))) (M.μ₂ • a + M.μ₁ • b)
```

### `PhyslibColdAtoms.Scattering.fourState`

The amplitudes of the four combinations: the first atom near `p` or `p'`, the second near `-p` or `-p'`, each with the offset from
the total momentum `P` and the offset `x`.

```lean
def PhyslibColdAtoms.Scattering.fourState (M : PhyslibColdAtoms.Scattering.TwoMasses) (t : ℝ)
  (Ψ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ)
  (p p' P x : PhyslibColdAtoms.Scattering.Space3) : PhyslibQuantumMechanics.Bell.PairState
```

Definition:

```lean
noncomputable def fourState (t : ℝ) (Ψ : Space3 → Space3 → ℂ) (p p' P x : Space3) : PairState :=
  fourPair (atomWave M t Ψ (M.μ₁ • P + (p + x)) (M.μ₂ • P - (p + x))) (atomWave M t Ψ (M.μ₁ • P + (p + x)) (M.μ₂ • P - (p' + x)))
    (atomWave M t Ψ (M.μ₁ • P + (p' + x)) (M.μ₂ • P - (p + x))) (atomWave M t Ψ (M.μ₁ • P + (p' + x)) (M.μ₂ • P - (p' + x)))
```

### `PhyslibColdAtoms.Scattering.PulseSequence.outcome`

**The four outcomes of one pair** with the total momentum `P` and the offset `x`. The mirror pulses come a time `t` after the collision, and the splitting pulses
`t + T₁` and `t + T₂` after them.

```lean
def PhyslibColdAtoms.Scattering.PulseSequence.outcome {M : PhyslibColdAtoms.Scattering.TwoMasses}
  (B : PhyslibColdAtoms.Scattering.PulseSequence M) (P₀ : PhyslibColdAtoms.Scattering.Space3)
  (t T₁ T₂ : ℝ) (Ψ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ)
  (p p' : PhyslibColdAtoms.Scattering.Space3) (φ₁ φ₂ : ℝ)
  (P x : PhyslibColdAtoms.Scattering.Space3) : Fin 2 → Fin 2 → ℝ
```

Definition:

```lean
noncomputable def PulseSequence.outcome (B : PulseSequence M) (P₀ : Space3) (t T₁ T₂ : ℝ) (Ψ : Space3 → Space3 → ℂ) (p p' : Space3) (φ₁ φ₂ : ℝ) (P x : Space3) :
    Fin 2 → Fin 2 → ℝ :=
  branchProb (B.first P₀ p p' (t + T₁) φ₁ (M.μ₁ • P + x)) (B.second P₀ p p' (t + T₂) φ₂ (M.μ₂ • P - x)) (fourState M t Ψ p p' P x)
```

### `PhyslibColdAtoms.Scattering.windowCHSH`

**The CHSH value of every pair that the detectors see**, with real pulses: `P₀₀ + P₁₁ - P₀₁ - P₁₀` over the sum of the four, for the
total momenta in `W` and the offsets in `V`. The mirror pulses come a time `t` after the collision, and the splitting pulses `t + T₁` and
`t + T₂` after them.

```lean
def PhyslibColdAtoms.Scattering.windowCHSH (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (B : PhyslibColdAtoms.Scattering.PulseSequence M) (W : Set PhyslibColdAtoms.Scattering.Space3)
  (P₀ : PhyslibColdAtoms.Scattering.Space3) (t T₁ T₂ : ℝ)
  (Ψ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ)
  (p p' : PhyslibColdAtoms.Scattering.Space3) (V : Set PhyslibColdAtoms.Scattering.Space3)
  (a₀ a₁ b₀ b₁ : ℝ) : ℝ
```

Definition:

```lean
noncomputable def windowCHSH (W : Set Space3) (P₀ : Space3) (t T₁ T₂ : ℝ) (Ψ : Space3 → Space3 → ℂ) (p p' : Space3) (V : Set Space3)
    (a₀ a₁ b₀ b₁ : ℝ) : ℝ :=
  bellS (fun φ₁ φ₂ => (∫ P in W, ∫ x in V, corr (B.outcome P₀ t T₁ T₂ Ψ p p' φ₁ φ₂ P x)) /
    ∫ P in W, ∫ x in V, (B.outcome P₀ t T₁ T₂ Ψ p p' φ₁ φ₂ P x 0 0 +
      B.outcome P₀ t T₁ T₂ Ψ p p' φ₁ φ₂ P x 0 1 +
      B.outcome P₀ t T₁ T₂ Ψ p p' φ₁ φ₂ P x 1 0 +
      B.outcome P₀ t T₁ T₂ Ψ p p' φ₁ φ₂ P x 1 1)) a₀ a₁ b₀ b₁
```

### `PhyslibColdAtoms.Scattering.windowCorr`

The counts behind `windowCHSH`: the sum `P₀₀ + P₁₁ - P₀₁ - P₁₀` over the window.

```lean
def PhyslibColdAtoms.Scattering.windowCorr (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (B : PhyslibColdAtoms.Scattering.PulseSequence M) (W : Set PhyslibColdAtoms.Scattering.Space3)
  (P₀ : PhyslibColdAtoms.Scattering.Space3) (t T₁ T₂ : ℝ)
  (Ψ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ)
  (p p' : PhyslibColdAtoms.Scattering.Space3) (V : Set PhyslibColdAtoms.Scattering.Space3)
  (φ₁ φ₂ : ℝ) : ℝ
```

Definition:

```lean
noncomputable def windowCorr (W : Set Space3) (P₀ : Space3) (t T₁ T₂ : ℝ) (Ψ : Space3 → Space3 → ℂ) (p p' : Space3) (V : Set Space3)
    (φ₁ φ₂ : ℝ) : ℝ :=
  ∫ P in W, ∫ x in V, corr (B.outcome P₀ t T₁ T₂ Ψ p p' φ₁ φ₂ P x)
```

### `PhyslibColdAtoms.Scattering.windowTotal`

The number of all four outcomes together.

```lean
def PhyslibColdAtoms.Scattering.windowTotal (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (B : PhyslibColdAtoms.Scattering.PulseSequence M) (W : Set PhyslibColdAtoms.Scattering.Space3)
  (P₀ : PhyslibColdAtoms.Scattering.Space3) (t T₁ T₂ : ℝ)
  (Ψ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ)
  (p p' : PhyslibColdAtoms.Scattering.Space3) (V : Set PhyslibColdAtoms.Scattering.Space3)
  (φ₁ φ₂ : ℝ) : ℝ
```

Definition:

```lean
noncomputable def windowTotal (W : Set Space3) (P₀ : Space3) (t T₁ T₂ : ℝ) (Ψ : Space3 → Space3 → ℂ) (p p' : Space3) (V : Set Space3)
    (φ₁ φ₂ : ℝ) : ℝ :=
  ∫ P in W, ∫ x in V, (B.outcome P₀ t T₁ T₂ Ψ p p' φ₁ φ₂ P x 0 0 +
    B.outcome P₀ t T₁ T₂ Ψ p p' φ₁ φ₂ P x 0 1 +
    B.outcome P₀ t T₁ T₂ Ψ p p' φ₁ φ₂ P x 1 0 +
    B.outcome P₀ t T₁ T₂ Ψ p p' φ₁ φ₂ P x 1 1)
```

### `PhyslibColdAtoms.Scattering.windowTotal_eq`

**The number of pairs that the detectors see doesn't depend on the lasers.**

```lean
theorem PhyslibColdAtoms.Scattering.windowTotal_eq (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (B B' : PhyslibColdAtoms.Scattering.PulseSequence M) (W : Set PhyslibColdAtoms.Scattering.Space3)
  (P₀ : PhyslibColdAtoms.Scattering.Space3) (t T₁ T₂ : ℝ)
  (Ψ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ)
  (p p' : PhyslibColdAtoms.Scattering.Space3) (V : Set PhyslibColdAtoms.Scattering.Space3)
  (φ₁ φ₂ φ₁' φ₂' : ℝ) :
  PhyslibColdAtoms.Scattering.windowTotal M B W P₀ t T₁ T₂ Ψ p p' V φ₁ φ₂ =
    PhyslibColdAtoms.Scattering.windowTotal M B' W P₀ t T₁ T₂ Ψ p p' V φ₁' φ₂'
```

### `PhyslibColdAtoms.Scattering.driftCHSH`

**`S` when the lasers drift**: the counts of trials with different beams `B i`, `c i` of each kind, are added up before `S` is taken.

```lean
def PhyslibColdAtoms.Scattering.driftCHSH.{u_1} (M : PhyslibColdAtoms.Scattering.TwoMasses)
  {ι : Type u_1} (I : Finset ι) (c : ι → ℝ) (B : ι → PhyslibColdAtoms.Scattering.PulseSequence M)
  (W : Set PhyslibColdAtoms.Scattering.Space3) (P₀ : PhyslibColdAtoms.Scattering.Space3)
  (t T₁ T₂ : ℝ) (Ψ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ)
  (p p' : PhyslibColdAtoms.Scattering.Space3) (V : Set PhyslibColdAtoms.Scattering.Space3)
  (a₀ a₁ b₀ b₁ : ℝ) : ℝ
```

Definition:

```lean
noncomputable def driftCHSH {ι : Type*} (I : Finset ι) (c : ι → ℝ) (B : ι → PulseSequence M) (W : Set Space3) (P₀ : Space3) (t T₁ T₂ : ℝ)
    (Ψ : Space3 → Space3 → ℂ) (p p' : Space3) (V : Set Space3) (a₀ a₁ b₀ b₁ : ℝ) : ℝ :=
  bellS (fun φ₁ φ₂ => (∑ i ∈ I, c i * windowCorr M (B i) W P₀ t T₁ T₂ Ψ p p' V φ₁ φ₂) /
    ∑ i ∈ I, c i * windowTotal M (B i) W P₀ t T₁ T₂ Ψ p p' V φ₁ φ₂) a₀ a₁ b₀ b₁
```

### `PhyslibColdAtoms.Scattering.driftCHSH_gt`

**Lasers that drift from trial to trial** give the mean of the values of `S` for the beams of each trial, so at least the smallest of them.

```lean
theorem PhyslibColdAtoms.Scattering.driftCHSH_gt.{u_1} (M : PhyslibColdAtoms.Scattering.TwoMasses)
  {ι : Type u_1} {I : Finset ι} {c : ι → ℝ} (c0 : ∀ i ∈ I, 0 ≤ c i) (hc : 0 < ∑ i ∈ I, c i)
  {B : ι → PhyslibColdAtoms.Scattering.PulseSequence M} {W : Set PhyslibColdAtoms.Scattering.Space3}
  {P₀ : PhyslibColdAtoms.Scattering.Space3} {t T₁ T₂ : ℝ}
  {Ψ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  {p p' : PhyslibColdAtoms.Scattering.Space3} {V : Set PhyslibColdAtoms.Scattering.Space3}
  {a₀ a₁ b₀ b₁ s : ℝ}
  (h :
    ∀ i ∈ I, s < PhyslibColdAtoms.Scattering.windowCHSH M (B i) W P₀ t T₁ T₂ Ψ p p' V a₀ a₁ b₀ b₁) :
  s < PhyslibColdAtoms.Scattering.driftCHSH M I c B W P₀ t T₁ T₂ Ψ p p' V a₀ a₁ b₀ b₁
```

Hypotheses:

- `c0 : ∀ i ∈ I, 0 ≤ c i`
- `hc : 0 < ∑ i ∈ I, c i`
- `h : ∀ i ∈ I, s < PhyslibColdAtoms.Scattering.windowCHSH M (B i) W P₀ t T₁ T₂ Ψ p p' V a₀ a₁ b₀ b₁`

### `PhyslibColdAtoms.Scattering.crossPoint`

The relative momentum of a crossed pair with the first atom at `p`.

```lean
def PhyslibColdAtoms.Scattering.crossPoint (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (p p' : PhyslibColdAtoms.Scattering.Space3) : PhyslibColdAtoms.Scattering.Space3
```

Definition:

```lean
noncomputable def crossPoint (p p' : Space3) : Space3 := M.μ₂ • p + M.μ₁ • p'
```

### `PhyslibColdAtoms.Scattering.norm_crossPoint_sq`

**A crossed pair has too little energy**: `|μ₂p + μ₁p'|² = k² - μ₁μ₂|p' - p|²` for `|p| = |p'| = k`.

```lean
theorem PhyslibColdAtoms.Scattering.norm_crossPoint_sq (M : PhyslibColdAtoms.Scattering.TwoMasses)
  {p p' : PhyslibColdAtoms.Scattering.Space3} {k : ℝ} (hp : ‖p‖ = k) (hp' : ‖p'‖ = k) :
  ‖PhyslibColdAtoms.Scattering.crossPoint M p p'‖ ^ 2 = k ^ 2 - M.μ₁ * M.μ₂ * ‖p' - p‖ ^ 2
```

Hypotheses:

- `hp : ‖p‖ = k`
- `hp' : ‖p'‖ = k`

### `PhyslibColdAtoms.Scattering.crossCount`

The number of crossed pairs near two points, in terms of the settled momenta.

```lean
def PhyslibColdAtoms.Scattering.crossCount (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (W V : Set PhyslibColdAtoms.Scattering.Space3) (p p' : PhyslibColdAtoms.Scattering.Space3)
  (G : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ) : ℝ
```

Definition:

```lean
noncomputable def crossCount (W V : Set Space3) (p p' : Space3) (G : Space3 → Space3 → ℂ) : ℝ :=
  ∫ P in W, ∫ x in V, (‖G (P - (p' - p)) (crossPoint M p p' + x)‖ ^ 2 + ‖G (P + (p' - p)) (crossPoint M p' p + x)‖ ^ 2)
```

### `PhyslibColdAtoms.Scattering.fourState_eq`

```lean
theorem PhyslibColdAtoms.Scattering.fourState_eq (M : PhyslibColdAtoms.Scattering.TwoMasses) (t : ℝ)
  (Ψ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ)
  (p p' P x : PhyslibColdAtoms.Scattering.Space3) :
  PhyslibColdAtoms.Scattering.fourState M t Ψ p p' P x =
    PhyslibColdAtoms.Scattering.fourPair
      (PhyslibColdAtoms.Scattering.energyPhase (M.ħ / (2 * M.total)) t ‖P‖ *
        PhyslibColdAtoms.Scattering.momenta (Ψ P) (p + x))
      (PhyslibColdAtoms.Scattering.energyPhase (M.ħ / (2 * M.total)) t ‖P - (p' - p)‖ *
        PhyslibColdAtoms.Scattering.momenta (Ψ (P - (p' - p)))
          (PhyslibColdAtoms.Scattering.crossPoint M p p' + x))
      (PhyslibColdAtoms.Scattering.energyPhase (M.ħ / (2 * M.total)) t ‖P + (p' - p)‖ *
        PhyslibColdAtoms.Scattering.momenta (Ψ (P + (p' - p)))
          (PhyslibColdAtoms.Scattering.crossPoint M p' p + x))
      (PhyslibColdAtoms.Scattering.energyPhase (M.ħ / (2 * M.total)) t ‖P‖ *
        PhyslibColdAtoms.Scattering.momenta (Ψ P) (p' + x))
```

### `PhyslibColdAtoms.Scattering.hasSum_corr`

The correlation of a family of four amplitudes that is continuous in the mean square can be summed.

```lean
theorem PhyslibColdAtoms.Scattering.hasSum_corr
  {U V :
    PhyslibColdAtoms.Scattering.Space3 →
      PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Branches}
  {ρ ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3}
  (hU : ∀ (P x : PhyslibColdAtoms.Scattering.Space3), (U P x).Complete)
  (hV : ∀ (P x : PhyslibColdAtoms.Scattering.Space3), (V P x).Complete)
  (mU :
    ∀ (P : PhyslibColdAtoms.Scattering.Space3) (k : Fin 3) (i j : Fin 2),
      MeasureTheory.AEStronglyMeasurable (fun x => U P x k i j) ν)
  (mV :
    ∀ (P : PhyslibColdAtoms.Scattering.Space3) (k : Fin 3) (i j : Fin 2),
      MeasureTheory.AEStronglyMeasurable (fun x => V P x k i j) ν)
  (cU :
    ∀ (x : PhyslibColdAtoms.Scattering.Space3) (k : Fin 3) (i j : Fin 2),
      Continuous fun P => U P x k i j)
  (cV :
    ∀ (x : PhyslibColdAtoms.Scattering.Space3) (k : Fin 3) (i j : Fin 2),
      Continuous fun P => V P x k i j)
  {u v v' w : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hu : ∀ (P : PhyslibColdAtoms.Scattering.Space3), MeasureTheory.MemLp (u P) 2 ν)
  (hv : ∀ (P : PhyslibColdAtoms.Scattering.Space3), MeasureTheory.MemLp (v P) 2 ν)
  (hv' : ∀ (P : PhyslibColdAtoms.Scattering.Space3), MeasureTheory.MemLp (v' P) 2 ν)
  (hw : ∀ (P : PhyslibColdAtoms.Scattering.Space3), MeasureTheory.MemLp (w P) 2 ν)
  (tu :
    ∀ (P₀ : PhyslibColdAtoms.Scattering.Space3),
      Filter.Tendsto (fun P => ∫ (x : PhyslibColdAtoms.Scattering.Space3), ‖u P x - u P₀ x‖ ^ 2 ∂ν)
        (nhds P₀) (nhds 0))
  (tv :
    ∀ (P₀ : PhyslibColdAtoms.Scattering.Space3),
      Filter.Tendsto (fun P => ∫ (x : PhyslibColdAtoms.Scattering.Space3), ‖v P x - v P₀ x‖ ^ 2 ∂ν)
        (nhds P₀) (nhds 0))
  (tv' :
    ∀ (P₀ : PhyslibColdAtoms.Scattering.Space3),
      Filter.Tendsto
        (fun P => ∫ (x : PhyslibColdAtoms.Scattering.Space3), ‖v' P x - v' P₀ x‖ ^ 2 ∂ν) (nhds P₀)
        (nhds 0))
  (tw :
    ∀ (P₀ : PhyslibColdAtoms.Scattering.Space3),
      Filter.Tendsto (fun P => ∫ (x : PhyslibColdAtoms.Scattering.Space3), ‖w P x - w P₀ x‖ ^ 2 ∂ν)
        (nhds P₀) (nhds 0))
  (hN :
    PhyslibColdAtoms.Scattering.HasSum₂ ρ ν fun P x =>
      ‖u P x‖ ^ 2 + ‖w P x‖ ^ 2 + (‖v P x‖ ^ 2 + ‖v' P x‖ ^ 2)) :
  PhyslibColdAtoms.Scattering.HasSum₂ ρ ν fun P x =>
    PhyslibQuantumMechanics.Bell.corr
      (PhyslibColdAtoms.Scattering.branchProb (U P x) (V P x)
        (PhyslibColdAtoms.Scattering.fourPair (u P x) (v P x) (v' P x) (w P x)))
```

Hypotheses:

- `hU : ∀ (P x : PhyslibColdAtoms.Scattering.Space3), (U P x).Complete`
- `hV : ∀ (P x : PhyslibColdAtoms.Scattering.Space3), (V P x).Complete`
- `mU : ∀ (P : PhyslibColdAtoms.Scattering.Space3) (k : Fin 3) (i j : Fin 2), MeasureTheory.AEStronglyMeasurable (fun x => U P x k i j) ν`
- `mV : ∀ (P : PhyslibColdAtoms.Scattering.Space3) (k : Fin 3) (i j : Fin 2), MeasureTheory.AEStronglyMeasurable (fun x => V P x k i j) ν`
- `cU : ∀ (x : PhyslibColdAtoms.Scattering.Space3) (k : Fin 3) (i j : Fin 2), Continuous fun P => U P x k i j`
- `cV : ∀ (x : PhyslibColdAtoms.Scattering.Space3) (k : Fin 3) (i j : Fin 2), Continuous fun P => V P x k i j`
- `hu : ∀ (P : PhyslibColdAtoms.Scattering.Space3), MeasureTheory.MemLp (u P) 2 ν`
- `hv : ∀ (P : PhyslibColdAtoms.Scattering.Space3), MeasureTheory.MemLp (v P) 2 ν`
- `hv' : ∀ (P : PhyslibColdAtoms.Scattering.Space3), MeasureTheory.MemLp (v' P) 2 ν`
- `hw : ∀ (P : PhyslibColdAtoms.Scattering.Space3), MeasureTheory.MemLp (w P) 2 ν`
- `tu : ∀ (P₀ : PhyslibColdAtoms.Scattering.Space3), Filter.Tendsto (fun P => ∫ (x : PhyslibColdAtoms.Scattering.Space3), ‖u P x - u P₀ x‖ ^ 2 ∂ν) (nhds P₀) (nhds 0)`
- `tv : ∀ (P₀ : PhyslibColdAtoms.Scattering.Space3), Filter.Tendsto (fun P => ∫ (x : PhyslibColdAtoms.Scattering.Space3), ‖v P x - v P₀ x‖ ^ 2 ∂ν) (nhds P₀) (nhds 0)`
- `tv' : ∀ (P₀ : PhyslibColdAtoms.Scattering.Space3), Filter.Tendsto (fun P => ∫ (x : PhyslibColdAtoms.Scattering.Space3), ‖v' P x - v' P₀ x‖ ^ 2 ∂ν) (nhds P₀) (nhds 0)`
- `tw : ∀ (P₀ : PhyslibColdAtoms.Scattering.Space3), Filter.Tendsto (fun P => ∫ (x : PhyslibColdAtoms.Scattering.Space3), ‖w P x - w P₀ x‖ ^ 2 ∂ν) (nhds P₀) (nhds 0)`
- `hN : PhyslibColdAtoms.Scattering.HasSum₂ ρ ν fun P x => ‖u P x‖ ^ 2 + ‖w P x‖ ^ 2 + (‖v P x‖ ^ 2 + ‖v' P x‖ ^ 2)`

## C. After the collision

### `PhyslibColdAtoms.Scattering.LongTail.integral_momenta_sel`

The momenta near one point, for a family of waves: their number, in terms of the settled momenta.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.integral_momenta_sel {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (c t : ℝ) (hc : 0 < c)
  (f : PhyslibColdAtoms.Scattering.SquareIntegrable) (r : PhyslibColdAtoms.Scattering.Space3)
  (V : Set PhyslibColdAtoms.Scattering.Space3) :
  ∫ (x : PhyslibColdAtoms.Scattering.Space3) in V,
      ‖PhyslibColdAtoms.Scattering.momenta
            (↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD hc t) f)) (r + x)‖ ^
        2 =
    PhyslibColdAtoms.Scattering.selWeight r r V
        ↑↑(PhyslibColdAtoms.Scattering.LongTail.settled hR hD hc t f) /
      2
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hc : 0 < c`

### `PhyslibColdAtoms.Scattering.LongTail.selWeight_self`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.selWeight_self
  (G : PhyslibColdAtoms.Scattering.SquareIntegrable) (r : PhyslibColdAtoms.Scattering.Space3)
  (V : Set PhyslibColdAtoms.Scattering.Space3) :
  PhyslibColdAtoms.Scattering.selWeight r r V ↑↑G / 2 =
    ∫ (x : PhyslibColdAtoms.Scattering.Space3) in V, ‖↑↑G (r + x)‖ ^ 2
```

### `PhyslibColdAtoms.Scattering.LongTail.crossCount_eq`

The number of crossed pairs as two sums over the total momentum.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.crossCount_eq (M : PhyslibColdAtoms.Scattering.TwoMasses)
  {G : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hG : Continuous G) (hG2 : MeasureTheory.Integrable (fun P => ‖G P‖ ^ 2) MeasureTheory.volume)
  (W V : Set PhyslibColdAtoms.Scattering.Space3) (p p' : PhyslibColdAtoms.Scattering.Space3) :
  (PhyslibColdAtoms.Scattering.crossCount M W V p p' fun P => ↑↑(G P)) =
    (∫ (P : PhyslibColdAtoms.Scattering.Space3) in W,
          PhyslibColdAtoms.Scattering.selWeight (PhyslibColdAtoms.Scattering.crossPoint M p p')
            (PhyslibColdAtoms.Scattering.crossPoint M p p') V ↑↑(G (P - (p' - p)))) /
        2 +
      (∫ (P : PhyslibColdAtoms.Scattering.Space3) in W,
          PhyslibColdAtoms.Scattering.selWeight (PhyslibColdAtoms.Scattering.crossPoint M p' p)
            (PhyslibColdAtoms.Scattering.crossPoint M p' p) V ↑↑(G (P + (p' - p)))) /
        2
```

Hypotheses:

- `hG : Continuous G`
- `hG2 : MeasureTheory.Integrable (fun P => ‖G P‖ ^ 2) MeasureTheory.volume`

### `PhyslibColdAtoms.Scattering.LongTail.crossCount_congr`

The number of crossed pairs doesn't change if the waves change on a null set.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.crossCount_congr (M : PhyslibColdAtoms.Scattering.TwoMasses)
  {G G' : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hG : ∀ (P : PhyslibColdAtoms.Scattering.Space3), G P =ᵐ[MeasureTheory.volume] G' P)
  (W V : Set PhyslibColdAtoms.Scattering.Space3) (p p' : PhyslibColdAtoms.Scattering.Space3) :
  PhyslibColdAtoms.Scattering.crossCount M W V p p' G =
    PhyslibColdAtoms.Scattering.crossCount M W V p p' G'
```

Hypotheses:

- `hG : ∀ (P : PhyslibColdAtoms.Scattering.Space3), G P =ᵐ[MeasureTheory.volume] G' P`

### `PhyslibColdAtoms.Scattering.LongTail.window_chsh_ge`

**The bound at the time `t` of the mirror pulse**, with every pair that the detectors see. Beside the terms of `pulsed_chsh_ge` it
has the number of crossed pairs for each Bell pair.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.window_chsh_ge {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (M : PhyslibColdAtoms.Scattering.TwoMasses) (B : PhyslibColdAtoms.Scattering.PulseSequence M)
  {F : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hF : Continuous F) (hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume)
  (P₀ p p' : PhyslibColdAtoms.Scattering.Space3) {W V : Set PhyslibColdAtoms.Scattering.Space3}
  (hW : MeasurableSet W) (hV : MeasurableSet V) {κ σ τ : ℝ} (hκ : 0 < κ) (hσ : 0 < σ) (hτ : 0 < τ)
  {q : PhyslibColdAtoms.Scattering.Space3 → ℝ} (cq : Continuous q)
  (q0 : ∀ (P : PhyslibColdAtoms.Scattering.Space3), 0 ≤ q P)
  (hq2 : MeasureTheory.IntegrableOn (fun P => q P * ‖F P‖ ^ 2) W MeasureTheory.volume)
  (t T₁ T₂ α : ℝ)
  (hq :
    ∀ P ∈ W,
      ∀ x ∈ V,
        ∃ c,
          B.PriceAt P₀ p p' P x κ c ∧
            (1 + τ) * c +
                PhyslibColdAtoms.Scattering.turnPrice κ σ (M.flightTurn T₁ T₂ P₀ (p' - p) P x) ≤
              q P)
  (h0 :
    0 <
      ∫ (P : PhyslibColdAtoms.Scattering.Space3) in W,
        PhyslibColdAtoms.Scattering.selWeight p p' V
          ↑↑(PhyslibColdAtoms.Scattering.LongTail.settled hR hD ⋯ t (F P))) :
  (2 * √2 *
          ((1 + (κ + σ + κ * σ)) *
              (2 *
                  (PhyslibQuantumMechanics.Bragg.ph (α + M.flightPhase T₁ T₂ P₀ p p') *
                      (PhyslibQuantumMechanics.Bragg.ph (-(2 * B.phase)) *
                        ∫ (P : PhyslibColdAtoms.Scattering.Space3) in W,
                          PhyslibColdAtoms.Scattering.selOverlap p p' V
                            ↑↑(PhyslibColdAtoms.Scattering.LongTail.settled hR hD ⋯ t (F P)))).re /
                ∫ (P : PhyslibColdAtoms.Scattering.Space3) in W,
                  PhyslibColdAtoms.Scattering.selWeight p p' V
                    ↑↑(PhyslibColdAtoms.Scattering.LongTail.settled hR hD ⋯ t (F P))) -
            (κ + σ + κ * σ)) -
        (∫ (P : PhyslibColdAtoms.Scattering.Space3) in W,
            q P *
              PhyslibColdAtoms.Scattering.selWeight p p' V
                ↑↑(PhyslibColdAtoms.Scattering.LongTail.settled hR hD ⋯ t (F P))) /
          ∫ (P : PhyslibColdAtoms.Scattering.Space3) in W,
            PhyslibColdAtoms.Scattering.selWeight p p' V
              ↑↑(PhyslibColdAtoms.Scattering.LongTail.settled hR hD ⋯ t (F P))) -
      (4 + 16 / τ + 2 * √2) *
        ((PhyslibColdAtoms.Scattering.crossCount M W V p p' fun P =>
            ↑↑(PhyslibColdAtoms.Scattering.LongTail.settled hR hD ⋯ t (F P))) /
          ∫ (P : PhyslibColdAtoms.Scattering.Space3) in W,
            PhyslibColdAtoms.Scattering.selWeight p p' V
              ↑↑(PhyslibColdAtoms.Scattering.LongTail.settled hR hD ⋯ t (F P))) ≤
    PhyslibColdAtoms.Scattering.windowCHSH M B W P₀ t T₁ T₂
      (fun P => ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD ⋯ t) (F P))) p p' V α
      (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hF : Continuous F`
- `hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume`
- `hW : MeasurableSet W`
- `hV : MeasurableSet V`
- `hκ : 0 < κ`
- `hσ : 0 < σ`
- `hτ : 0 < τ`
- `cq : Continuous q`
- `q0 : ∀ (P : PhyslibColdAtoms.Scattering.Space3), 0 ≤ q P`
- `hq2 : MeasureTheory.IntegrableOn (fun P => q P * ‖F P‖ ^ 2) W MeasureTheory.volume`
- `hq : ∀ P ∈ W, ∀ x ∈ V, ∃ c, B.PriceAt P₀ p p' P x κ c ∧ (1 + τ) * c + PhyslibColdAtoms.Scattering.turnPrice κ σ (M.flightTurn T₁ T₂ P₀ (p' - p) P x) ≤ q P`
- `h0 : 0 < ∫ (P : PhyslibColdAtoms.Scattering.Space3) in W, PhyslibColdAtoms.Scattering.selWeight p p' V ↑↑(PhyslibColdAtoms.Scattering.LongTail.settled hR hD ⋯ t (F P))`

### `PhyslibColdAtoms.Scattering.LongTail.eventually_window_chsh`

**The bound long after the collision**, with every pair that the detectors see. One time holds for all beams
whose price is at most `q`.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.eventually_window_chsh
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (M : PhyslibColdAtoms.Scattering.TwoMasses)
  {F : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hF : Continuous F) (P₀ p p' : PhyslibColdAtoms.Scattering.Space3)
  {W V : Set PhyslibColdAtoms.Scattering.Space3} (hW : MeasurableSet W) (hV : MeasurableSet V)
  (hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume) {κ σ τ : ℝ}
  (hκ : 0 < κ) (hσ : 0 < σ) (hτ : 0 < τ) {q : PhyslibColdAtoms.Scattering.Space3 → ℝ}
  (cq : Continuous q) (q0 : ∀ (P : PhyslibColdAtoms.Scattering.Space3), 0 ≤ q P)
  (hq2 : MeasureTheory.IntegrableOn (fun P => q P * ‖F P‖ ^ 2) W MeasureTheory.volume) {T₁ T₂ : ℝ}
  (χ : ℝ)
  (h0 :
    0 <
      ∫ (P : PhyslibColdAtoms.Scattering.Space3) in W,
        PhyslibColdAtoms.Scattering.selWeight p p' V
          ↑↑((PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) (F P)))
  {S : ℝ}
  (hS :
    S <
      (2 * √2 *
            ((1 + (κ + σ + κ * σ)) *
                (2 *
                    ‖∫ (P : PhyslibColdAtoms.Scattering.Space3) in W,
                        PhyslibColdAtoms.Scattering.selOverlap p p' V
                          ↑↑((PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD)
                                (F P))‖ /
                  ∫ (P : PhyslibColdAtoms.Scattering.Space3) in W,
                    PhyslibColdAtoms.Scattering.selWeight p p' V
                      ↑↑((PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) (F P))) -
              (κ + σ + κ * σ)) -
          (∫ (P : PhyslibColdAtoms.Scattering.Space3) in W,
              q P *
                PhyslibColdAtoms.Scattering.selWeight p p' V
                  ↑↑((PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) (F P))) /
            ∫ (P : PhyslibColdAtoms.Scattering.Space3) in W,
              PhyslibColdAtoms.Scattering.selWeight p p' V
                ↑↑((PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) (F P))) -
        (4 + 16 / τ + 2 * √2) *
          ((PhyslibColdAtoms.Scattering.crossCount M W V p p' fun P =>
              ↑↑((PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) (F P))) /
            ∫ (P : PhyslibColdAtoms.Scattering.Space3) in W,
              PhyslibColdAtoms.Scattering.selWeight p p' V
                ↑↑((PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) (F P)))) :
  ∃ α,
    ∀ᶠ (t : ℝ) in Filter.atTop,
      ∀ (B : PhyslibColdAtoms.Scattering.PulseSequence M),
        B.phase = χ →
          (∀ P ∈ W,
              ∀ x ∈ V,
                ∃ c,
                  B.PriceAt P₀ p p' P x κ c ∧
                    (1 + τ) * c +
                        PhyslibColdAtoms.Scattering.turnPrice κ σ
                          (M.flightTurn T₁ T₂ P₀ (p' - p) P x) ≤
                      q P) →
            S <
              PhyslibColdAtoms.Scattering.windowCHSH M B W P₀ t T₁ T₂
                (fun P => ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD ⋯ t) (F P))) p p' V
                α (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hF : Continuous F`
- `hW : MeasurableSet W`
- `hV : MeasurableSet V`
- `hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume`
- `hκ : 0 < κ`
- `hσ : 0 < σ`
- `hτ : 0 < τ`
- `cq : Continuous q`
- `q0 : ∀ (P : PhyslibColdAtoms.Scattering.Space3), 0 ≤ q P`
- `hq2 : MeasureTheory.IntegrableOn (fun P => q P * ‖F P‖ ^ 2) W MeasureTheory.volume`
- `h0 : 0 < ∫ (P : PhyslibColdAtoms.Scattering.Space3) in W, PhyslibColdAtoms.Scattering.selWeight p p' V ↑↑((PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) (F P))`
- `hS : S < (2 * √2 * ((1 + (κ + σ + κ * σ)) * (2 * ‖∫ (P : PhyslibColdAtoms.Scattering.Space3) in W, PhyslibColdAtoms.Scattering.selOverlap p p' V ↑↑((PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) (F P))‖ / ∫ (P : PhyslibColdAtoms.Scattering.Space3) in W, PhyslibColdAtoms.Scattering.selWeight p p' V ↑↑((PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) (F P))) - (κ + σ + κ * σ)) - (∫ (P : PhyslibColdAtoms.Scattering.Space3) in W, q P * PhyslibColdAtoms.Scattering.selWeight p p' V ↑↑((PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) (F P))) / ∫ (P : PhyslibColdAtoms.Scattering.Space3) in W, PhyslibColdAtoms.Scattering.selWeight p p' V ↑↑((PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) (F P))) - (4 + 16 / τ + 2 * √2) * ((PhyslibColdAtoms.Scattering.crossCount M W V p p' fun P => ↑↑((PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) (F P))) / ∫ (P : PhyslibColdAtoms.Scattering.Space3) in W, PhyslibColdAtoms.Scattering.selWeight p p' V ↑↑((PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) (F P)))`

## D. Small selections

### `PhyslibColdAtoms.Scattering.IsPairWave.restrict`

```lean
theorem PhyslibColdAtoms.Scattering.IsPairWave.restrict
  {ρ : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3}
  {φ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (h : PhyslibColdAtoms.Scattering.IsPairWave ρ φ) (W : Set PhyslibColdAtoms.Scattering.Space3) :
  PhyslibColdAtoms.Scattering.IsPairWave (ρ.restrict W) φ
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsPairWave ρ φ`

### `PhyslibColdAtoms.Scattering.LongTail.continuous_out_point`

At any relative momentum the outgoing amplitude is continuous in the total momentum.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.continuous_out_point {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  {φ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (h : PhyslibColdAtoms.Scattering.IsPairWave MeasureTheory.volume φ)
  (K : PhyslibColdAtoms.Scattering.Space3) : Continuous fun P => L.outMomenta (φ P) K
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPairWave MeasureTheory.volume φ`

### `PhyslibColdAtoms.Scattering.LongTail.stronglyMeasurable_out`

The momenta after the collision can be measured in the total and the relative momentum together.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.stronglyMeasurable_out
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  {φ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (h : PhyslibColdAtoms.Scattering.IsPairWave MeasureTheory.volume φ) :
  MeasureTheory.StronglyMeasurable (Function.uncurry fun P K => L.outMomenta (φ P) K)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPairWave MeasureTheory.volume φ`

### `PhyslibColdAtoms.Scattering.LongTail.measurable_out_sq`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.measurable_out_sq {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  {φ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (h : PhyslibColdAtoms.Scattering.IsPairWave MeasureTheory.volume φ)
  (s r : PhyslibColdAtoms.Scattering.Space3) :
  Measurable fun y => ‖L.outMomenta (φ (y.1 + s)) (r + y.2)‖ ^ 2
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPairWave MeasureTheory.volume φ`

### `PhyslibColdAtoms.Scattering.LongTail.crossCount_le`

**The number of crossed pairs in a small selection**, from a bound for each offset.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.crossCount_le {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (M : PhyslibColdAtoms.Scattering.TwoMasses)
  {φ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (h : PhyslibColdAtoms.Scattering.IsPairWave MeasureTheory.volume φ)
  (W : Set PhyslibColdAtoms.Scattering.Space3) (p p' : PhyslibColdAtoms.Scattering.Space3) {η Z : ℝ}
  (hZ :
    ∀ (x : PhyslibColdAtoms.Scattering.Space3),
      ‖x‖ < η →
        ∫ (P : PhyslibColdAtoms.Scattering.Space3) in W,
            ‖L.outMomenta (φ (P - (p' - p))) (PhyslibColdAtoms.Scattering.crossPoint M p p' + x)‖ ^
                2 +
              ‖L.outMomenta (φ (P + (p' - p)))
                    (PhyslibColdAtoms.Scattering.crossPoint M p' p + x)‖ ^
                2 ≤
          Z) :
  (PhyslibColdAtoms.Scattering.crossCount M W (Metric.ball 0 η) p p' fun P => L.outMomenta (φ P)) ≤
    MeasureTheory.volume.real (Metric.ball 0 η) * Z
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPairWave MeasureTheory.volume φ`
- `hZ : ∀ (x : PhyslibColdAtoms.Scattering.Space3), ‖x‖ < η → ∫ (P : PhyslibColdAtoms.Scattering.Space3) in W, ‖L.outMomenta (φ (P - (p' - p))) (PhyslibColdAtoms.Scattering.crossPoint M p p' + x)‖ ^ 2 + ‖L.outMomenta (φ (P + (p' - p))) (PhyslibColdAtoms.Scattering.crossPoint M p' p + x)‖ ^ 2 ≤ Z`

### `PhyslibColdAtoms.Scattering.LongTail.window_pair_chsh`

**Small selections, real pulses and every pair that the detectors see.** `Z` bounds the number of crossed pairs with offsets near
zero, as the two branch weights count the Bell pairs. The selections do hold some Bell pairs. One time holds for all beams
whose price is at most `q` for the pairs in the window.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.window_pair_chsh {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (M : PhyslibColdAtoms.Scattering.TwoMasses)
  {φ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (h : PhyslibColdAtoms.Scattering.IsPairWave MeasureTheory.volume φ)
  {b : PhyslibColdAtoms.Scattering.Space3 → ℝ}
  (hb2 : MeasureTheory.Integrable (fun P => b P ^ 2) MeasureTheory.volume)
  (hφ : ∀ (P K : PhyslibColdAtoms.Scattering.Space3), ‖φ P K‖ ≤ b P)
  (P₀ : PhyslibColdAtoms.Scattering.Space3) {W : Set PhyslibColdAtoms.Scattering.Space3}
  (hW : MeasurableSet W) {k κ σ τ : ℝ} (hk : 0 < k) (hκ : 0 < κ) (hσ : 0 < σ) (hτ : 0 < τ)
  {n n' : ↑PhyslibColdAtoms.Scattering.Direction} {q : PhyslibColdAtoms.Scattering.Space3 → ℝ}
  (cq : Continuous q) (q0 : ∀ (P : PhyslibColdAtoms.Scattering.Space3), 0 ≤ q P)
  (hq2 :
    MeasureTheory.IntegrableOn
      (fun P => q P * ∫ (K : PhyslibColdAtoms.Scattering.Space3), ‖φ P K‖ ^ 2) W
      MeasureTheory.volume)
  (hqb : MeasureTheory.IntegrableOn (fun P => q P * b P ^ 2) W MeasureTheory.volume) {r : ℝ}
  (hr : 0 < r) {T₁ T₂ : ℝ} (χ : ℝ)
  (h0 :
    0 <
      PhyslibColdAtoms.Scattering.branchWeight (MeasureTheory.volume.restrict W)
        (fun P => L.outMomenta (φ P) (k • ↑n)) fun P => L.outMomenta (φ P) (k • ↑n'))
  {Z : ℝ}
  (hZ :
    ∀ ζ > 0,
      ∃ r > 0,
        ∀ (x : PhyslibColdAtoms.Scattering.Space3),
          ‖x‖ < r →
            ∫ (P : PhyslibColdAtoms.Scattering.Space3) in W,
                ‖L.outMomenta (φ (P - (k • ↑n' - k • ↑n)))
                        (PhyslibColdAtoms.Scattering.crossPoint M (k • ↑n) (k • ↑n') + x)‖ ^
                    2 +
                  ‖L.outMomenta (φ (P + (k • ↑n' - k • ↑n)))
                        (PhyslibColdAtoms.Scattering.crossPoint M (k • ↑n') (k • ↑n) + x)‖ ^
                    2 ≤
              Z + ζ)
  {«δ» : ℝ} (hδ : 0 < «δ») :
  ∃ η₀ > 0,
    ∀ η ∈ Set.Ioo 0 η₀,
      0 <
          ∫ (P : PhyslibColdAtoms.Scattering.Space3) in W,
            PhyslibColdAtoms.Scattering.selWeight (k • ↑n) (k • ↑n') (Metric.ball 0 η)
              (L.outMomenta (φ P)) ∧
        ∃ α,
          ∀ᶠ (t : ℝ) in Filter.atTop,
            ∀ (B : PhyslibColdAtoms.Scattering.PulseSequence M),
              B.phase = χ →
                (∀ P ∈ W,
                    ∀ (x : PhyslibColdAtoms.Scattering.Space3),
                      ‖x‖ < r →
                        ∃ c,
                          B.PriceAt P₀ (k • ↑n) (k • ↑n') P x κ c ∧
                            (1 + τ) * c +
                                PhyslibColdAtoms.Scattering.turnPrice κ σ
                                  (M.flightTurn T₁ T₂ P₀ (k • ↑n' - k • ↑n) P x) ≤
                              q P) →
                  (2 * √2 *
                            (((1 + (κ + σ + κ * σ)) *
                                PhyslibColdAtoms.Scattering.visibility
                                  (MeasureTheory.volume.restrict W)
                                  (fun P => L.outMomenta (φ P) (k • ↑n)) fun P =>
                                  L.outMomenta (φ P) (k • ↑n')) -
                              (κ + σ + κ * σ)) -
                          (∫ (P : PhyslibColdAtoms.Scattering.Space3) in W,
                              q P *
                                (‖L.outMomenta (φ P) (k • ↑n)‖ ^ 2 +
                                  ‖L.outMomenta (φ P) (k • ↑n')‖ ^ 2)) /
                            PhyslibColdAtoms.Scattering.branchWeight
                              (MeasureTheory.volume.restrict W)
                              (fun P => L.outMomenta (φ P) (k • ↑n)) fun P =>
                              L.outMomenta (φ P) (k • ↑n')) -
                        (4 + 16 / τ + 2 * √2) *
                          (Z /
                            PhyslibColdAtoms.Scattering.branchWeight
                              (MeasureTheory.volume.restrict W)
                              (fun P => L.outMomenta (φ P) (k • ↑n)) fun P =>
                              L.outMomenta (φ P) (k • ↑n')) -
                      «δ» <
                    PhyslibColdAtoms.Scattering.windowCHSH M B W P₀ t T₁ T₂
                      (fun P =>
                        ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD ⋯ t)
                              (MeasureTheory.MemLp.toLp (φ P) ⋯)))
                      (k • ↑n) (k • ↑n') (Metric.ball 0 η) α (α + Real.pi / 2) (3 * Real.pi / 4)
                      (5 * Real.pi / 4)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPairWave MeasureTheory.volume φ`
- `hb2 : MeasureTheory.Integrable (fun P => b P ^ 2) MeasureTheory.volume`
- `hφ : ∀ (P K : PhyslibColdAtoms.Scattering.Space3), ‖φ P K‖ ≤ b P`
- `hW : MeasurableSet W`
- `hk : 0 < k`
- `hκ : 0 < κ`
- `hσ : 0 < σ`
- `hτ : 0 < τ`
- `cq : Continuous q`
- `q0 : ∀ (P : PhyslibColdAtoms.Scattering.Space3), 0 ≤ q P`
- `hq2 : MeasureTheory.IntegrableOn (fun P => q P * ∫ (K : PhyslibColdAtoms.Scattering.Space3), ‖φ P K‖ ^ 2) W MeasureTheory.volume`
- `hqb : MeasureTheory.IntegrableOn (fun P => q P * b P ^ 2) W MeasureTheory.volume`
- `hr : 0 < r`
- `h0 : 0 < PhyslibColdAtoms.Scattering.branchWeight (MeasureTheory.volume.restrict W) (fun P => L.outMomenta (φ P) (k • ↑n)) fun P => L.outMomenta (φ P) (k • ↑n')`
- `hZ : ∀ ζ > 0, ∃ r > 0, ∀ (x : PhyslibColdAtoms.Scattering.Space3), ‖x‖ < r → ∫ (P : PhyslibColdAtoms.Scattering.Space3) in W, ‖L.outMomenta (φ (P - (k • ↑n' - k • ↑n))) (PhyslibColdAtoms.Scattering.crossPoint M (k • ↑n) (k • ↑n') + x)‖ ^ 2 + ‖L.outMomenta (φ (P + (k • ↑n' - k • ↑n))) (PhyslibColdAtoms.Scattering.crossPoint M (k • ↑n') (k • ↑n) + x)‖ ^ 2 ≤ Z + ζ`
- `hδ : 0 < «δ»`
