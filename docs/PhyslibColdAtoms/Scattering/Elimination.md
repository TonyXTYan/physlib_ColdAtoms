# States far from resonance follow the others

Module `PhyslibColdAtoms.Scattering.Elimination`, source [`PhyslibColdAtoms/Scattering/Elimination.lean`](../../../PhyslibColdAtoms/Scattering/Elimination.lean).

## Overview

Light couples some states of an atom (`i`) to others (`k`) that lie the detuning `D` away. The states `k` then hold the amplitude `D⁻¹ ∑ c_ki a_i` at each time, up to what changes during the time `1/D`. This file bounds the
difference for finitely many states and any pulse shape, so that the far states can be left out of the equation of motion.

## Key results

* `follow` : the amplitude of the far states, `twoSteps` : what the light then does to the near ones.
* `elimination` : **a guess for the near states that solves the equation without the far ones is close to the solution with them**.

## Hypotheses

The pulse is smooth from its start to its end. It may start and end at once.

### `PhyslibColdAtoms.Scattering.vec`

A list of amplitudes as a vector.

```lean
abbrev PhyslibColdAtoms.Scattering.vec.{u_1} {ι : Type u_1} (a : ι → ℂ) : EuclideanSpace ℂ ι
```

Definition:

```lean
noncomputable abbrev vec (a : ι → ℂ) : EuclideanSpace ℂ ι := WithLp.toLp 2 a
```

### `PhyslibColdAtoms.Scattering.norm_vec`

```lean
theorem PhyslibColdAtoms.Scattering.norm_vec.{u_1} {ι : Type u_1} [Fintype ι] (a : ι → ℂ) :
  ‖PhyslibColdAtoms.Scattering.vec a‖ = √(∑ i, ‖a i‖ ^ 2)
```

### `PhyslibColdAtoms.Scattering.norm_vec_mono`

```lean
theorem PhyslibColdAtoms.Scattering.norm_vec_mono.{u_1} {ι : Type u_1} [Fintype ι] {a : ι → ℂ} {x : ι → ℝ}
  (h : ∀ (i : ι), ‖a i‖ ≤ x i) : ‖PhyslibColdAtoms.Scattering.vec a‖ ≤ √(∑ i, x i ^ 2)
```

Hypotheses:

- `h : ∀ (i : ι), ‖a i‖ ≤ x i`

### `PhyslibColdAtoms.Scattering.Band`

The couplings `c` add at most the factor `w`, whatever their phases.

```lean
def PhyslibColdAtoms.Scattering.Band.{u_1} {ι : Type u_1} [Fintype ι] (c : ι → ι → ℂ) (w : ℝ) : Prop
```

Definition:

```lean
def Band (c : ι → ι → ℂ) (w : ℝ) : Prop := ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → √(∑ k, (∑ i, ‖c k i‖ * x i) ^ 2) ≤ w * √(∑ i, x i ^ 2)
```

### `PhyslibColdAtoms.Scattering.band_of_sums`

Couplings with small rows and columns.

```lean
theorem PhyslibColdAtoms.Scattering.band_of_sums.{u_1} {ι : Type u_1} [Fintype ι] {c : ι → ι → ℂ} {w : ℝ}
  (w0 : 0 ≤ w) (row : ∀ (k : ι), ∑ i, ‖c k i‖ ≤ w) (col : ∀ (i : ι), ∑ k, ‖c k i‖ ≤ w) :
  PhyslibColdAtoms.Scattering.Band c w
```

Hypotheses:

- `w0 : 0 ≤ w`
- `row : ∀ (k : ι), ∑ i, ‖c k i‖ ≤ w`
- `col : ∀ (i : ι), ∑ k, ‖c k i‖ ≤ w`

### `PhyslibColdAtoms.Scattering.band_flip`

```lean
theorem PhyslibColdAtoms.Scattering.band_flip.{u_1} {ι : Type u_1} [Fintype ι] {c : ι → ι → ℂ} {w : ℝ}
  (w0 : 0 ≤ w) (row : ∀ (k : ι), ∑ i, ‖c k i‖ ≤ w) (col : ∀ (i : ι), ∑ k, ‖c k i‖ ≤ w) :
  PhyslibColdAtoms.Scattering.Band (fun i k => (starRingEnd ℂ) (c k i)) w
```

Hypotheses:

- `w0 : 0 ≤ w`
- `row : ∀ (k : ι), ∑ i, ‖c k i‖ ≤ w`
- `col : ∀ (i : ι), ∑ k, ‖c k i‖ ≤ w`

### `PhyslibColdAtoms.Scattering.Band.norm_le`

```lean
theorem PhyslibColdAtoms.Scattering.Band.norm_le.{u_1} {ι : Type u_1} [Fintype ι] {c : ι → ι → ℂ} {w : ℝ}
  (h : PhyslibColdAtoms.Scattering.Band c w) {q : ι → ι → ℂ} {r : ℝ} (a : ι → ℂ)
  (hq : ∀ (k i : ι), ‖q k i * a i‖ ≤ r * (‖c k i‖ * ‖a i‖)) (r0 : 0 ≤ r) :
  ‖PhyslibColdAtoms.Scattering.vec fun k => ∑ i, q k i * a i‖ ≤
    r * w * ‖PhyslibColdAtoms.Scattering.vec a‖
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Band c w`
- `hq : ∀ (k i : ι), ‖q k i * a i‖ ≤ r * (‖c k i‖ * ‖a i‖)`
- `r0 : 0 ≤ r`

### `PhyslibColdAtoms.Scattering.follow`

**The amplitude of the far states**, which follow the near ones.

```lean
def PhyslibColdAtoms.Scattering.follow.{u_1} {ι : Type u_1} [Fintype ι] (D : ℝ) (E : ι → ℝ)
  (c : ι → ι → ℂ) (s : ℝ) (y : ι → ℂ) (k : ι) : ℂ
```

Definition:

```lean
noncomputable def follow (D : ℝ) (E : ι → ℝ) (c : ι → ι → ℂ) (s : ℝ) (y : ι → ℂ) (k : ι) : ℂ := (D : ℂ)⁻¹ * ∑ i, c k i * ph (s * (E k - E i)) * y i
```

### `PhyslibColdAtoms.Scattering.norm_follow_le`

```lean
theorem PhyslibColdAtoms.Scattering.norm_follow_le.{u_1} {ι : Type u_1} [Fintype ι] {D w : ℝ} (hD : 0 < D)
  (E : ι → ℝ) {c : ι → ι → ℂ} (h : PhyslibColdAtoms.Scattering.Band c w) (s : ℝ) (y : ι → ℂ) :
  ‖PhyslibColdAtoms.Scattering.vec (PhyslibColdAtoms.Scattering.follow D E c s y)‖ ≤
    w / D * ‖PhyslibColdAtoms.Scattering.vec y‖
```

Hypotheses:

- `hD : 0 < D`
- `h : PhyslibColdAtoms.Scattering.Band c w`

### `PhyslibColdAtoms.Scattering.twoSteps`

**Two steps over the far states**: what the light does to the near states when the far ones follow them.

```lean
def PhyslibColdAtoms.Scattering.twoSteps.{u_1} {ι : Type u_1} [Fintype ι] (D : ℝ) (E : ι → ℝ)
  (c : ι → ι → ℂ) (s : ℝ) (y : ι → ℂ) (i : ι) : ℂ
```

Definition:

```lean
noncomputable def twoSteps (D : ℝ) (E : ι → ℝ) (c : ι → ι → ℂ) (s : ℝ) (y : ι → ℂ) (i : ι) : ℂ := -Complex.I * ∑ j, conj (c j i) * ph (s * (E i - E j)) * follow D E c s y j
```

### `PhyslibColdAtoms.Scattering.follow_add`

```lean
theorem PhyslibColdAtoms.Scattering.follow_add.{u_1} {ι : Type u_1} [Fintype ι] (D : ℝ) (E : ι → ℝ)
  (c : ι → ι → ℂ) (s : ℝ) (y z : ι → ℂ) (k : ι) :
  PhyslibColdAtoms.Scattering.follow D E c s (y + z) k =
    PhyslibColdAtoms.Scattering.follow D E c s y k + PhyslibColdAtoms.Scattering.follow D E c s z k
```

### `PhyslibColdAtoms.Scattering.twoSteps_add`

```lean
theorem PhyslibColdAtoms.Scattering.twoSteps_add.{u_1} {ι : Type u_1} [Fintype ι] (D : ℝ) (E : ι → ℝ)
  (c : ι → ι → ℂ) (s : ℝ) (y z : ι → ℂ) (i : ι) :
  PhyslibColdAtoms.Scattering.twoSteps D E c s (y + z) i =
    PhyslibColdAtoms.Scattering.twoSteps D E c s y i +
      PhyslibColdAtoms.Scattering.twoSteps D E c s z i
```

### `PhyslibColdAtoms.Scattering.norm_twoSteps_le`

```lean
theorem PhyslibColdAtoms.Scattering.norm_twoSteps_le.{u_1} {ι : Type u_1} [Fintype ι] {D w : ℝ} (hD : 0 < D)
  (w0 : 0 ≤ w) (E : ι → ℝ) {c : ι → ι → ℂ} (h : PhyslibColdAtoms.Scattering.Band c w)
  (h' : PhyslibColdAtoms.Scattering.Band (fun i k => (starRingEnd ℂ) (c k i)) w) (s : ℝ)
  (y : ι → ℂ) :
  ‖PhyslibColdAtoms.Scattering.vec (PhyslibColdAtoms.Scattering.twoSteps D E c s y)‖ ≤
    w ^ 2 / D * ‖PhyslibColdAtoms.Scattering.vec y‖
```

Hypotheses:

- `hD : 0 < D`
- `w0 : 0 ≤ w`
- `h : PhyslibColdAtoms.Scattering.Band c w`
- `h' : PhyslibColdAtoms.Scattering.Band (fun i k => (starRingEnd ℂ) (c k i)) w`

### `PhyslibColdAtoms.Scattering.twoSteps_eq`

Two steps, with the sum over the far states first.

```lean
theorem PhyslibColdAtoms.Scattering.twoSteps_eq.{u_1} {ι : Type u_1} [Fintype ι] (D : ℝ) (E : ι → ℝ)
  (c : ι → ι → ℂ) (s : ℝ) (y : ι → ℂ) (i : ι) :
  PhyslibColdAtoms.Scattering.twoSteps D E c s y i =
    -Complex.I *
      ∑ l,
        ((↑D)⁻¹ * ∑ j, (starRingEnd ℂ) (c j i) * c j l) *
            PhyslibQuantumMechanics.Bragg.ph (s * (E i - E l)) *
          y l
```

### `PhyslibColdAtoms.Scattering.lightRate`

What the light does to all states.

```lean
def PhyslibColdAtoms.Scattering.lightRate.{u_1} {ι : Type u_1} [Fintype ι] (E : ι → ℝ) (c : ι → ι → ℂ)
  (s : ℝ) (a : ι → ℂ) (i : ι) : ℂ
```

Definition:

```lean
noncomputable def lightRate (E : ι → ℝ) (c : ι → ι → ℂ) (s : ℝ) (a : ι → ℂ) (i : ι) : ℂ := -Complex.I * ∑ j, (c i j + conj (c j i)) * ph (s * (E i - E j)) * a j
```

### `PhyslibColdAtoms.Scattering.re_inner_lightRate`

```lean
theorem PhyslibColdAtoms.Scattering.re_inner_lightRate.{u_1} {ι : Type u_1} [Fintype ι] (E : ι → ℝ)
  (c : ι → ι → ℂ) (s : ℝ) (a : ι → ℂ) :
  (inner ℂ (PhyslibColdAtoms.Scattering.vec a)
        (PhyslibColdAtoms.Scattering.vec (PhyslibColdAtoms.Scattering.lightRate E c s a))).re =
    0
```

### `PhyslibColdAtoms.Scattering.lightRate_sub`

```lean
theorem PhyslibColdAtoms.Scattering.lightRate_sub.{u_1} {ι : Type u_1} [Fintype ι] (E : ι → ℝ)
  (c : ι → ι → ℂ) (s : ℝ) (a b : ι → ℂ) :
  PhyslibColdAtoms.Scattering.lightRate E c s (a - b) =
    PhyslibColdAtoms.Scattering.lightRate E c s a - PhyslibColdAtoms.Scattering.lightRate E c s b
```

### `PhyslibColdAtoms.Scattering.lag`

What `follow` misses: the slopes of the couplings and of the near states, and the spread `E k - E i + D` of the energies.

```lean
def PhyslibColdAtoms.Scattering.lag.{u_1} {ι : Type u_1} [Fintype ι] (D : ℝ) (E : ι → ℝ)
  (c c' : ι → ι → ℂ) (s : ℝ) (y y' : ι → ℂ) (k : ι) : ℂ
```

Definition:

```lean
noncomputable def lag (D : ℝ) (E : ι → ℝ) (c c' : ι → ι → ℂ) (s : ℝ) (y y' : ι → ℂ) (k : ι) : ℂ :=
  (D : ℂ)⁻¹ * ∑ i, ((c' k i * ph (s * (E k - E i)) + Complex.I * (E k - E i + D : ℝ) * (c k i * ph (s * (E k - E i)))) * y i + c k i * ph (s * (E k - E i)) * y' i)
```

### `PhyslibColdAtoms.Scattering.hasDerivWithinAt_follow`

The slope of `follow` in time.

```lean
theorem PhyslibColdAtoms.Scattering.hasDerivWithinAt_follow.{u_1} {ι : Type u_1} [Fintype ι] {D : ℝ}
  (D0 : D ≠ 0) (E : ι → ℝ) {c c' : ℝ → ι → ι → ℂ} {y : ℝ → ι → ℂ} {y' : ι → ℂ} {s : ℝ}
  (dc : ∀ (k i : ι), HasDerivAt (fun s => c s k i) (c' s k i) s)
  (dy : HasDerivWithinAt y y' (Set.Ici s) s) :
  HasDerivWithinAt (fun s => PhyslibColdAtoms.Scattering.follow D E (c s) s (y s))
    (fun k =>
      PhyslibColdAtoms.Scattering.lag D E (c s) (c' s) s (y s) y' k -
        Complex.I * ∑ i, c s k i * PhyslibQuantumMechanics.Bragg.ph (s * (E k - E i)) * y s i)
    (Set.Ici s) s
```

Hypotheses:

- `D0 : D ≠ 0`
- `dc : ∀ (k i : ι), HasDerivAt (fun s => c s k i) (c' s k i) s`
- `dy : HasDerivWithinAt y y' (Set.Ici s) s`

### `PhyslibColdAtoms.Scattering.norm_lag_le`

```lean
theorem PhyslibColdAtoms.Scattering.norm_lag_le.{u_1} {ι : Type u_1} [Fintype ι] {D w w' ν : ℝ} (hD : 0 < D)
  {E : ι → ℝ} {c c' : ι → ι → ℂ} (h : PhyslibColdAtoms.Scattering.Band c w)
  (h' : PhyslibColdAtoms.Scattering.Band c' w') (ν0 : 0 ≤ ν) (s : ℝ) {y : ι → ℂ} (y' : ι → ℂ)
  (hν : ∀ (k i : ι), c k i ≠ 0 → y i ≠ 0 → |E k - E i + D| ≤ ν) :
  ‖PhyslibColdAtoms.Scattering.vec (PhyslibColdAtoms.Scattering.lag D E c c' s y y')‖ ≤
    ((w' + ν * w) * ‖PhyslibColdAtoms.Scattering.vec y‖ +
        w * ‖PhyslibColdAtoms.Scattering.vec y'‖) /
      D
```

Hypotheses:

- `hD : 0 < D`
- `h : PhyslibColdAtoms.Scattering.Band c w`
- `h' : PhyslibColdAtoms.Scattering.Band c' w'`
- `ν0 : 0 ≤ ν`
- `hν : ∀ (k i : ι), c k i ≠ 0 → y i ≠ 0 → |E k - E i + D| ≤ ν`

### `PhyslibColdAtoms.Scattering.through`

Further couplings `K` between the states.

```lean
def PhyslibColdAtoms.Scattering.through.{u_1} {ι : Type u_1} [Fintype ι] (K : ι → ι → ℂ) (a : ι → ℂ)
  (i : ι) : ℂ
```

Definition:

```lean
noncomputable def through (K : ι → ι → ℂ) (a : ι → ℂ) (i : ι) : ℂ := -Complex.I * ∑ j, K i j * a j
```

### `PhyslibColdAtoms.Scattering.through_sub`

```lean
theorem PhyslibColdAtoms.Scattering.through_sub.{u_1} {ι : Type u_1} [Fintype ι] (K : ι → ι → ℂ)
  (a b : ι → ℂ) :
  PhyslibColdAtoms.Scattering.through K (a - b) =
    PhyslibColdAtoms.Scattering.through K a - PhyslibColdAtoms.Scattering.through K b
```

### `PhyslibColdAtoms.Scattering.through_add`

```lean
theorem PhyslibColdAtoms.Scattering.through_add.{u_1} {ι : Type u_1} [Fintype ι] (K : ι → ι → ℂ)
  (a b : ι → ℂ) :
  PhyslibColdAtoms.Scattering.through K (a + b) =
    PhyslibColdAtoms.Scattering.through K a + PhyslibColdAtoms.Scattering.through K b
```

### `PhyslibColdAtoms.Scattering.elimination`

**States far from resonance follow the others.** `far` are the far states, and `c k i` is the coupling of a near state `i` to a far one `k`, with the slope `c'` in time. The energy of the far states is `D` below the others, up to
`ν`. Further couplings `K` may take the far states anywhere, but only at the rate `b`, and they don't touch the states in the guess. `f` solves the equation of motion from a start in the near states. `y` is a guess for the near states with the same start, and solves the equation in which the far states are put in as `follow`, up to `r`. Then `f` stays near `y`. The rate `b` enters like a spread of the energies.

```lean
theorem PhyslibColdAtoms.Scattering.elimination.{u_1} {ι : Type u_1} [Fintype ι] {far : ι → Prop}
  {c c' : ℝ → ι → ι → ℂ} {E : ι → ℝ} {D w w' ν R N N' s₀ s₁ : ℝ} (hD : 0 < D) (hs : s₀ ≤ s₁)
  (hc : ∀ (s : ℝ) (k i : ι), c s k i ≠ 0 → far k ∧ ¬far i)
  (dc : ∀ s ∈ Set.Icc s₀ s₁, ∀ (k i : ι), HasDerivAt (fun s => c s k i) (c' s k i) s)
  (bc : ∀ s ∈ Set.Icc s₀ s₁, PhyslibColdAtoms.Scattering.Band (c s) w)
  (bc' : ∀ s ∈ Set.Icc s₀ s₁, PhyslibColdAtoms.Scattering.Band (c' s) w') (w0 : 0 ≤ w)
  (w0' : 0 ≤ w') (ν0 : 0 ≤ ν) {K : ℝ → ι → ι → ℂ} {b : ℝ} (b0 : 0 ≤ b)
  (sK : ∀ (s : ℝ) (i j : ι), (starRingEnd ℂ) (K s i j) = K s j i)
  (hK :
    ∀ s ∈ Set.Ico s₀ s₁,
      ∀ (x : ι → ℂ),
        (∀ (k : ι), (∀ (i : ι), c s k i = 0) → x k = 0) →
          ‖PhyslibColdAtoms.Scattering.vec (PhyslibColdAtoms.Scattering.through (K s) x)‖ ≤
            b * ‖PhyslibColdAtoms.Scattering.vec x‖)
  {f : ℝ → ι → ℂ} (cf : ContinuousOn f (Set.Icc s₀ s₁))
  (df :
    ∀ s ∈ Set.Ico s₀ s₁,
      HasDerivWithinAt f
        (PhyslibColdAtoms.Scattering.lightRate E (c s) s (f s) +
          PhyslibColdAtoms.Scattering.through (K s) (f s))
        (Set.Ici s) s)
  {y y' r : ℝ → ι → ℂ} (cy : ContinuousOn y (Set.Icc s₀ s₁))
  (dy : ∀ s ∈ Set.Ico s₀ s₁, HasDerivWithinAt y (y' s) (Set.Ici s) s)
  (y0 : ∀ (s : ℝ) (i : ι), far i → y s i = 0) (yK : ∀ (s : ℝ) (i j : ι), K s i j * y s j = 0)
  (start : f s₀ = y s₀)
  (hy' :
    ∀ s ∈ Set.Ico s₀ s₁,
      ∀ (i : ι), y' s i = PhyslibColdAtoms.Scattering.twoSteps D E (c s) s (y s) i + r s i)
  (hr : ∀ s ∈ Set.Ico s₀ s₁, ‖PhyslibColdAtoms.Scattering.vec (r s)‖ ≤ R)
  (hν : ∀ s ∈ Set.Icc s₀ s₁, ∀ (k i : ι), c s k i ≠ 0 → y s i ≠ 0 → |E k - E i + D| ≤ ν)
  (hN : ∀ s ∈ Set.Icc s₀ s₁, ‖PhyslibColdAtoms.Scattering.vec (y s)‖ ≤ N)
  (hN' : ∀ s ∈ Set.Ico s₀ s₁, ‖PhyslibColdAtoms.Scattering.vec (y' s)‖ ≤ N') :
  ‖PhyslibColdAtoms.Scattering.vec (f s₁) - PhyslibColdAtoms.Scattering.vec (y s₁)‖ ≤
    2 * (w / D * N) + (s₁ - s₀) * (R + ((w' + (ν + b) * w) * N + w * N') / D)
```

Hypotheses:

- `hD : 0 < D`
- `hs : s₀ ≤ s₁`
- `hc : ∀ (s : ℝ) (k i : ι), c s k i ≠ 0 → far k ∧ ¬far i`
- `dc : ∀ s ∈ Set.Icc s₀ s₁, ∀ (k i : ι), HasDerivAt (fun s => c s k i) (c' s k i) s`
- `bc : ∀ s ∈ Set.Icc s₀ s₁, PhyslibColdAtoms.Scattering.Band (c s) w`
- `bc' : ∀ s ∈ Set.Icc s₀ s₁, PhyslibColdAtoms.Scattering.Band (c' s) w'`
- `w0 : 0 ≤ w`
- `w0' : 0 ≤ w'`
- `ν0 : 0 ≤ ν`
- `b0 : 0 ≤ b`
- `sK : ∀ (s : ℝ) (i j : ι), (starRingEnd ℂ) (K s i j) = K s j i`
- `hK : ∀ s ∈ Set.Ico s₀ s₁, ∀ (x : ι → ℂ), (∀ (k : ι), (∀ (i : ι), c s k i = 0) → x k = 0) → ‖PhyslibColdAtoms.Scattering.vec (PhyslibColdAtoms.Scattering.through (K s) x)‖ ≤ b * ‖PhyslibColdAtoms.Scattering.vec x‖`
- `cf : ContinuousOn f (Set.Icc s₀ s₁)`
- `df : ∀ s ∈ Set.Ico s₀ s₁, HasDerivWithinAt f (PhyslibColdAtoms.Scattering.lightRate E (c s) s (f s) + PhyslibColdAtoms.Scattering.through (K s) (f s)) (Set.Ici s) s`
- `cy : ContinuousOn y (Set.Icc s₀ s₁)`
- `dy : ∀ s ∈ Set.Ico s₀ s₁, HasDerivWithinAt y (y' s) (Set.Ici s) s`
- `y0 : ∀ (s : ℝ) (i : ι), far i → y s i = 0`
- `yK : ∀ (s : ℝ) (i j : ι), K s i j * y s j = 0`
- `start : f s₀ = y s₀`
- `hy' : ∀ s ∈ Set.Ico s₀ s₁, ∀ (i : ι), y' s i = PhyslibColdAtoms.Scattering.twoSteps D E (c s) s (y s) i + r s i`
- `hr : ∀ s ∈ Set.Ico s₀ s₁, ‖PhyslibColdAtoms.Scattering.vec (r s)‖ ≤ R`
- `hν : ∀ s ∈ Set.Icc s₀ s₁, ∀ (k i : ι), c s k i ≠ 0 → y s i ≠ 0 → |E k - E i + D| ≤ ν`
- `hN : ∀ s ∈ Set.Icc s₀ s₁, ‖PhyslibColdAtoms.Scattering.vec (y s)‖ ≤ N`
- `hN' : ∀ s ∈ Set.Ico s₀ s₁, ‖PhyslibColdAtoms.Scattering.vec (y' s)‖ ≤ N'`
