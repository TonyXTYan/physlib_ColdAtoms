# Axial recoil for polarised emission

Module `PhyslibColdAtoms.Trap.DipoleRecoil`, source [`PhyslibColdAtoms/Trap/DipoleRecoil.lean`](../../../PhyslibColdAtoms/Trap/DipoleRecoil.lean).

## Overview

With the quantisation axis along the recoil coordinate, let x be the
emission cosine. The π density is 3(1−x²)/4 and the σ density for either
helicity is 3(1+x²)/8. The corresponding three-angle laws put mass 1/10
and 1/5 respectively at each endpoint. A channel's total rate is set
separately from its conditional direction law.

## Key results

* `dipole_moments` evaluates the continuous average through degree four.
* `dipole_error` compares the continuous and discrete laws. The error
  coefficient is 2/7 for π and 23/35 for σ.
* `dipole_record_error` propagates the bound over a finite record.
* `Model.polarised` implements independent choices of the two patterns for
  bright decay, shelving and return, even at momentum boundaries.

## Hypotheses

The normalised free dipole patterns are physical inputs. If the decay
rates are engineered, keeping the same conditional angular patterns
is an additional assumption. A return with another mechanism can use
a different transition table. The error estimate requires the stated
cubic control of the angular response.

### `PhyslibColdAtoms.Doppler.Recoil.dipoleDensity`

True selects π and false selects either circular component.

```lean
def PhyslibColdAtoms.Doppler.Recoil.dipoleDensity (πBranch : Bool) (x : ℝ) : ℝ
```

Definition:

```lean
def dipoleDensity (πBranch : Bool) (x : ℝ) : ℝ :=
  if πBranch then 3 * (1 - x^2) / 4 else 3 * (1 + x^2) / 8
```

### `PhyslibColdAtoms.Doppler.Recoil.dipole_nonneg`

Both dipole densities are nonnegative for physical cosines.

```lean
theorem PhyslibColdAtoms.Doppler.Recoil.dipole_nonneg (p : Bool) {x : ℝ} (hx : x ∈ Set.Icc (-1) 1) :
  0 ≤ PhyslibColdAtoms.Doppler.Recoil.dipoleDensity p x
```

Hypotheses:

- `hx : x ∈ Set.Icc (-1) 1`

### `PhyslibColdAtoms.Doppler.Recoil.dipole`

Continuous conditional average on one dipole branch.

```lean
def PhyslibColdAtoms.Doppler.Recoil.dipole (p : Bool) (f : ℝ → ℝ) : ℝ
```

Definition:

```lean
def dipole (p : Bool) (f : ℝ → ℝ) : ℝ :=
  ∫ x in (-1:ℝ)..1, dipoleDensity p x * f x
```

### `PhyslibColdAtoms.Doppler.Recoil.secondCosine`

The mean square cosine, also the combined mass at both endpoints.

```lean
def PhyslibColdAtoms.Doppler.Recoil.secondCosine (p : Bool) : ℝ
```

Definition:

```lean
def secondCosine (p : Bool) : ℝ := if p then 1/5 else 2/5
```

### `PhyslibColdAtoms.Doppler.Recoil.fourthCosine`

Squared second moment and fourth moment are distinct.

```lean
def PhyslibColdAtoms.Doppler.Recoil.fourthCosine (p : Bool) : ℝ
```

Definition:

```lean
def fourthCosine (p : Bool) : ℝ := if p then 3/35 else 9/35
```

### `PhyslibColdAtoms.Doppler.Recoil.dipoleGrid`

Three-point response for one branch.

```lean
def PhyslibColdAtoms.Doppler.Recoil.dipoleGrid (p : Bool) (f : ℝ → ℝ) : ℝ
```

Definition:

```lean
def dipoleGrid (p : Bool) (f : ℝ → ℝ) : ℝ :=
  secondCosine p / 2 * f (-1) + (1 - secondCosine p) * f 0 + secondCosine p / 2 * f 1
```

### `PhyslibColdAtoms.Doppler.Recoil.dipole_moments`

Integration gives normalisation and the first four moments of each
pattern. The two odd moments vanish.

```lean
theorem PhyslibColdAtoms.Doppler.Recoil.dipole_moments (p : Bool) (a b c d e : ℝ) :
  (PhyslibColdAtoms.Doppler.Recoil.dipole p fun x =>
      a + b * x + c * x ^ 2 + d * x ^ 3 + e * x ^ 4) =
    a + c * PhyslibColdAtoms.Doppler.Recoil.secondCosine p +
      e * PhyslibColdAtoms.Doppler.Recoil.fourthCosine p
```

### `PhyslibColdAtoms.Doppler.Recoil.dipole_normalised`

Both choices of the continuous emission pattern are probability laws.

```lean
theorem PhyslibColdAtoms.Doppler.Recoil.dipole_normalised (p : Bool) :
  (PhyslibColdAtoms.Doppler.Recoil.dipole p fun x => 1) = 1
```

### `PhyslibColdAtoms.Doppler.Recoil.dipole_error`

Bound on the one-step angular discretisation. Each law integrates
the same cubic. Their fourth moments bound the two remainder terms.

```lean
theorem PhyslibColdAtoms.Doppler.Recoil.dipole_error {f : ℝ → ℝ} {R : ℝ} (p : Bool)
  (hf : PhyslibColdAtoms.Doppler.Recoil.CubicControl f R) :
  |PhyslibColdAtoms.Doppler.Recoil.dipole p f - PhyslibColdAtoms.Doppler.Recoil.dipoleGrid p f| ≤
    (PhyslibColdAtoms.Doppler.Recoil.secondCosine p +
        PhyslibColdAtoms.Doppler.Recoil.fourthCosine p) *
      R
```

Hypotheses:

- `hf : PhyslibColdAtoms.Doppler.Recoil.CubicControl f R`

### `PhyslibColdAtoms.Doppler.Recoil.dipole_record_error`

The branch may depend on the remaining horizon and the entire
record so far. Use the larger of the two error constants at each step.
As in `record_error`, the common conditional update must be non-expansive.

```lean
theorem PhyslibColdAtoms.Doppler.Recoil.dipole_record_error.{u_1} {S : Type u_1} {V W : ℕ → S → ℝ}
  {F G : ℕ → S → ℝ → ℝ} {K q : ℝ} (p : ℕ → S → Bool) (hK : 0 ≤ K) (h₀ : ∀ (s : S), V 0 s = W 0 s)
  (hv : ∀ (n : ℕ) (s : S), V (n + 1) s = PhyslibColdAtoms.Doppler.Recoil.dipole (p n s) (F n s))
  (hw : ∀ (n : ℕ) (s : S), W (n + 1) s = PhyslibColdAtoms.Doppler.Recoil.dipoleGrid (p n s) (G n s))
  (hc : ∀ (n : ℕ) (s : S), PhyslibColdAtoms.Doppler.Recoil.CubicControl (F n s) (K * q ^ 4))
  (hs :
    ∀ (n : ℕ) (B : ℝ),
      (∀ (s : S), |V n s - W n s| ≤ B) → ∀ (s : S), ∀ x ∈ Set.Icc (-1) 1, |F n s x - G n s x| ≤ B)
  (m : ℕ) (s : S) : |V m s - W m s| ≤ ↑m * (23 / 35 * (K * q ^ 4))
```

Hypotheses:

- `hK : 0 ≤ K`
- `h₀ : ∀ (s : S), V 0 s = W 0 s`
- `hv : ∀ (n : ℕ) (s : S), V (n + 1) s = PhyslibColdAtoms.Doppler.Recoil.dipole (p n s) (F n s)`
- `hw : ∀ (n : ℕ) (s : S), W (n + 1) s = PhyslibColdAtoms.Doppler.Recoil.dipoleGrid (p n s) (G n s)`
- `hc : ∀ (n : ℕ) (s : S), PhyslibColdAtoms.Doppler.Recoil.CubicControl (F n s) (K * q ^ 4)`
- `hs : ∀ (n : ℕ) (B : ℝ), (∀ (s : S), |V n s - W n s| ≤ B) → ∀ (s : S), ∀ x ∈ Set.Icc (-1) 1, |F n s x - G n s x| ≤ B`

### `PhyslibColdAtoms.Doppler.Recoil.dipole_budget_152`

Error for up to 152 dipole recoils with the indicated uniform
fourth-order control. This does not include a count truncation error.

```lean
theorem PhyslibColdAtoms.Doppler.Recoil.dipole_budget_152 {K q : ℝ} (hK : K ≤ 1000000)
  (hq : |q| ≤ 1 / 4500) : 152 * (23 / 35 * (K * q ^ 4)) < 1 / 4000000
```

Hypotheses:

- `hK : K ≤ 1000000`
- `hq : |q| ≤ 1 / 4500`

### `PhyslibColdAtoms.Doppler.ShelvingMotion.Model.polarised`

At each source label and for each channel the three slots give the
destinations for cosines −1, 0 and 1 respectively. True selects π.

```lean
def PhyslibColdAtoms.Doppler.ShelvingMotion.Model.polarised {σ : Type} [Fintype σ] [DecidableEq σ]
  (shift : σ → ℝ) (next : Fin 3 → σ → Fin 3 → σ) (piBranch : Fin 3 → Bool) :
  PhyslibColdAtoms.Doppler.ShelvingMotion.Model σ
```

Definition:

```lean
def Model.polarised {σ : Type} [Fintype σ] [DecidableEq σ] (shift : σ → ℝ)
    (next : Fin 3 → σ → Fin 3 → σ) (piBranch : Fin 3 → Bool) : Model σ where
  shift := shift
  step c i j := (if next c i 0 = j then secondCosine (piBranch c)/2 else 0) +
    (if next c i 1 = j then 1-secondCosine (piBranch c) else 0) +
    (if next c i 2 = j then secondCosine (piBranch c)/2 else 0)
  pos c i j := by unfold secondCosine; split_ifs <;> norm_num
  row c i := by
    simp [Finset.sum_add_distrib]
    ring
```

### `PhyslibColdAtoms.Doppler.ShelvingMotion.polarised_average`

Averaging a score against the momentum transition table gives the
corresponding three-direction quadrature, including coincident labels.

```lean
theorem PhyslibColdAtoms.Doppler.ShelvingMotion.polarised_average {σ : Type} [Fintype σ] [DecidableEq σ]
  (shift : σ → ℝ) (next : Fin 3 → σ → Fin 3 → σ) (piBranch : Fin 3 → Bool) (c : Fin 3) (i : σ)
  (v : σ → ℝ) :
  ∑ j,
      (PhyslibColdAtoms.Doppler.ShelvingMotion.Model.polarised shift next piBranch).step c i j *
        v j =
    PhyslibColdAtoms.Doppler.Recoil.secondCosine (piBranch c) / 2 * v (next c i 0) +
        (1 - PhyslibColdAtoms.Doppler.Recoil.secondCosine (piBranch c)) * v (next c i 1) +
      PhyslibColdAtoms.Doppler.Recoil.secondCosine (piBranch c) / 2 * v (next c i 2)
```
