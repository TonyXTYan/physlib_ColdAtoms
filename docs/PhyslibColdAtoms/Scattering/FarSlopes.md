# The partial waves far away as smooth functions of the energy

Module `PhyslibColdAtoms.Scattering.FarSlopes`, source [`PhyslibColdAtoms/Scattering/FarSlopes.lean`](../../../PhyslibColdAtoms/Scattering/FarSlopes.lean).

## Overview

Along the tail the two factors `A` and `B` of a partial wave obey a linear integral equation (`VolterraSlopes`) with the kernel
`U(r)/k` times products of the free waves at `kr` (`TailKernel`), and they start from the wave at a fixed distance
(`EnergySlopes`). So their limits far away, and with them the amplitude of each partial wave, have two slopes in the wave number.

## Key results

* `LongTail.tailOp` : the kernel; `LongTail.tailOp_slopes` : the bounds of its slopes.
* `LongTail.farValue_eq` : the limits of the two factors as the value far away of the integral equation.
* `LongTail.contDiffAt_partialAmplitude` : **`f_l(k)` has two continuous slopes** for `k > 0`.

## Hypotheses

The potential is bounded outside the core and `|U| ≤ D/r⁶` from some distance on.

## A. Products of free waves

### `PhyslibColdAtoms.Scattering.freeCoeff`

The factor of the equation `g'' = (l(l+1)/x² - 1) g` of the free waves.

```lean
def PhyslibColdAtoms.Scattering.freeCoeff (l : ℕ) (x : ℝ) : ℝ
```

Definition:

```lean
noncomputable def freeCoeff (l : ℕ) (x : ℝ) : ℝ := l * (l + 1) / x ^ 2 - 1
```

### `PhyslibColdAtoms.Scattering.IsFree`

A solution of the equation of the free waves, with its slope.

```lean
structure PhyslibColdAtoms.Scattering.IsFree (l : ℕ) (g g' : ℝ → ℝ) : Prop
```

Definition:

```lean
structure IsFree (l : ℕ) (g g' : ℝ → ℝ) : Prop where
  d₁ : ∀ x, 0 < x → HasDerivAt g (g' x) x
  d₂ : ∀ x, 0 < x → HasDerivAt g' (freeCoeff l x * g x) x
```

### `PhyslibColdAtoms.Scattering.isFree_freeS`

```lean
theorem PhyslibColdAtoms.Scattering.isFree_freeS (l : ℕ) :
  PhyslibColdAtoms.Scattering.IsFree l (PhyslibColdAtoms.Scattering.freeS l)
    (PhyslibColdAtoms.Scattering.freeS' l)
```

### `PhyslibColdAtoms.Scattering.isFree_freeC`

```lean
theorem PhyslibColdAtoms.Scattering.isFree_freeC (l : ℕ) :
  PhyslibColdAtoms.Scattering.IsFree l (PhyslibColdAtoms.Scattering.freeC l)
    (PhyslibColdAtoms.Scattering.freeC' l)
```

### `PhyslibColdAtoms.Scattering.hasDerivAt_freeCoeff`

```lean
theorem PhyslibColdAtoms.Scattering.hasDerivAt_freeCoeff (l : ℕ) {x : ℝ} (hx : 0 < x) :
  HasDerivAt (PhyslibColdAtoms.Scattering.freeCoeff l) (-(2 * (↑l * (↑l + 1)) / x ^ 3)) x
```

Hypotheses:

- `hx : 0 < x`

### `PhyslibColdAtoms.Scattering.IsFree.prod₁`

```lean
theorem PhyslibColdAtoms.Scattering.IsFree.prod₁ {l : ℕ} {g g' h h' : ℝ → ℝ}
  (hg : PhyslibColdAtoms.Scattering.IsFree l g g') (hh : PhyslibColdAtoms.Scattering.IsFree l h h')
  {x : ℝ} (hx : 0 < x) : HasDerivAt (fun x => g x * h x) (g' x * h x + g x * h' x) x
```

Hypotheses:

- `hg : PhyslibColdAtoms.Scattering.IsFree l g g'`
- `hh : PhyslibColdAtoms.Scattering.IsFree l h h'`
- `hx : 0 < x`

### `PhyslibColdAtoms.Scattering.IsFree.prod₂`

```lean
theorem PhyslibColdAtoms.Scattering.IsFree.prod₂ {l : ℕ} {g g' h h' : ℝ → ℝ}
  (hg : PhyslibColdAtoms.Scattering.IsFree l g g') (hh : PhyslibColdAtoms.Scattering.IsFree l h h')
  {x : ℝ} (hx : 0 < x) :
  HasDerivAt (fun x => g' x * h x + g x * h' x)
    (2 * PhyslibColdAtoms.Scattering.freeCoeff l x * (g x * h x) + 2 * (g' x * h' x)) x
```

Hypotheses:

- `hg : PhyslibColdAtoms.Scattering.IsFree l g g'`
- `hh : PhyslibColdAtoms.Scattering.IsFree l h h'`
- `hx : 0 < x`

### `PhyslibColdAtoms.Scattering.IsFree.prod₃`

```lean
theorem PhyslibColdAtoms.Scattering.IsFree.prod₃ {l : ℕ} {g g' h h' : ℝ → ℝ}
  (hg : PhyslibColdAtoms.Scattering.IsFree l g g') (hh : PhyslibColdAtoms.Scattering.IsFree l h h')
  {x : ℝ} (hx : 0 < x) :
  HasDerivAt
    (fun x => 2 * PhyslibColdAtoms.Scattering.freeCoeff l x * (g x * h x) + 2 * (g' x * h' x))
    (2 * -(2 * (↑l * (↑l + 1)) / x ^ 3) * (g x * h x) +
      4 * PhyslibColdAtoms.Scattering.freeCoeff l x * (g' x * h x + g x * h' x))
    x
```

Hypotheses:

- `hg : PhyslibColdAtoms.Scattering.IsFree l g g'`
- `hh : PhyslibColdAtoms.Scattering.IsFree l h h'`
- `hx : 0 < x`

### `PhyslibColdAtoms.Scattering.IsFree.contDiffAt`

```lean
theorem PhyslibColdAtoms.Scattering.IsFree.contDiffAt {l : ℕ} {g g' : ℝ → ℝ}
  (hg : PhyslibColdAtoms.Scattering.IsFree l g g') {x : ℝ} (hx : 0 < x) :
  ContDiffAt ℝ 2 g x ∧ ContDiffAt ℝ 2 g' x
```

Hypotheses:

- `hg : PhyslibColdAtoms.Scattering.IsFree l g g'`
- `hx : 0 < x`

### `PhyslibColdAtoms.Scattering.FreeBound`

One bound for both free waves and their slopes beyond a distance.

```lean
def PhyslibColdAtoms.Scattering.FreeBound (l : ℕ) (x₀ N : ℝ) : Prop
```

Definition:

```lean
def FreeBound (l : ℕ) (x₀ N : ℝ) : Prop := ∀ x, x₀ < x → |freeS l x| ≤ N ∧ |freeC l x| ≤ N ∧ |freeS' l x| ≤ N ∧ |freeC' l x| ≤ N
```

### `PhyslibColdAtoms.Scattering.exists_freeBound`

```lean
theorem PhyslibColdAtoms.Scattering.exists_freeBound (l : ℕ) {x₀ : ℝ} (hx₀ : 0 < x₀) :
  ∃ N, 0 ≤ N ∧ PhyslibColdAtoms.Scattering.FreeBound l x₀ N
```

Hypotheses:

- `hx₀ : 0 < x₀`

### `PhyslibColdAtoms.Scattering.IsFree.kernel_slopes`

**The potential times a product of two free waves** as a smooth function of the wave number.

```lean
theorem PhyslibColdAtoms.Scattering.IsFree.kernel_slopes {l : ℕ} {g g' h h' : ℝ → ℝ}
  (hg : PhyslibColdAtoms.Scattering.IsFree l g g') (hh : PhyslibColdAtoms.Scattering.IsFree l h h')
  {U : ℝ → ℝ} {a D k₀ : ℝ} (hU : Measurable U) (ha : 0 < a)
  (hD : ∀ (s : ℝ), a < s → |U s| ≤ D / s ^ 6) (hk : 0 < k₀) {N N₀ : ℝ}
  (bg : ∀ (x : ℝ), k₀ * a / 2 < x → |g x| ≤ N ∧ |g' x| ≤ N)
  (bh : ∀ (x : ℝ), k₀ * a / 2 < x → |h x| ≤ N ∧ |h' x| ≤ N)
  (cg : ∀ (x : ℝ), k₀ * a < x → |g x| ≤ N₀ ∧ |g' x| ≤ N₀)
  (ch : ∀ (x : ℝ), k₀ * a < x → |h x| ≤ N₀ ∧ |h' x| ≤ N₀)
  (hl : ∀ (x : ℝ), k₀ * a < x → |PhyslibColdAtoms.Scattering.freeCoeff l x| ≤ 1) :
  PhyslibColdAtoms.Scattering.SlopesLe
    (fun k =>
      PhyslibColdAtoms.Scattering.kern a
        (PhyslibColdAtoms.Scattering.piece U 0 (fun x => g x * h x) k))
    k₀ (4 * N₀ ^ 2 * D / a ^ 5) a
```

Hypotheses:

- `hg : PhyslibColdAtoms.Scattering.IsFree l g g'`
- `hh : PhyslibColdAtoms.Scattering.IsFree l h h'`
- `hU : Measurable U`
- `ha : 0 < a`
- `hD : ∀ (s : ℝ), a < s → |U s| ≤ D / s ^ 6`
- `hk : 0 < k₀`
- `bg : ∀ (x : ℝ), k₀ * a / 2 < x → |g x| ≤ N ∧ |g' x| ≤ N`
- `bh : ∀ (x : ℝ), k₀ * a / 2 < x → |h x| ≤ N ∧ |h' x| ≤ N`
- `cg : ∀ (x : ℝ), k₀ * a < x → |g x| ≤ N₀ ∧ |g' x| ≤ N₀`
- `ch : ∀ (x : ℝ), k₀ * a < x → |h x| ≤ N₀ ∧ |h' x| ≤ N₀`
- `hl : ∀ (x : ℝ), k₀ * a < x → |PhyslibColdAtoms.Scattering.freeCoeff l x| ≤ 1`

## B. The kernel for the two factors

### `PhyslibColdAtoms.Scattering.mixSC`

`(A, B) ↦ (A, -B)`.

```lean
def PhyslibColdAtoms.Scattering.mixSC : ℝ × ℝ →L[ℝ] ℝ × ℝ
```

Definition:

```lean
noncomputable def mixSC : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)
```

### `PhyslibColdAtoms.Scattering.mixCC`

`(A, B) ↦ (B, 0)`.

```lean
def PhyslibColdAtoms.Scattering.mixCC : ℝ × ℝ →L[ℝ] ℝ × ℝ
```

Definition:

```lean
noncomputable def mixCC : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0
```

### `PhyslibColdAtoms.Scattering.mixSS`

`(A, B) ↦ (0, -A)`.

```lean
def PhyslibColdAtoms.Scattering.mixSS : ℝ × ℝ →L[ℝ] ℝ × ℝ
```

Definition:

```lean
noncomputable def mixSS : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (-ContinuousLinearMap.fst ℝ ℝ ℝ)
```

### `PhyslibColdAtoms.Scattering.norm_mix_le`

```lean
theorem PhyslibColdAtoms.Scattering.norm_mix_le :
  ‖PhyslibColdAtoms.Scattering.mixSC‖ ≤ 1 ∧
    ‖PhyslibColdAtoms.Scattering.mixCC‖ ≤ 1 ∧ ‖PhyslibColdAtoms.Scattering.mixSS‖ ≤ 1
```

### `PhyslibColdAtoms.Scattering.lift`

A function times a fixed matrix.

```lean
def PhyslibColdAtoms.Scattering.lift (a : ℝ) (M : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
  ↥(MeasureTheory.Lp ℝ 1 (MeasureTheory.volume.restrict (Set.Ioi a))) →L[ℝ]
    ↥(PhyslibColdAtoms.Scattering.Volterra.Kernel (ℝ × ℝ) a)
```

Definition:

```lean
noncomputable def lift (a : ℝ) (M : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) : Lp ℝ 1 (volume.restrict (Ioi a)) →L[ℝ] Kernel (ℝ × ℝ) a :=
  (ContinuousLinearMap.toSpanSingleton ℝ M).compLpL 1 (volume.restrict (Ioi a))
```

### `PhyslibColdAtoms.Scattering.norm_lift_le`

```lean
theorem PhyslibColdAtoms.Scattering.norm_lift_le {a : ℝ} {M : ℝ × ℝ →L[ℝ] ℝ × ℝ} (hM : ‖M‖ ≤ 1)
  (f : ↥(MeasureTheory.Lp ℝ 1 (MeasureTheory.volume.restrict (Set.Ioi a)))) :
  ‖(PhyslibColdAtoms.Scattering.lift a M) f‖ ≤ 1 * ‖f‖
```

Hypotheses:

- `hM : ‖M‖ ≤ 1`

### `PhyslibColdAtoms.Scattering.lift_coe`

```lean
theorem PhyslibColdAtoms.Scattering.lift_coe {a : ℝ} {M : ℝ × ℝ →L[ℝ] ℝ × ℝ}
  (f : ↥(MeasureTheory.Lp ℝ 1 (MeasureTheory.volume.restrict (Set.Ioi a)))) :
  ∀ᵐ (s : ℝ) ∂MeasureTheory.volume.restrict (Set.Ioi a),
    ↑↑((PhyslibColdAtoms.Scattering.lift a M) f) s = ↑↑f s • M
```

### `PhyslibColdAtoms.Scattering.tailOp`

**The kernel** of the integral equation for the two factors.

```lean
def PhyslibColdAtoms.Scattering.tailOp (U : ℝ → ℝ) (l : ℕ) (a k : ℝ) :
  ↥(PhyslibColdAtoms.Scattering.Volterra.Kernel (ℝ × ℝ) a)
```

Definition:

```lean
noncomputable def tailOp (U : ℝ → ℝ) (l : ℕ) (a k : ℝ) : Kernel (ℝ × ℝ) a :=
  k⁻¹ • (lift a mixSC (kern a (piece U 0 (fun x => freeS l x * freeC l x) k)) +
    (lift a mixCC (kern a (piece U 0 (fun x => freeC l x * freeC l x) k)) +
      lift a mixSS (kern a (piece U 0 (fun x => freeS l x * freeS l x) k))))
```

### `PhyslibColdAtoms.Scattering.slopesLe_inv`

`1/k` with the scale `a ≥ 1/k`.

```lean
theorem PhyslibColdAtoms.Scattering.slopesLe_inv {a k₀ : ℝ} (hk : 0 < k₀) (ha : 1 ≤ k₀ * a) :
  PhyslibColdAtoms.Scattering.SlopesLe (fun k => k⁻¹) k₀ (2 / k₀) a
```

Hypotheses:

- `hk : 0 < k₀`
- `ha : 1 ≤ k₀ * a`

### `PhyslibColdAtoms.Scattering.tailOp_slopes`

**The kernel depends smoothly on the wave number.** `N₀` bounds the free waves beyond `k₀a`.

```lean
theorem PhyslibColdAtoms.Scattering.tailOp_slopes {U : ℝ → ℝ} {l : ℕ} {a D k₀ N₀ : ℝ} (hU : Measurable U)
  (ha : 0 < a) (hD : ∀ (s : ℝ), a < s → |U s| ≤ D / s ^ 6) (hk : 0 < k₀) (h1 : 1 ≤ k₀ * a)
  (hN : PhyslibColdAtoms.Scattering.FreeBound l (k₀ * a) N₀)
  (hl : ∀ (x : ℝ), k₀ * a < x → |PhyslibColdAtoms.Scattering.freeCoeff l x| ≤ 1) :
  PhyslibColdAtoms.Scattering.SlopesLe (PhyslibColdAtoms.Scattering.tailOp U l a) k₀
    (96 * N₀ ^ 2 * D / (k₀ * a ^ 5)) a
```

Hypotheses:

- `hU : Measurable U`
- `ha : 0 < a`
- `hD : ∀ (s : ℝ), a < s → |U s| ≤ D / s ^ 6`
- `hk : 0 < k₀`
- `h1 : 1 ≤ k₀ * a`
- `hN : PhyslibColdAtoms.Scattering.FreeBound l (k₀ * a) N₀`
- `hl : ∀ (x : ℝ), k₀ * a < x → |PhyslibColdAtoms.Scattering.freeCoeff l x| ≤ 1`

### `PhyslibColdAtoms.Scattering.tailOp_apply`

The kernel as a function.

```lean
theorem PhyslibColdAtoms.Scattering.tailOp_apply {U : ℝ → ℝ} {l : ℕ} {a D k : ℝ} (hU : Measurable U)
  (ha : 0 < a) (hD : ∀ (s : ℝ), a < s → |U s| ≤ D / s ^ 6) (hk : 0 < k) :
  ∀ᵐ (s : ℝ) ∂MeasureTheory.volume.restrict (Set.Ioi a),
    ∀ (y : ℝ × ℝ),
      (↑↑(PhyslibColdAtoms.Scattering.tailOp U l a k) s) y =
        (U s *
                (y.1 * PhyslibColdAtoms.Scattering.freeS l (k * s) +
                  y.2 * PhyslibColdAtoms.Scattering.freeC l (k * s)) *
              PhyslibColdAtoms.Scattering.freeC l (k * s) /
            k,
          -(U s *
                  (y.1 * PhyslibColdAtoms.Scattering.freeS l (k * s) +
                    y.2 * PhyslibColdAtoms.Scattering.freeC l (k * s)) *
                PhyslibColdAtoms.Scattering.freeS l (k * s) /
              k))
```

Hypotheses:

- `hU : Measurable U`
- `ha : 0 < a`
- `hD : ∀ (s : ℝ), a < s → |U s| ≤ D / s ^ 6`
- `hk : 0 < k`

## C. The limits of the two factors

### `PhyslibColdAtoms.Scattering.LongTail.factorPair`

The two factors of a partial wave.

```lean
def PhyslibColdAtoms.Scattering.LongTail.factorPair (L : PhyslibColdAtoms.Scattering.LongTail) (l : ℕ)
  (k r : ℝ) : ℝ × ℝ
```

Definition:

```lean
noncomputable def factorPair (L : LongTail) (l : ℕ) (k r : ℝ) : ℝ × ℝ := (L.sineFactor l k r, L.cosineFactor l k r)
```

### `PhyslibColdAtoms.Scattering.LongTail.farValue_eq`

**The limits of the two factors** as the value far away of the integral equation.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.farValue_eq {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R k : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hk : 0 < k) (l : ℕ)
  {a : ℝ} (hRa : R ≤ a) (hm : ‖PhyslibColdAtoms.Scattering.tailOp L.U l a k‖ < 1) :
  PhyslibColdAtoms.Scattering.Volterra.farValue (PhyslibColdAtoms.Scattering.tailOp L.U l a k)
      (L.factorPair l k a) =
    (L.farSin l k, L.farCos l k)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hk : 0 < k`
- `hRa : R ≤ a`
- `hm : ‖PhyslibColdAtoms.Scattering.tailOp L.U l a k‖ < 1`

### `PhyslibColdAtoms.Scattering.LongTail.contDiffAt_free_at`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.contDiffAt_free_at {k : ℝ} (l : ℕ) {a : ℝ} (ha : 0 < a)
  (hk : 0 < k) :
  ContDiffAt ℝ 2 (fun k => PhyslibColdAtoms.Scattering.freeS l (k * a)) k ∧
    ContDiffAt ℝ 2 (fun k => PhyslibColdAtoms.Scattering.freeC l (k * a)) k ∧
      ContDiffAt ℝ 2 (fun k => PhyslibColdAtoms.Scattering.freeS' l (k * a)) k ∧
        ContDiffAt ℝ 2 (fun k => PhyslibColdAtoms.Scattering.freeC' l (k * a)) k
```

Hypotheses:

- `ha : 0 < a`
- `hk : 0 < k`

### `PhyslibColdAtoms.Scattering.LongTail.contDiffAt_factorPair`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.contDiffAt_factorPair
  {L : PhyslibColdAtoms.Scattering.LongTail} {R k : ℝ} (hR : L.core < R) (hk : 0 < k) (l : ℕ)
  {a : ℝ} (hRa : R ≤ a) : ContDiffAt ℝ 2 (fun k => L.factorPair l k a) k
```

Hypotheses:

- `hR : L.core < R`
- `hk : 0 < k`
- `hRa : R ≤ a`

### `PhyslibColdAtoms.Scattering.LongTail.contDiffAt_far`

**The limits of the two factors have two continuous slopes in the wave number.**

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.contDiffAt_far {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R k : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hk : 0 < k) (l : ℕ) :
  ContDiffAt ℝ 2 (fun k => (L.farSin l k, L.farCos l k)) k
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hk : 0 < k`

### `PhyslibColdAtoms.Scattering.LongTail.contDiffAt_partialAmplitude`

**The amplitude of each partial wave has two continuous slopes in the wave number.**

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.contDiffAt_partialAmplitude
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R k : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hk : 0 < k) (l : ℕ) :
  ContDiffAt ℝ 2 (L.partialAmplitude l) k
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hk : 0 < k`
