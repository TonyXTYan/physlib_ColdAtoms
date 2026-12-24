# A series of partial waves in space

Module `PhyslibColdAtoms.Scattering.SeriesInSpace`, source [`PhyslibColdAtoms/Scattering/SeriesInSpace.lean`](../../../PhyslibColdAtoms/Scattering/SeriesInSpace.lean).

## Overview

One partial wave `G(r) P_l(cos ϑ)`, with `r = |x|` and `cos ϑ = x·e/|x|`, has the Laplacian
`(G'' + 2G'/r - l(l+1)G/r²) P_l(cos ϑ)`. For a series of them the Laplacian may be taken term by
term, when the radial functions, their slopes and the Lipschitz constants of the slopes have bounds
`M_l` near the point with `Σ (l+1)⁵ M_l < ∞`. Second derivatives of the radial functions are needed
only at the point itself, as for a potential with jumps elsewhere.

## Key results

* `abs_legendre'_le`, `abs_legendre''_le` : `|P_l'| ≤ (l+1)²` and `|P_l''| ≤ (l+1)⁴` on `[-1, 1]`.
* `BoundedLip.hasFDerivAt_tsum` : the derivative of a series at a point, from bounds on the terms and
  their Lipschitz constants alone.
* `laplacian_partialWave` : the Laplacian of one term.
* `laplacian_series`, `laplacian_series_eq` : the Laplacian of the series.

## A. Slopes of the Legendre polynomials

### `PhyslibColdAtoms.Scattering.legendre''_succ`

```lean
theorem PhyslibColdAtoms.Scattering.legendre''_succ (l : ℕ) (x : ℝ) :
  PhyslibColdAtoms.Scattering.legendre'' (l + 1) x =
    x * PhyslibColdAtoms.Scattering.legendre'' l x +
      (↑l + 2) * PhyslibColdAtoms.Scattering.legendre' l x
```

### `PhyslibColdAtoms.Scattering.abs_legendre'_le`

`|P_l'| ≤ (l+1)²` on `[-1, 1]`.

```lean
theorem PhyslibColdAtoms.Scattering.abs_legendre'_le (l : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
  |PhyslibColdAtoms.Scattering.legendre' l x| ≤ (↑l + 1) ^ 2
```

Hypotheses:

- `hx : |x| ≤ 1`

### `PhyslibColdAtoms.Scattering.abs_legendre''_le`

`|P_l''| ≤ (l+1)⁴` on `[-1, 1]`.

```lean
theorem PhyslibColdAtoms.Scattering.abs_legendre''_le (l : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
  |PhyslibColdAtoms.Scattering.legendre'' l x| ≤ (↑l + 1) ^ 4
```

Hypotheses:

- `hx : |x| ≤ 1`

## B. Functions with a bound and a Lipschitz constant

### `PhyslibColdAtoms.Scattering.BoundedLip`

`f` is bounded by `M` on `s`, and `M` is a Lipschitz constant there.

```lean
structure PhyslibColdAtoms.Scattering.BoundedLip.{u_1, u_2} {E : Type u_1} {F : Type u_2}
  [NormedAddCommGroup E] [NormedAddCommGroup F] (s : Set E) (f : E → F) (M : ℝ) : Prop
```

Definition:

```lean
structure BoundedLip (s : Set E) (f : E → F) (M : ℝ) : Prop where
  /-- The bound. -/
  le : ∀ x ∈ s, ‖f x‖ ≤ M
  /-- The Lipschitz constant. -/
  lip : ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ ≤ M * ‖x - y‖
```

### `PhyslibColdAtoms.Scattering.BoundedLip.mono_set`

```lean
theorem PhyslibColdAtoms.Scattering.BoundedLip.mono_set.{u_1, u_2} {E : Type u_1} {F : Type u_2}
  [NormedAddCommGroup E] [NormedAddCommGroup F] {s t : Set E} {f : E → F} {M : ℝ}
  (h : PhyslibColdAtoms.Scattering.BoundedLip s f M) (hst : t ⊆ s) :
  PhyslibColdAtoms.Scattering.BoundedLip t f M
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.BoundedLip s f M`
- `hst : t ⊆ s`

### `PhyslibColdAtoms.Scattering.BoundedLip.mono`

```lean
theorem PhyslibColdAtoms.Scattering.BoundedLip.mono.{u_1, u_2} {E : Type u_1} {F : Type u_2}
  [NormedAddCommGroup E] [NormedAddCommGroup F] {s : Set E} {f : E → F} {M N : ℝ}
  (h : PhyslibColdAtoms.Scattering.BoundedLip s f M) (hMN : M ≤ N) :
  PhyslibColdAtoms.Scattering.BoundedLip s f N
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.BoundedLip s f M`
- `hMN : M ≤ N`

### `PhyslibColdAtoms.Scattering.BoundedLip.add`

```lean
theorem PhyslibColdAtoms.Scattering.BoundedLip.add.{u_1, u_2} {E : Type u_1} {F : Type u_2}
  [NormedAddCommGroup E] [NormedAddCommGroup F] {s : Set E} {f g : E → F} {M N : ℝ}
  (hf : PhyslibColdAtoms.Scattering.BoundedLip s f M)
  (hg : PhyslibColdAtoms.Scattering.BoundedLip s g N) :
  PhyslibColdAtoms.Scattering.BoundedLip s (fun x => f x + g x) (M + N)
```

Hypotheses:

- `hf : PhyslibColdAtoms.Scattering.BoundedLip s f M`
- `hg : PhyslibColdAtoms.Scattering.BoundedLip s g N`

### `PhyslibColdAtoms.Scattering.BoundedLip.smul`

```lean
theorem PhyslibColdAtoms.Scattering.BoundedLip.smul.{u_1, u_2} {E : Type u_1} {F : Type u_2}
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set E} {g : E → F} {M N : ℝ}
  {a : E → ℝ} (ha : PhyslibColdAtoms.Scattering.BoundedLip s a M)
  (hg : PhyslibColdAtoms.Scattering.BoundedLip s g N) :
  PhyslibColdAtoms.Scattering.BoundedLip s (fun x => a x • g x) (2 * M * N)
```

Hypotheses:

- `ha : PhyslibColdAtoms.Scattering.BoundedLip s a M`
- `hg : PhyslibColdAtoms.Scattering.BoundedLip s g N`

### `PhyslibColdAtoms.Scattering.BoundedLip.clm`

```lean
theorem PhyslibColdAtoms.Scattering.BoundedLip.clm.{u_1, u_2, u_3} {E : Type u_1} {F : Type u_2}
  {F' : Type u_3} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] {s : Set E} {f : E → F} {M : ℝ} (L : F →L[ℝ] F')
  {C : ℝ} (hL : ∀ (v : F), ‖L v‖ ≤ C * ‖v‖) (hC : 0 ≤ C)
  (hf : PhyslibColdAtoms.Scattering.BoundedLip s f M) :
  PhyslibColdAtoms.Scattering.BoundedLip s (fun x => L (f x)) (C * M)
```

Hypotheses:

- `hL : ∀ (v : F), ‖L v‖ ≤ C * ‖v‖`
- `hC : 0 ≤ C`
- `hf : PhyslibColdAtoms.Scattering.BoundedLip s f M`

### `PhyslibColdAtoms.Scattering.BoundedLip.exists_of_contDiffAt`

Any function that is once continuously differentiable at `x` is of this kind nearby.

```lean
theorem PhyslibColdAtoms.Scattering.BoundedLip.exists_of_contDiffAt.{u_1, u_2} {E : Type u_1} {F : Type u_2}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
  {x : E} (hf : ContDiffAt ℝ 1 f x) :
  ∃ C, 0 ≤ C ∧ ∀ᶠ (t : Set E) in (nhds x).smallSets, PhyslibColdAtoms.Scattering.BoundedLip t f C
```

Hypotheses:

- `hf : ContDiffAt ℝ 1 f x`

### `PhyslibColdAtoms.Scattering.BoundedLip.hasFDerivAt_tsum`

**The derivative of a series at one point**, from summable bounds and Lipschitz constants of the
terms, when each term is differentiable at that point.

```lean
theorem PhyslibColdAtoms.Scattering.BoundedLip.hasFDerivAt_tsum.{u_1, u_2} {E : Type u_1} {F : Type u_2}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set E}
  [CompleteSpace F] {f : ℕ → E → F} {f' : ℕ → E →L[ℝ] F} {L : ℕ → ℝ} (hL : Summable L) {x : E}
  (hs : s ∈ nhds x) (hf : ∀ (l : ℕ), PhyslibColdAtoms.Scattering.BoundedLip s (f l) (L l))
  (hd : ∀ (l : ℕ), HasFDerivAt (f l) (f' l) x) :
  HasSum f' (∑' (l : ℕ), f' l) ∧ HasFDerivAt (fun y => ∑' (l : ℕ), f l y) (∑' (l : ℕ), f' l) x
```

Hypotheses:

- `[CompleteSpace F]`
- `hL : Summable L`
- `hs : s ∈ nhds x`
- `hf : ∀ (l : ℕ), PhyslibColdAtoms.Scattering.BoundedLip s (f l) (L l)`
- `hd : ∀ (l : ℕ), HasFDerivAt (f l) (f' l) x`

## C. One partial wave

### `PhyslibColdAtoms.Scattering.cosAngle`

The cosine `x·e/|x|` of the angle to the beam.

```lean
def PhyslibColdAtoms.Scattering.cosAngle (e x : PhyslibColdAtoms.Scattering.Space3) : ℝ
```

Definition:

```lean
noncomputable def cosAngle (e x : Space3) : ℝ := inner ℝ e x * ‖x‖⁻¹
```

### `PhyslibColdAtoms.Scattering.radialForm`

The direction `x/|x|`, as a linear form.

```lean
def PhyslibColdAtoms.Scattering.radialForm (x : PhyslibColdAtoms.Scattering.Space3) :
  PhyslibColdAtoms.Scattering.Space3 →L[ℝ] ℝ
```

Definition:

```lean
noncomputable def radialForm (x : Space3) : Space3 →L[ℝ] ℝ := ‖x‖⁻¹ • innerSL ℝ x
```

### `PhyslibColdAtoms.Scattering.angleForm`

The derivative of the cosine.

```lean
def PhyslibColdAtoms.Scattering.angleForm (e x : PhyslibColdAtoms.Scattering.Space3) :
  PhyslibColdAtoms.Scattering.Space3 →L[ℝ] ℝ
```

Definition:

```lean
noncomputable def angleForm (e x : Space3) : Space3 →L[ℝ] ℝ :=
  ‖x‖⁻¹ • innerSL ℝ e - (inner ℝ e x * (‖x‖ ^ 3)⁻¹) • innerSL ℝ x
```

### `PhyslibColdAtoms.Scattering.abs_cosAngle_le`

```lean
theorem PhyslibColdAtoms.Scattering.abs_cosAngle_le {e : PhyslibColdAtoms.Scattering.Space3} (he : ‖e‖ = 1)
  (x : PhyslibColdAtoms.Scattering.Space3) : |PhyslibColdAtoms.Scattering.cosAngle e x| ≤ 1
```

Hypotheses:

- `he : ‖e‖ = 1`

### `PhyslibColdAtoms.Scattering.hasFDerivAt_radial_comp`

```lean
theorem PhyslibColdAtoms.Scattering.hasFDerivAt_radial_comp {g : ℝ → ℝ} {g' : ℝ}
  {x : PhyslibColdAtoms.Scattering.Space3} (hx : x ≠ 0) (hg : HasDerivAt g g' ‖x‖) :
  HasFDerivAt (fun y => g ‖y‖) (g' • PhyslibColdAtoms.Scattering.radialForm x) x
```

Hypotheses:

- `hx : x ≠ 0`
- `hg : HasDerivAt g g' ‖x‖`

### `PhyslibColdAtoms.Scattering.hasFDerivAt_cosAngle`

```lean
theorem PhyslibColdAtoms.Scattering.hasFDerivAt_cosAngle (e : PhyslibColdAtoms.Scattering.Space3)
  {x : PhyslibColdAtoms.Scattering.Space3} (hx : x ≠ 0) :
  HasFDerivAt (PhyslibColdAtoms.Scattering.cosAngle e) (PhyslibColdAtoms.Scattering.angleForm e x) x
```

Hypotheses:

- `hx : x ≠ 0`

### `PhyslibColdAtoms.Scattering.waveForm`

The derivative of `G(|x|) P_l(cos ϑ)`.

```lean
def PhyslibColdAtoms.Scattering.waveForm (e : PhyslibColdAtoms.Scattering.Space3) (l : ℕ) (G G' : ℝ → ℝ)
  (x : PhyslibColdAtoms.Scattering.Space3) : PhyslibColdAtoms.Scattering.Space3 →L[ℝ] ℝ
```

Definition:

```lean
noncomputable def waveForm (e : Space3) (l : ℕ) (G G' : ℝ → ℝ) (x : Space3) : Space3 →L[ℝ] ℝ :=
  (G' ‖x‖ * legendre l (cosAngle e x)) • radialForm x +
    (G ‖x‖ * legendre' l (cosAngle e x)) • angleForm e x
```

### `PhyslibColdAtoms.Scattering.hasFDerivAt_wave`

```lean
theorem PhyslibColdAtoms.Scattering.hasFDerivAt_wave (e : PhyslibColdAtoms.Scattering.Space3) (l : ℕ)
  {G G' : ℝ → ℝ} {x : PhyslibColdAtoms.Scattering.Space3} (hx : x ≠ 0)
  (hG : HasDerivAt G (G' ‖x‖) ‖x‖) :
  HasFDerivAt
    (fun y =>
      G ‖y‖ * PhyslibColdAtoms.Scattering.legendre l (PhyslibColdAtoms.Scattering.cosAngle e y))
    (PhyslibColdAtoms.Scattering.waveForm e l G G' x) x
```

Hypotheses:

- `hx : x ≠ 0`
- `hG : HasDerivAt G (G' ‖x‖) ‖x‖`

### `PhyslibColdAtoms.Scattering.hasFDerivAt_waveForm`

The second derivative of `G(|x|) P_l(cos ϑ)`: it exists, and its trace is the Laplacian.

```lean
theorem PhyslibColdAtoms.Scattering.hasFDerivAt_waveForm (e : PhyslibColdAtoms.Scattering.Space3)
  (he : ‖e‖ = 1) (l : ℕ) {G G' : ℝ → ℝ} {G'' : ℝ} {x : PhyslibColdAtoms.Scattering.Space3}
  (hx : x ≠ 0) (hG : HasDerivAt G (G' ‖x‖) ‖x‖) (hG' : HasDerivAt G' G'' ‖x‖) :
  ∃ D,
    HasFDerivAt (PhyslibColdAtoms.Scattering.waveForm e l G G') D x ∧
      ∑ i, (D ((EuclideanSpace.basisFun (Fin 3) ℝ) i)) ((EuclideanSpace.basisFun (Fin 3) ℝ) i) =
        (G'' + 2 / ‖x‖ * G' ‖x‖ - ↑l * (↑l + 1) / ‖x‖ ^ 2 * G ‖x‖) *
          PhyslibColdAtoms.Scattering.legendre l (PhyslibColdAtoms.Scattering.cosAngle e x)
```

Hypotheses:

- `he : ‖e‖ = 1`
- `hx : x ≠ 0`
- `hG : HasDerivAt G (G' ‖x‖) ‖x‖`
- `hG' : HasDerivAt G' G'' ‖x‖`

### `PhyslibColdAtoms.Scattering.laplacian_partialWave`

**The Laplacian of one partial wave**:
`Δ(G(r) P_l(cos ϑ)) = (G'' + 2G'/r - l(l+1)G/r²) P_l(cos ϑ)`.

```lean
theorem PhyslibColdAtoms.Scattering.laplacian_partialWave (e : PhyslibColdAtoms.Scattering.Space3)
  (he : ‖e‖ = 1) (l : ℕ) {G G' : ℝ → ℝ} {G'' : ℝ} {x : PhyslibColdAtoms.Scattering.Space3}
  (hx : x ≠ 0) (hG : ∀ᶠ (r : ℝ) in nhds ‖x‖, HasDerivAt G (G' r) r) (hG' : HasDerivAt G' G'' ‖x‖) :
  PhyslibColdAtoms.Scattering.TwiceDiffAt
      (fun y =>
        G ‖y‖ * PhyslibColdAtoms.Scattering.legendre l (PhyslibColdAtoms.Scattering.cosAngle e y))
      x ∧
    Laplacian.laplacian
        (fun y =>
          G ‖y‖ * PhyslibColdAtoms.Scattering.legendre l (PhyslibColdAtoms.Scattering.cosAngle e y))
        x =
      (G'' + 2 / ‖x‖ * G' ‖x‖ - ↑l * (↑l + 1) / ‖x‖ ^ 2 * G ‖x‖) *
        PhyslibColdAtoms.Scattering.legendre l (PhyslibColdAtoms.Scattering.cosAngle e x)
```

Hypotheses:

- `he : ‖e‖ = 1`
- `hx : x ≠ 0`
- `hG : ∀ᶠ (r : ℝ) in nhds ‖x‖, HasDerivAt G (G' r) r`
- `hG' : HasDerivAt G' G'' ‖x‖`

## D. The series

### `PhyslibColdAtoms.Scattering.BoundedLip.radial`

A radial function, as a function in space.

```lean
theorem PhyslibColdAtoms.Scattering.BoundedLip.radial {g : ℝ → ℝ} {I : Set ℝ} {M : ℝ}
  (hg : PhyslibColdAtoms.Scattering.BoundedLip I g M) {s : Set PhyslibColdAtoms.Scattering.Space3}
  (hs : ∀ y ∈ s, ‖y‖ ∈ I) : PhyslibColdAtoms.Scattering.BoundedLip s (fun y => g ‖y‖) M
```

Hypotheses:

- `hg : PhyslibColdAtoms.Scattering.BoundedLip I g M`
- `hs : ∀ y ∈ s, ‖y‖ ∈ I`

### `PhyslibColdAtoms.Scattering.laplacian_series`

**The Laplacian of a series of partial waves** is taken term by term, and the sum is twice
differentiable. The second derivatives `G_l''` are needed at the radius `|x|` alone.

```lean
theorem PhyslibColdAtoms.Scattering.laplacian_series {e : PhyslibColdAtoms.Scattering.Space3} (he : ‖e‖ = 1)
  {G G' : ℕ → ℝ → ℝ} {G'' M : ℕ → ℝ} {c : ℕ → ℂ} {x : PhyslibColdAtoms.Scattering.Space3}
  (hx : x ≠ 0) {I : Set ℝ} (hI : I ∈ nhds ‖x‖)
  (hG : ∀ (l : ℕ), ∀ r ∈ I, HasDerivAt (G l) (G' l r) r)
  (hG' : ∀ (l : ℕ), HasDerivAt (G' l) (G'' l) ‖x‖)
  (b0 : ∀ (l : ℕ), PhyslibColdAtoms.Scattering.BoundedLip I (G l) (M l))
  (b1 : ∀ (l : ℕ), PhyslibColdAtoms.Scattering.BoundedLip I (G' l) (M l))
  (hc : ∀ (l : ℕ), ‖c l‖ ≤ 2 * (↑l + 1)) (hM : Summable fun l => (↑l + 1) ^ 5 * M l) :
  PhyslibColdAtoms.Scattering.TwiceDiffAt
      (fun y =>
        ∑' (l : ℕ),
          c l *
            ↑(G l ‖y‖ *
                PhyslibColdAtoms.Scattering.legendre l (PhyslibColdAtoms.Scattering.cosAngle e y)))
      x ∧
    Laplacian.laplacian
        (fun y =>
          ∑' (l : ℕ),
            c l *
              ↑(G l ‖y‖ *
                  PhyslibColdAtoms.Scattering.legendre l
                    (PhyslibColdAtoms.Scattering.cosAngle e y)))
        x =
      ∑' (l : ℕ),
        c l *
          ↑((G'' l + 2 / ‖x‖ * G' l ‖x‖ - ↑l * (↑l + 1) / ‖x‖ ^ 2 * G l ‖x‖) *
              PhyslibColdAtoms.Scattering.legendre l (PhyslibColdAtoms.Scattering.cosAngle e x))
```

Hypotheses:

- `he : ‖e‖ = 1`
- `hx : x ≠ 0`
- `hI : I ∈ nhds ‖x‖`
- `hG : ∀ (l : ℕ), ∀ r ∈ I, HasDerivAt (G l) (G' l r) r`
- `hG' : ∀ (l : ℕ), HasDerivAt (G' l) (G'' l) ‖x‖`
- `b0 : ∀ (l : ℕ), PhyslibColdAtoms.Scattering.BoundedLip I (G l) (M l)`
- `b1 : ∀ (l : ℕ), PhyslibColdAtoms.Scattering.BoundedLip I (G' l) (M l)`
- `hc : ∀ (l : ℕ), ‖c l‖ ≤ 2 * (↑l + 1)`
- `hM : Summable fun l => (↑l + 1) ^ 5 * M l`

### `PhyslibColdAtoms.Scattering.laplacian_series_eq`

**A series of partial waves solves the wave equation** `Δψ = qψ` at a point, when each radial
function solves `G'' + 2G'/r - l(l+1)G/r² = qG` there.

```lean
theorem PhyslibColdAtoms.Scattering.laplacian_series_eq {e : PhyslibColdAtoms.Scattering.Space3}
  (he : ‖e‖ = 1) {G G' : ℕ → ℝ → ℝ} {M : ℕ → ℝ} {c : ℕ → ℂ} {q : ℝ}
  {x : PhyslibColdAtoms.Scattering.Space3} (hx : x ≠ 0) {I : Set ℝ} (hI : I ∈ nhds ‖x‖)
  (hG : ∀ (l : ℕ), ∀ r ∈ I, HasDerivAt (G l) (G' l r) r)
  (hG' :
    ∀ (l : ℕ), HasDerivAt (G' l) ((↑l * (↑l + 1) / ‖x‖ ^ 2 + q) * G l ‖x‖ - 2 / ‖x‖ * G' l ‖x‖) ‖x‖)
  (b0 : ∀ (l : ℕ), PhyslibColdAtoms.Scattering.BoundedLip I (G l) (M l))
  (b1 : ∀ (l : ℕ), PhyslibColdAtoms.Scattering.BoundedLip I (G' l) (M l))
  (hc : ∀ (l : ℕ), ‖c l‖ ≤ 2 * (↑l + 1)) (hM : Summable fun l => (↑l + 1) ^ 5 * M l) :
  PhyslibColdAtoms.Scattering.TwiceDiffAt
      (fun y =>
        ∑' (l : ℕ),
          c l *
            ↑(G l ‖y‖ *
                PhyslibColdAtoms.Scattering.legendre l (PhyslibColdAtoms.Scattering.cosAngle e y)))
      x ∧
    Laplacian.laplacian
        (fun y =>
          ∑' (l : ℕ),
            c l *
              ↑(G l ‖y‖ *
                  PhyslibColdAtoms.Scattering.legendre l
                    (PhyslibColdAtoms.Scattering.cosAngle e y)))
        x =
      ↑q *
        ∑' (l : ℕ),
          c l *
            ↑(G l ‖x‖ *
                PhyslibColdAtoms.Scattering.legendre l (PhyslibColdAtoms.Scattering.cosAngle e x))
```

Hypotheses:

- `he : ‖e‖ = 1`
- `hx : x ≠ 0`
- `hI : I ∈ nhds ‖x‖`
- `hG : ∀ (l : ℕ), ∀ r ∈ I, HasDerivAt (G l) (G' l r) r`
- `hG' : ∀ (l : ℕ), HasDerivAt (G' l) ((↑l * (↑l + 1) / ‖x‖ ^ 2 + q) * G l ‖x‖ - 2 / ‖x‖ * G' l ‖x‖) ‖x‖`
- `b0 : ∀ (l : ℕ), PhyslibColdAtoms.Scattering.BoundedLip I (G l) (M l)`
- `b1 : ∀ (l : ℕ), PhyslibColdAtoms.Scattering.BoundedLip I (G' l) (M l)`
- `hc : ∀ (l : ℕ), ‖c l‖ ≤ 2 * (↑l + 1)`
- `hM : Summable fun l => (↑l + 1) ^ 5 * M l`
