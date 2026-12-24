# The sum of all partial waves is the only scattering wave

Module `PhyslibColdAtoms.Scattering.OnlyWave`, source [`PhyslibColdAtoms/Scattering/OnlyWave.lean`](../../../PhyslibColdAtoms/Scattering/OnlyWave.lean).

## Overview

The partial-wave series `LongTail.waveInSpace` is a scattering wave in the sense of
`LongTail.IsScatteringWave`, so with `WaveUnique` it is the only one, and its amplitude
`LongTail.fullAmplitude` is the only amplitude.

## Key results

* `LongTail.solvesOnAverage_shape` : each partial wave solves the equation on average.
* `LongTail.isScatteringWave_waveInSpace` : the series is a scattering wave.
* `LongTail.isScatteringWave_iff` : **it is the only one**.
* `LongTail.eq_waveInSpace_of_contDiffAt` : the same for waves with two continuous derivatives.
* `ShortRange.isScatteringWave_iff` : the same for a finite range.

## Hypotheses

Of the potential only `|U| ≤ D/r⁶` from some distance on is used, and that it is measurable and bounded
outside the core. It may jump.

## A. One partial wave solves the equation on average

### `PhyslibColdAtoms.Scattering.ae_norm`

What holds at almost every distance holds at almost every point.

```lean
theorem PhyslibColdAtoms.Scattering.ae_norm {P : ℝ → Prop} (h : ∀ᵐ (r : ℝ), P r) :
  ∀ᵐ (x : PhyslibColdAtoms.Scattering.Space3), P ‖x‖
```

Hypotheses:

- `h : ∀ᵐ (r : ℝ), P r`

### `PhyslibColdAtoms.Scattering.LongTail.shape`

The shape of one partial wave in space: `u_l(r)/r P_l`.

```lean
def PhyslibColdAtoms.Scattering.LongTail.shape (L : PhyslibColdAtoms.Scattering.LongTail) (l : ℕ)
  (k : ℝ) (e x : PhyslibColdAtoms.Scattering.Space3) : ℝ
```

Definition:

```lean
noncomputable def shape (L : LongTail) (l : ℕ) (k : ℝ) (e x : Space3) : ℝ :=
  L.radial l k ‖x‖ / ‖x‖ * legendre l (cosAngle e x)
```

### `PhyslibColdAtoms.Scattering.LongTail.solvesOnAverage_shape`

**Each partial wave solves the equation on average**, wherever the potential jumps.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.solvesOnAverage_shape
  {L : PhyslibColdAtoms.Scattering.LongTail} {e : PhyslibColdAtoms.Scattering.Space3} (he : ‖e‖ = 1)
  (l : ℕ) (k : ℝ) : PhyslibColdAtoms.Scattering.SolvesOnAverage (L.coeff k) L.core (L.shape l k e)
```

Hypotheses:

- `he : ‖e‖ = 1`

## B. Sizes from the core on

### `PhyslibColdAtoms.Scattering.LongTail.exists_sizes_start`

**Sizes for every wave from the core on**, up to a given distance, with a convergent sum.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.exists_sizes_start {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R k : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hk : 0 < k) {b : ℝ}
  (hb : L.core < b) :
  ∃ Q,
    (∀ (l : ℕ), 0 ≤ Q l) ∧
      (∀ (l : ℕ), ∀ r ∈ Set.Ioc L.core b, |L.radial l k r| ≤ Q l * L.farNorm l k) ∧
        Summable fun l => 2 * (↑l + 1) * Q l
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hk : 0 < k`
- `hb : L.core < b`

### `PhyslibColdAtoms.Scattering.LongTail.exists_spaceTerm_bound`

The size of each term of the series, from the core on.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.exists_spaceTerm_bound
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R k : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hk : 0 < k)
  {e : PhyslibColdAtoms.Scattering.Space3} (he : ‖e‖ = 1) {b : ℝ} (hb : L.core < b) :
  ∃ q,
    Summable q ∧
      (∀ (l : ℕ), 0 ≤ q l) ∧
        ∀ (l : ℕ) (x : PhyslibColdAtoms.Scattering.Space3),
          L.core < ‖x‖ → ‖x‖ ≤ b → ‖x‖ * ‖L.spaceTerm k e l x‖ ≤ q l
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hk : 0 < k`
- `he : ‖e‖ = 1`
- `hb : L.core < b`

### `PhyslibColdAtoms.Scattering.LongTail.continuousOn_spaceTerm`

The terms are continuous beyond the core.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.continuousOn_spaceTerm
  {L : PhyslibColdAtoms.Scattering.LongTail} {k : ℝ} (hk : 0 < k)
  {e : PhyslibColdAtoms.Scattering.Space3} (l : ℕ) :
  ContinuousOn (L.spaceTerm k e l) {x | L.core < ‖x‖}
```

Hypotheses:

- `hk : 0 < k`

## C. The series is a scattering wave

### `PhyslibColdAtoms.Scattering.LongTail.isScatteringWave_waveInSpace`

**The sum of all partial waves is a scattering wave**, wherever the potential jumps.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.isScatteringWave_waveInSpace
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R k : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hk : 0 < k)
  {e : PhyslibColdAtoms.Scattering.Space3} (he : ‖e‖ = 1) :
  L.IsScatteringWave k e (L.waveInSpace k e) (L.fullAmplitude k e)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hk : 0 < k`
- `he : ‖e‖ = 1`

### `PhyslibColdAtoms.Scattering.LongTail.isScatteringWave_iff`

**The sum of all partial waves is the only scattering wave.** A wave that solves the equation on
average beyond the core, with `rψ → 0` at the core and the form `e^{ik·x} + f(n)e^{ikr}/r` far away
in every direction at once, is this sum, and `f` is its amplitude. There is no condition on the
energy, and none on the potential other than the tail.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.isScatteringWave_iff {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R k : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hk : 0 < k)
  {e : PhyslibColdAtoms.Scattering.Space3} (he : ‖e‖ = 1)
  {ψ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {f : ↑PhyslibColdAtoms.Scattering.Direction → ℂ} :
  L.IsScatteringWave k e ψ f ↔
    (∀ (x : PhyslibColdAtoms.Scattering.Space3), L.core < ‖x‖ → ψ x = L.waveInSpace k e x) ∧
      f = L.fullAmplitude k e
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hk : 0 < k`
- `he : ‖e‖ = 1`

### `PhyslibColdAtoms.Scattering.LongTail.eq_waveInSpace_of_contDiffAt`

**The same for a classical solution**, with two continuous derivatives and `Δψ = (U - k²)ψ` at
every point beyond the core.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.eq_waveInSpace_of_contDiffAt
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R k : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hk : 0 < k)
  {e : PhyslibColdAtoms.Scattering.Space3} (he : ‖e‖ = 1)
  {ψ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {f : ↑PhyslibColdAtoms.Scattering.Direction → ℂ}
  (hψ : ∀ (x : PhyslibColdAtoms.Scattering.Space3), L.core < ‖x‖ → ContDiffAt ℝ 2 ψ x)
  (heq :
    ∀ (x : PhyslibColdAtoms.Scattering.Space3),
      L.core < ‖x‖ → Laplacian.laplacian ψ x = ↑(L.coeff k ‖x‖) * ψ x)
  (hcore :
    Filter.Tendsto (fun x => ‖x‖ * ‖ψ x‖) (Filter.comap norm (nhdsWithin L.core (Set.Ioi L.core)))
      (nhds 0))
  (hfar :
    TendstoUniformly
      (fun r n =>
        ↑r * Complex.exp (-(Complex.I * ↑(k * r))) *
          (ψ (r • ↑n) - Complex.exp (Complex.I * ↑(k * r * inner ℝ e ↑n))))
      f Filter.atTop) :
  (∀ (x : PhyslibColdAtoms.Scattering.Space3), L.core < ‖x‖ → ψ x = L.waveInSpace k e x) ∧
    f = L.fullAmplitude k e
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hk : 0 < k`
- `he : ‖e‖ = 1`
- `hψ : ∀ (x : PhyslibColdAtoms.Scattering.Space3), L.core < ‖x‖ → ContDiffAt ℝ 2 ψ x`
- `heq : ∀ (x : PhyslibColdAtoms.Scattering.Space3), L.core < ‖x‖ → Laplacian.laplacian ψ x = ↑(L.coeff k ‖x‖) * ψ x`
- `hcore : Filter.Tendsto (fun x => ‖x‖ * ‖ψ x‖) (Filter.comap norm (nhdsWithin L.core (Set.Ioi L.core))) (nhds 0)`
- `hfar : TendstoUniformly (fun r n => ↑r * Complex.exp (-(Complex.I * ↑(k * r))) * (ψ (r • ↑n) - Complex.exp (Complex.I * ↑(k * r * inner ℝ e ↑n)))) f Filter.atTop`

### `PhyslibColdAtoms.Scattering.ShortRange.isScatteringWave_iff`

**For a potential of finite range** the sum of all partial waves is the only scattering wave.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.isScatteringWave_iff
  (S : PhyslibColdAtoms.Scattering.ShortRange) (hcR : S.core < S.range) {k : ℝ} (hk : 0 < k)
  {e : PhyslibColdAtoms.Scattering.Space3} (he : ‖e‖ = 1)
  {ψ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {f : ↑PhyslibColdAtoms.Scattering.Direction → ℂ} :
  (PhyslibColdAtoms.Scattering.LongTail.ofShortRange S).IsScatteringWave k e ψ f ↔
    (∀ (x : PhyslibColdAtoms.Scattering.Space3), S.core < ‖x‖ → ψ x = S.waveInSpace k e x) ∧
      f = S.fullAmplitude k e
```

Hypotheses:

- `hcR : S.core < S.range`
- `hk : 0 < k`
- `he : ‖e‖ = 1`
