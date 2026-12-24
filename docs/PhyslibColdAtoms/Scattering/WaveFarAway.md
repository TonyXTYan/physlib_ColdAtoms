# The scattering wave far away

Module `PhyslibColdAtoms.Scattering.WaveFarAway`, source [`PhyslibColdAtoms/Scattering/WaveFarAway.lean`](../../../PhyslibColdAtoms/Scattering/WaveFarAway.lean).

## Overview

The wave `LongTail.waveInSpace` is the scattering wave with the amplitude `LongTail.fullAmplitude`:

`ψ(rn) = e^{ik·x} + f(n) e^{ikr}/r + o(1/r)`, uniformly in the direction `n`.

With `laplacian_waveInSpace` this makes the partial-wave series the wave of the two atoms in space,
for a finite range as well as for a `1/r⁶` tail, at any energy.

## Key results

* `LongTail.summable_partialAmplitude` : `Σ (2l+1)|f_l| < ∞`, without conditions on the waves.
* `LongTail.waveInSpace_eq` : the wave minus the plane wave, at every distance.
* `LongTail.tendstoUniformly_waveInSpace`, `LongTail.waveInSpace_far` : **the form far away**.
* `LongTail.two_atom_equation` : the Schrödinger equation of two atoms of any two masses.
* `ShortRange.laplacian_waveInSpace`, `ShortRange.waveInSpace_far` : the same for a finite range, with
  the amplitude `ShortRange.fullAmplitude`.

## Hypotheses

Of the potential only `|U| ≤ D/r⁶` from some distance on is used, and that it is bounded outside the
core. `OnlyWave` shows that no other wave has this form far away.

### `PhyslibColdAtoms.Scattering.norm_exp_neg`

```lean
theorem PhyslibColdAtoms.Scattering.norm_exp_neg (x : ℝ) : ‖Complex.exp (-(Complex.I * ↑x))‖ = 1
```

### `PhyslibColdAtoms.Scattering.tendsto_outgoing`

`i^l e^{-ix} (ĉ_l + iŝ_l)(x)` tends to `1`: `ĉ_l + iŝ_l` is the outgoing wave.

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_outgoing (l : ℕ) :
  Filter.Tendsto
    (fun x =>
      Complex.I ^ l * Complex.exp (-(Complex.I * ↑x)) *
        (↑(PhyslibColdAtoms.Scattering.freeC l x) +
          Complex.I * ↑(PhyslibColdAtoms.Scattering.freeS l x)))
    Filter.atTop (nhds 1)
```

### `PhyslibColdAtoms.Scattering.LongTail.scatteredPart`

The scattered part of the wave `l`, without the outgoing wave: `i^l e^{-ikr}(u_l/(A - iB) - ŝ_l)/k`.

```lean
def PhyslibColdAtoms.Scattering.LongTail.scatteredPart (L : PhyslibColdAtoms.Scattering.LongTail)
  (l : ℕ) (k r : ℝ) : ℂ
```

Definition:

```lean
noncomputable def scatteredPart (l : ℕ) (k r : ℝ) : ℂ :=
  Complex.I ^ l * Complex.exp (-(Complex.I * (k * r : ℝ))) *
    (L.radial l k r / L.farFactor l k - freeS l (k * r)) / k
```

### `PhyslibColdAtoms.Scattering.LongTail.tendsto_scatteredPart`

Far away the scattered part is the partial amplitude `f_l`.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.tendsto_scatteredPart
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R k : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hk : 0 < k) (l : ℕ) :
  Filter.Tendsto (L.scatteredPart l k) Filter.atTop (nhds (L.partialAmplitude l k))
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hk : 0 < k`

### `PhyslibColdAtoms.Scattering.LongTail.exists_scatteredPart_bound`

**One summable bound for the scattered parts**, at all distances from `r₁` on.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.exists_scatteredPart_bound
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R k : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hk : 0 < k) {r₁ : ℝ} (hr₁ : L.core < r₁) :
  ∃ K,
    0 ≤ K ∧
      ∀ᶠ (l : ℕ) in Filter.atTop, ∀ (r : ℝ), r₁ ≤ r → ‖L.scatteredPart l k r‖ ≤ K * ((↑l + 1) ^ 3)⁻¹
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hk : 0 < k`
- `hr₁ : L.core < r₁`

### `PhyslibColdAtoms.Scattering.LongTail.summable_partialAmplitude`

**The partial amplitudes have a convergent sum** with the weight `2l + 1`, at any energy.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.summable_partialAmplitude
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R k : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hk : 0 < k) :
  Summable fun l => (2 * ↑l + 1) * ‖L.partialAmplitude l k‖
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hk : 0 < k`

### `PhyslibColdAtoms.Scattering.LongTail.summable_scatteredPart`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.summable_scatteredPart
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R k : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hk : 0 < k) {r : ℝ} (hr : L.core < r) :
  Summable fun l => (2 * ↑l + 1) * ‖L.scatteredPart l k r‖
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hk : 0 < k`
- `hr : L.core < r`

### `PhyslibColdAtoms.Scattering.LongTail.tendsto_tsum_scatteredPart`

All scattered parts together approach the amplitudes.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.tendsto_tsum_scatteredPart
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R k : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hk : 0 < k) :
  Filter.Tendsto
    (fun r => ∑' (l : ℕ), (2 * ↑l + 1) * ‖L.scatteredPart l k r - L.partialAmplitude l k‖)
    Filter.atTop (nhds 0)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hk : 0 < k`

### `PhyslibColdAtoms.Scattering.LongTail.waveInSpace_eq`

**The series is the plane wave plus the scattered parts**, at every distance from the core on.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.waveInSpace_eq {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R k : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hk : 0 < k)
  {e : PhyslibColdAtoms.Scattering.Space3} (he : ‖e‖ = 1) {r : ℝ} (hr : L.core < r)
  (n : ↑PhyslibColdAtoms.Scattering.Direction) :
  ↑r * Complex.exp (-(Complex.I * ↑(k * r))) *
      (L.waveInSpace k e (r • ↑n) - Complex.exp (Complex.I * ↑(k * r * inner ℝ e ↑n))) =
    ∑' (l : ℕ),
      (2 * ↑l + 1) * L.scatteredPart l k r *
        ↑(PhyslibColdAtoms.Scattering.legendre l (inner ℝ (↑n) e))
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hk : 0 < k`
- `he : ‖e‖ = 1`
- `hr : L.core < r`

### `PhyslibColdAtoms.Scattering.LongTail.tendstoUniformly_waveInSpace`

**The sum of all partial waves is the scattering wave**: far away it is the plane wave plus
`f(n) e^{ikr}/r`, uniformly in the direction `n`, with `f` the amplitude of the whole potential.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.tendstoUniformly_waveInSpace
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R k : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hk : 0 < k)
  {e : PhyslibColdAtoms.Scattering.Space3} (he : ‖e‖ = 1) :
  TendstoUniformly
    (fun r n =>
      ↑r * Complex.exp (-(Complex.I * ↑(k * r))) *
        (L.waveInSpace k e (r • ↑n) - Complex.exp (Complex.I * ↑(k * r * inner ℝ e ↑n))))
    (L.fullAmplitude k e) Filter.atTop
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hk : 0 < k`
- `he : ‖e‖ = 1`

### `PhyslibColdAtoms.Scattering.LongTail.waveInSpace_far`

The same in the usual words: `ψ = e^{ik·x} + f(n) e^{ikr}/r` with an error smaller than any
`ε/r`, in every direction at once.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.waveInSpace_far {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R k : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hk : 0 < k)
  {e : PhyslibColdAtoms.Scattering.Space3} (he : ‖e‖ = 1) {ε : ℝ} (hε : 0 < ε) :
  ∀ᶠ (r : ℝ) in Filter.atTop,
    ∀ (n : ↑PhyslibColdAtoms.Scattering.Direction),
      ‖L.waveInSpace k e (r • ↑n) -
            (Complex.exp (Complex.I * ↑(inner ℝ (k • e) (r • ↑n))) +
              L.fullAmplitude k e n * Complex.exp (Complex.I * ↑(k * r)) / ↑r)‖ ≤
        ε / r
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hk : 0 < k`
- `he : ‖e‖ = 1`
- `hε : 0 < ε`

## Two atoms

### `PhyslibColdAtoms.Scattering.LongTail.speciesPotential`

The potential `V(r) = ħ²U(r)/2m_r` between atoms of masses `m₁` and `m₂`.

```lean
def PhyslibColdAtoms.Scattering.LongTail.speciesPotential (L : PhyslibColdAtoms.Scattering.LongTail)
  (m₁ m₂ r : ℝ) : ℝ
```

Definition:

```lean
noncomputable def speciesPotential (m₁ m₂ r : ℝ) : ℝ := ℏ ^ 2 / (2 * reducedMass m₁ m₂) * L.U r
```

### `PhyslibColdAtoms.Scattering.LongTail.pairWaveInSpace`

**The scattering wave of two atoms** with total momentum `ħK` and relative momentum `ħk e`.

```lean
def PhyslibColdAtoms.Scattering.LongTail.pairWaveInSpace (L : PhyslibColdAtoms.Scattering.LongTail)
  (m₁ m₂ : ℝ) (K e : PhyslibColdAtoms.Scattering.Space3) (k : ℝ)
  (x₁ x₂ : PhyslibColdAtoms.Scattering.Space3) : ℂ
```

Definition:

```lean
noncomputable def pairWaveInSpace (m₁ m₂ : ℝ) (K e : Space3) (k : ℝ) (x₁ x₂ : Space3) : ℂ :=
  Complex.exp (Complex.I * (inner ℝ K (centre m₁ m₂ x₁ x₂) : ℝ)) * L.waveInSpace k e (x₁ - x₂)
```

### `PhyslibColdAtoms.Scattering.LongTail.two_atom_equation`

**The Schrödinger equation of two atoms** holds for the sum of all partial waves, for any two
masses and at any energy:
`(-ħ²Δ₁/2m₁ - ħ²Δ₂/2m₂ + V)Ψ = (ħ²K²/2M + ħ²k²/2m_r)Ψ`.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.two_atom_equation {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R k : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hk : 0 < k)
  {m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (K : PhyslibColdAtoms.Scattering.Space3)
  {e : PhyslibColdAtoms.Scattering.Space3} (he : ‖e‖ = 1)
  {x₁ x₂ : PhyslibColdAtoms.Scattering.Space3} (hx : x₁ ≠ x₂) (hcx : L.core < ‖x₁ - x₂‖)
  (hc : ContinuousAt L.U ‖x₁ - x₂‖) :
  -↑(↑Constants.ℏ ^ 2 / (2 * m₁)) *
          Laplacian.laplacian (fun y => L.pairWaveInSpace m₁ m₂ K e k y x₂) x₁ -
        ↑(↑Constants.ℏ ^ 2 / (2 * m₂)) *
          Laplacian.laplacian (fun y => L.pairWaveInSpace m₁ m₂ K e k x₁ y) x₂ +
      ↑(L.speciesPotential m₁ m₂ ‖x₁ - x₂‖) * L.pairWaveInSpace m₁ m₂ K e k x₁ x₂ =
    ↑(↑Constants.ℏ ^ 2 * ‖K‖ ^ 2 / (2 * (m₁ + m₂)) +
          ↑Constants.ℏ ^ 2 * k ^ 2 / (2 * PhyslibColdAtoms.Scattering.reducedMass m₁ m₂)) *
      L.pairWaveInSpace m₁ m₂ K e k x₁ x₂
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hk : 0 < k`
- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `he : ‖e‖ = 1`
- `hx : x₁ ≠ x₂`
- `hcx : L.core < ‖x₁ - x₂‖`
- `hc : ContinuousAt L.U ‖x₁ - x₂‖`

## A finite range

### `PhyslibColdAtoms.Scattering.ShortRange.cut_ofShortRange`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.cut_ofShortRange
  (S : PhyslibColdAtoms.Scattering.ShortRange) :
  (PhyslibColdAtoms.Scattering.LongTail.ofShortRange S).cut S.range ⋯ = S
```

### `PhyslibColdAtoms.Scattering.ShortRange.tail_ofShortRange`

For a finite range the tail is zero.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.tail_ofShortRange
  (S : PhyslibColdAtoms.Scattering.ShortRange) (r : ℝ) :
  S.range + 1 < r → |(PhyslibColdAtoms.Scattering.LongTail.ofShortRange S).U r| ≤ 0 / r ^ 6
```

Hypotheses:

- `S.range + 1 < r`

### `PhyslibColdAtoms.Scattering.ShortRange.core_lt_ofShortRange`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.core_lt_ofShortRange
  (S : PhyslibColdAtoms.Scattering.ShortRange) :
  (PhyslibColdAtoms.Scattering.LongTail.ofShortRange S).core < S.range + 1
```

### `PhyslibColdAtoms.Scattering.ShortRange.partialAmplitude_ofShortRange`

The partial amplitudes are the same as before.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.partialAmplitude_ofShortRange
  (S : PhyslibColdAtoms.Scattering.ShortRange) {k : ℝ} (hk : 0 < k) (hc : S.core < S.range)
  (l : ℕ) :
  (PhyslibColdAtoms.Scattering.LongTail.ofShortRange S).partialAmplitude l k =
    S.partialAmplitude l k
```

Hypotheses:

- `hk : 0 < k`
- `hc : S.core < S.range`

### `PhyslibColdAtoms.Scattering.ShortRange.fullAmplitude_ofShortRange`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.fullAmplitude_ofShortRange
  (S : PhyslibColdAtoms.Scattering.ShortRange) {k : ℝ} (hk : 0 < k) (hc : S.core < S.range)
  (e : PhyslibColdAtoms.Scattering.Space3) :
  (PhyslibColdAtoms.Scattering.LongTail.ofShortRange S).fullAmplitude k e = S.fullAmplitude k e
```

Hypotheses:

- `hk : 0 < k`
- `hc : S.core < S.range`

### `PhyslibColdAtoms.Scattering.ShortRange.waveInSpace`

The scattering wave in space for a potential of finite range.

```lean
def PhyslibColdAtoms.Scattering.ShortRange.waveInSpace (S : PhyslibColdAtoms.Scattering.ShortRange)
  (k : ℝ) (e x : PhyslibColdAtoms.Scattering.Space3) : ℂ
```

Definition:

```lean
noncomputable def waveInSpace (k : ℝ) (e x : Space3) : ℂ := (LongTail.ofShortRange S).waveInSpace k e x
```

### `PhyslibColdAtoms.Scattering.ShortRange.laplacian_waveInSpace`

**For a finite range the series solves the equation in space**, at any energy and for any depth.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.laplacian_waveInSpace
  (S : PhyslibColdAtoms.Scattering.ShortRange) {k : ℝ} (hk : 0 < k)
  {e : PhyslibColdAtoms.Scattering.Space3} (he : ‖e‖ = 1) {x : PhyslibColdAtoms.Scattering.Space3}
  (hx : x ≠ 0) (hcx : S.core < ‖x‖) (hc : ContinuousAt S.U ‖x‖) :
  PhyslibColdAtoms.Scattering.TwiceDiffAt (S.waveInSpace k e) x ∧
    Laplacian.laplacian (S.waveInSpace k e) x = ↑(S.coeff k ‖x‖) * S.waveInSpace k e x
```

Hypotheses:

- `hk : 0 < k`
- `he : ‖e‖ = 1`
- `hx : x ≠ 0`
- `hcx : S.core < ‖x‖`
- `hc : ContinuousAt S.U ‖x‖`

### `PhyslibColdAtoms.Scattering.ShortRange.waveInSpace_far`

**For a finite range the series is the scattering wave** with the amplitude `fullAmplitude`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.waveInSpace_far (S : PhyslibColdAtoms.Scattering.ShortRange)
  {k : ℝ} (hk : 0 < k) {e : PhyslibColdAtoms.Scattering.Space3} (he : ‖e‖ = 1)
  (hcR : S.core < S.range) {ε : ℝ} (hε : 0 < ε) :
  ∀ᶠ (r : ℝ) in Filter.atTop,
    ∀ (n : ↑PhyslibColdAtoms.Scattering.Direction),
      ‖S.waveInSpace k e (r • ↑n) -
            (Complex.exp (Complex.I * ↑(inner ℝ (k • e) (r • ↑n))) +
              S.fullAmplitude k e n * Complex.exp (Complex.I * ↑(k * r)) / ↑r)‖ ≤
        ε / r
```

Hypotheses:

- `hk : 0 < k`
- `he : ‖e‖ = 1`
- `hcR : S.core < S.range`
- `hε : 0 < ε`
