# The p-wave at low energy

Module `PhyslibColdAtoms.Scattering.PWave`, source [`PhyslibColdAtoms/Scattering/PWave.lean`](../../../PhyslibColdAtoms/Scattering/PWave.lean).

## Overview

Identical fermions do not scatter in the s-wave. The first wave they have is the p-wave, one unit of
relative angular momentum: `ψ = (x·e) v(r)`, with `(r⁴v')' = r⁴(U - k²)v`. This file solves it for
every short-range potential, with or without a hard core, and finds what is left at low energy.

Outside the range `r²v` is a sum of the free waves `ĵ(kr)` and `ŷ(kr)` with
`ĵ(x) = sin x/x - cos x` and `ŷ(x) = -cos x/x - sin x`. At zero energy it is `v ∝ 1 - 3V_p/r³`,
which defines the scattering volume `V_p`. That `(x·e)v(|x|)` solves the equation of two atoms in
space is shown in `PWaveSpace.lean`.

## Key results

* `ShortRange.pWave_outside` : the wave outside the range; `pAmplitude_wave` : as an incoming p-wave
  plus `f₁ e^{ikr}(1/kr - i)`.
* `ShortRange.pWave_zero_eq`, `hardSphere_scatteringVolume` : the scattering volume, `R³/3` for a
  hard sphere.
* `ShortRange.im_pAmplitude`, `ShortRange.pAmplitude_le` : `Im f₁ = k|f₁|²`, `|f₁| ≤ 1/k`.
* `ShortRange.tendsto_tan_pWave` : **Wigner's threshold law** `tan δ₁/k³ → -V_p`;
  `ShortRange.tendsto_pAmplitude` : `f₁/k² → -V_p`.
* `totalCrossSection_pScattering`, `crossSection_s_add_p` : `σ = 12π|f₁|²` for the p-wave of
  different atoms, `24π|f₁|²` for identical fermions, none for identical bosons.
* `ShortRange.tendsto_crossSection_fermions` : **`σ/k⁴ → 24πV_p²`** for identical fermions: they
  stop colliding at low energy, while the cross-section of bosons stays `8πa²`.

## A. The free p-waves

### `PhyslibColdAtoms.Scattering.ricJ`

`ĵ(x) = sin x/x - cos x`, the free wave that is regular at the origin.

```lean
def PhyslibColdAtoms.Scattering.ricJ (x : ℝ) : ℝ
```

Definition:

```lean
noncomputable def ricJ (x : ℝ) : ℝ := Real.sin x / x - Real.cos x
```

### `PhyslibColdAtoms.Scattering.ricY`

`ŷ(x) = -cos x/x - sin x`, the other free wave.

```lean
def PhyslibColdAtoms.Scattering.ricY (x : ℝ) : ℝ
```

Definition:

```lean
noncomputable def ricY (x : ℝ) : ℝ := -(Real.cos x / x) - Real.sin x
```

### `PhyslibColdAtoms.Scattering.ricJ'`

Slope of `ricJ`.

```lean
def PhyslibColdAtoms.Scattering.ricJ' (x : ℝ) : ℝ
```

Definition:

```lean
noncomputable def ricJ' (x : ℝ) : ℝ := Real.cos x / x - Real.sin x / x ^ 2 + Real.sin x
```

### `PhyslibColdAtoms.Scattering.ricY'`

Slope of `ricY`.

```lean
def PhyslibColdAtoms.Scattering.ricY' (x : ℝ) : ℝ
```

Definition:

```lean
noncomputable def ricY' (x : ℝ) : ℝ := Real.sin x / x + Real.cos x / x ^ 2 - Real.cos x
```

### `PhyslibColdAtoms.Scattering.IsFreeP`

A free p-wave `f` with slope `f'`: `f'' = (2/x² - 1) f`.

```lean
structure PhyslibColdAtoms.Scattering.IsFreeP (f f' : ℝ → ℝ) : Prop
```

Definition:

```lean
structure IsFreeP (f f' : ℝ → ℝ) : Prop where
  hasDerivAt : ∀ x, x ≠ 0 → HasDerivAt f (f' x) x
  hasDerivAt' : ∀ x, x ≠ 0 → HasDerivAt f' ((2 / x ^ 2 - 1) * f x) x
```

### `PhyslibColdAtoms.Scattering.isFreeP_ricJ`

```lean
theorem PhyslibColdAtoms.Scattering.isFreeP_ricJ :
  PhyslibColdAtoms.Scattering.IsFreeP PhyslibColdAtoms.Scattering.ricJ
    PhyslibColdAtoms.Scattering.ricJ'
```

### `PhyslibColdAtoms.Scattering.isFreeP_ricY`

```lean
theorem PhyslibColdAtoms.Scattering.isFreeP_ricY :
  PhyslibColdAtoms.Scattering.IsFreeP PhyslibColdAtoms.Scattering.ricY
    PhyslibColdAtoms.Scattering.ricY'
```

### `PhyslibColdAtoms.Scattering.ricJ_mul_ricY'`

The two free waves are independent: `ĵ ŷ' - ĵ' ŷ = 1`.

```lean
theorem PhyslibColdAtoms.Scattering.ricJ_mul_ricY' {x : ℝ} (hx : x ≠ 0) :
  PhyslibColdAtoms.Scattering.ricJ x * PhyslibColdAtoms.Scattering.ricY' x -
      PhyslibColdAtoms.Scattering.ricJ' x * PhyslibColdAtoms.Scattering.ricY x =
    1
```

Hypotheses:

- `hx : x ≠ 0`

## B. The wave of a short-range potential

### `PhyslibColdAtoms.Scattering.ShortRange.pWave`

**The radial part `v(r)` of the p-wave** at wave number `k`: the wave of `RegularSolution` with
`d = 4`.

```lean
def PhyslibColdAtoms.Scattering.ShortRange.pWave (S : PhyslibColdAtoms.Scattering.ShortRange) (k : ℝ) :
  ℝ → ℝ
```

Definition:

```lean
noncomputable def pWave (k : ℝ) : ℝ → ℝ := S.regular 4 k
```

### `PhyslibColdAtoms.Scattering.ShortRange.pFlux`

`r⁴ v'(r)`.

```lean
def PhyslibColdAtoms.Scattering.ShortRange.pFlux (S : PhyslibColdAtoms.Scattering.ShortRange)
  (k r : ℝ) : ℝ
```

Definition:

```lean
noncomputable def pFlux (k r : ℝ) : ℝ := S.flux 4 k r
```

### `PhyslibColdAtoms.Scattering.ShortRange.continuous_pWave`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.continuous_pWave (S : PhyslibColdAtoms.Scattering.ShortRange)
  (k : ℝ) : Continuous (S.pWave k)
```

### `PhyslibColdAtoms.Scattering.ShortRange.continuous_pFlux`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.continuous_pFlux (S : PhyslibColdAtoms.Scattering.ShortRange)
  (k : ℝ) : Continuous (S.pFlux k)
```

### `PhyslibColdAtoms.Scattering.ShortRange.hasDerivAt_pWave`

`v' = r⁻⁴ (r⁴v')`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.hasDerivAt_pWave (S : PhyslibColdAtoms.Scattering.ShortRange)
  (k : ℝ) {r : ℝ} (hr : S.core ≤ r) : HasDerivAt (S.pWave k) (S.pFlux k r / r ^ 4) r
```

Hypotheses:

- `hr : S.core ≤ r`

### `PhyslibColdAtoms.Scattering.ShortRange.pFlux_sub`

`(r⁴v')' = r⁴(U - k²)v`, integrated.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.pFlux_sub (S : PhyslibColdAtoms.Scattering.ShortRange)
  (k a b : ℝ) : S.pFlux k b - S.pFlux k a = ∫ (s : ℝ) in a..b, s ^ 4 * (S.coeff k s * S.pWave k s)
```

### `PhyslibColdAtoms.Scattering.ShortRange.hasDerivAt_pFlux`

`(r⁴v')' = r⁴(U - k²)v` where the potential is continuous.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.hasDerivAt_pFlux (S : PhyslibColdAtoms.Scattering.ShortRange)
  (k : ℝ) {r : ℝ} (hc : ContinuousAt S.U r) :
  HasDerivAt (S.pFlux k) (r ^ 4 * (S.coeff k r * S.pWave k r)) r
```

Hypotheses:

- `hc : ContinuousAt S.U r`

### `PhyslibColdAtoms.Scattering.ShortRange.hasDerivWithinAt_pFlux`

Outside the range only the kinetic term is left.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.hasDerivWithinAt_pFlux
  (S : PhyslibColdAtoms.Scattering.ShortRange) (k : ℝ) {r : ℝ} (hr : S.range ≤ r) :
  HasDerivWithinAt (S.pFlux k) (r ^ 4 * (-k ^ 2 * S.pWave k r)) (Set.Ici r) r
```

Hypotheses:

- `hr : S.range ≤ r`

### `PhyslibColdAtoms.Scattering.ShortRange.pWave_ne_zero_or_pFlux_ne_zero`

Value and flux of the wave never vanish together.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.pWave_ne_zero_or_pFlux_ne_zero
  (S : PhyslibColdAtoms.Scattering.ShortRange) (k : ℝ) {R : ℝ} (hR : 0 < R) (hcR : S.core ≤ R) :
  S.pWave k R ≠ 0 ∨ S.pFlux k R ≠ 0
```

Hypotheses:

- `hR : 0 < R`
- `hcR : S.core ≤ R`

## C. Outside the range

### `PhyslibColdAtoms.Scattering.ShortRange.pMatch`

The combination `u ∂ᵣf(kr) - u' f(kr)` with `u = r²v`, which does not depend on `r` outside the
range when `f` is a free wave.

```lean
def PhyslibColdAtoms.Scattering.ShortRange.pMatch (S : PhyslibColdAtoms.Scattering.ShortRange)
  (f f' : ℝ → ℝ) (k r : ℝ) : ℝ
```

Definition:

```lean
noncomputable def pMatch (f f' : ℝ → ℝ) (k r : ℝ) : ℝ :=
  r ^ 2 * S.pWave k r * (k * f' (k * r)) -
    (2 * r * S.pWave k r + S.pFlux k r / r ^ 2) * f (k * r)
```

### `PhyslibColdAtoms.Scattering.ShortRange.pMatch_eq`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.pMatch_eq {S : PhyslibColdAtoms.Scattering.ShortRange}
  {f f' : ℝ → ℝ} (hf : PhyslibColdAtoms.Scattering.IsFreeP f f') {k : ℝ} (hk : k ≠ 0)
  (hR : 0 < S.range) {r : ℝ} (hr : S.range ≤ r) : S.pMatch f f' k r = S.pMatch f f' k S.range
```

Hypotheses:

- `hf : PhyslibColdAtoms.Scattering.IsFreeP f f'`
- `hk : k ≠ 0`
- `hR : 0 < S.range`
- `hr : S.range ≤ r`

### `PhyslibColdAtoms.Scattering.ShortRange.pCos`

The coefficient of `ĵ(kr)` in the outside wave.

```lean
def PhyslibColdAtoms.Scattering.ShortRange.pCos (S : PhyslibColdAtoms.Scattering.ShortRange) (k : ℝ) : ℝ
```

Definition:

```lean
noncomputable def pCos (k : ℝ) : ℝ := S.pMatch ricY ricY' k S.range / k
```

### `PhyslibColdAtoms.Scattering.ShortRange.pSin`

Minus the coefficient of `ŷ(kr)` in the outside wave.

```lean
def PhyslibColdAtoms.Scattering.ShortRange.pSin (S : PhyslibColdAtoms.Scattering.ShortRange) (k : ℝ) : ℝ
```

Definition:

```lean
noncomputable def pSin (k : ℝ) : ℝ := S.pMatch ricJ ricJ' k S.range / k
```

### `PhyslibColdAtoms.Scattering.ShortRange.pWave_outside`

**The p-wave outside the range**: `r² v(r) = C ĵ(kr) - D ŷ(kr)`, with the slope to match. For
large `r` this is `sin(kr - π/2 + δ₁)` times a constant, with `tan δ₁ = D/C`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.pWave_outside {S : PhyslibColdAtoms.Scattering.ShortRange}
  {k : ℝ} (hk : k ≠ 0) (hR : 0 < S.range) {r : ℝ} (hr : S.range ≤ r) :
  r ^ 2 * S.pWave k r =
      S.pCos k * PhyslibColdAtoms.Scattering.ricJ (k * r) -
        S.pSin k * PhyslibColdAtoms.Scattering.ricY (k * r) ∧
    2 * r * S.pWave k r + S.pFlux k r / r ^ 2 =
      k *
        (S.pCos k * PhyslibColdAtoms.Scattering.ricJ' (k * r) -
          S.pSin k * PhyslibColdAtoms.Scattering.ricY' (k * r))
```

Hypotheses:

- `hk : k ≠ 0`
- `hR : 0 < S.range`
- `hr : S.range ≤ r`

### `PhyslibColdAtoms.Scattering.ShortRange.pCos_sq_add_pSin_sq_pos`

The outside wave is never zero.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.pCos_sq_add_pSin_sq_pos
  {S : PhyslibColdAtoms.Scattering.ShortRange} {k : ℝ} (hk : k ≠ 0) (hR : 0 < S.range) :
  0 < S.pCos k ^ 2 + S.pSin k ^ 2
```

Hypotheses:

- `hk : k ≠ 0`
- `hR : 0 < S.range`

## D. The amplitude

### `PhyslibColdAtoms.Scattering.ShortRange.pAmplitude`

**The p-wave amplitude** `f₁ = (D/k)/(C - iD) = e^{iδ₁} sin δ₁/k`.

```lean
def PhyslibColdAtoms.Scattering.ShortRange.pAmplitude (S : PhyslibColdAtoms.Scattering.ShortRange)
  (k : ℝ) : ℂ
```

Definition:

```lean
noncomputable def pAmplitude (k : ℝ) : ℂ := (S.pSin k / k : ℝ) / (S.pCos k - Complex.I * S.pSin k)
```

### `PhyslibColdAtoms.Scattering.ShortRange.normSq_pDenominator`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.normSq_pDenominator
  (S : PhyslibColdAtoms.Scattering.ShortRange) (k : ℝ) :
  ‖↑(S.pCos k) - Complex.I * ↑(S.pSin k)‖ ^ 2 = S.pCos k ^ 2 + S.pSin k ^ 2
```

### `PhyslibColdAtoms.Scattering.ShortRange.norm_pAmplitude_sq`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.norm_pAmplitude_sq
  (S : PhyslibColdAtoms.Scattering.ShortRange) (k : ℝ) :
  ‖S.pAmplitude k‖ ^ 2 = (S.pSin k / k) ^ 2 / (S.pCos k ^ 2 + S.pSin k ^ 2)
```

### `PhyslibColdAtoms.Scattering.ShortRange.pAmplitude_wave`

Outside the range a multiple of `r²v` is the incoming p-wave `ĵ(kr)` plus
`k f₁ e^{ikr}(1/kr - i)`, a wave that only goes outwards.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.pAmplitude_wave {S : PhyslibColdAtoms.Scattering.ShortRange}
  {k : ℝ} (hk : k ≠ 0) (hR : 0 < S.range) {r : ℝ} (hr : S.range ≤ r) :
  ↑(r ^ 2 * S.pWave k r) / (↑(S.pCos k) - Complex.I * ↑(S.pSin k)) =
    ↑(PhyslibColdAtoms.Scattering.ricJ (k * r)) +
      ↑k * S.pAmplitude k * (Complex.exp (Complex.I * ↑(k * r)) * (1 / ↑(k * r) - Complex.I))
```

Hypotheses:

- `hk : k ≠ 0`
- `hR : 0 < S.range`
- `hr : S.range ≤ r`

### `PhyslibColdAtoms.Scattering.ShortRange.im_pAmplitude`

**Optical theorem** for the p-wave: `Im f₁ = k|f₁|²`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.im_pAmplitude {S : PhyslibColdAtoms.Scattering.ShortRange}
  {k : ℝ} (hk : k ≠ 0) (hR : 0 < S.range) : (S.pAmplitude k).im = k * ‖S.pAmplitude k‖ ^ 2
```

Hypotheses:

- `hk : k ≠ 0`
- `hR : 0 < S.range`

### `PhyslibColdAtoms.Scattering.ShortRange.pAmplitude_le`

**Unitarity**: `|f₁|² ≤ 1/k²`, whatever the potential.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.pAmplitude_le {S : PhyslibColdAtoms.Scattering.ShortRange}
  {k : ℝ} (hk : k ≠ 0) (hR : 0 < S.range) : ‖S.pAmplitude k‖ ^ 2 ≤ 1 / k ^ 2
```

Hypotheses:

- `hk : k ≠ 0`
- `hR : 0 < S.range`

## E. Zero energy: the scattering volume

### `PhyslibColdAtoms.Scattering.ShortRange.pFar`

Value of the zero-energy wave far away. It is zero at a p-wave resonance.

```lean
def PhyslibColdAtoms.Scattering.ShortRange.pFar (S : PhyslibColdAtoms.Scattering.ShortRange) : ℝ
```

Definition:

```lean
noncomputable def pFar : ℝ := S.pWave 0 S.range + S.pFlux 0 S.range / (3 * S.range ^ 3)
```

### `PhyslibColdAtoms.Scattering.ShortRange.scatteringVolume`

**The scattering volume** `V_p`: outside the range the zero-energy p-wave is
`(x·e)(1 - 3V_p/r³)` times a constant. It is meaningful away from a resonance, `S.pFar ≠ 0`.

```lean
def PhyslibColdAtoms.Scattering.ShortRange.scatteringVolume
  (S : PhyslibColdAtoms.Scattering.ShortRange) : ℝ
```

Definition:

```lean
noncomputable def scatteringVolume : ℝ := S.pFlux 0 S.range / (9 * S.pFar)
```

### `PhyslibColdAtoms.Scattering.ShortRange.pWave_zero_eq`

The zero-energy wave outside the range.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.pWave_zero_eq {S : PhyslibColdAtoms.Scattering.ShortRange}
  (hR : 0 < S.range) (hA : S.pFar ≠ 0) {r : ℝ} (hr : S.range ≤ r) :
  S.pWave 0 r = S.pFar * (1 - 3 * S.scatteringVolume / r ^ 3)
```

Hypotheses:

- `hR : 0 < S.range`
- `hA : S.pFar ≠ 0`
- `hr : S.range ≤ r`

### `PhyslibColdAtoms.Scattering.ShortRange.eq_scatteringVolume`

**The scattering volume is unique**: if the zero-energy wave is `C(1 - 3b/r³)` outside the range
with `C ≠ 0`, then `b = V_p`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.eq_scatteringVolume
  {S : PhyslibColdAtoms.Scattering.ShortRange} (hR : 0 < S.range) {b C : ℝ} (hC : C ≠ 0)
  (h : ∀ (r : ℝ), S.range ≤ r → S.pWave 0 r = C * (1 - 3 * b / r ^ 3)) :
  S.pFar ≠ 0 ∧ b = S.scatteringVolume
```

Hypotheses:

- `hR : 0 < S.range`
- `hC : C ≠ 0`
- `h : ∀ (r : ℝ), S.range ≤ r → S.pWave 0 r = C * (1 - 3 * b / r ^ 3)`

### `PhyslibColdAtoms.Scattering.hardSphere_scatteringVolume`

**A hard sphere has the scattering volume `R³/3`.**

```lean
theorem PhyslibColdAtoms.Scattering.hardSphere_scatteringVolume {R : ℝ} (hR : 0 < R) :
  (PhyslibColdAtoms.Scattering.hardSphere R ⋯).pFar ≠ 0 ∧
    (PhyslibColdAtoms.Scattering.hardSphere R ⋯).scatteringVolume = R ^ 3 / 3
```

Hypotheses:

- `hR : 0 < R`

## F. The threshold law

### `PhyslibColdAtoms.Scattering.ShortRange.tendsto_mul_range`

`kR → 0` as `k → 0`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.tendsto_mul_range {R : ℝ} (hR : 0 < R) :
  Filter.Tendsto (fun k => k * R) (nhdsWithin 0 {0}ᶜ) (nhdsWithin 0 {0}ᶜ)
```

Hypotheses:

- `hR : 0 < R`

### `PhyslibColdAtoms.Scattering.ShortRange.tendsto_ricJ_div`

`(sin x - x cos x)/x³ → 1/3`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.tendsto_ricJ_div :
  Filter.Tendsto (fun x => PhyslibColdAtoms.Scattering.ricJ x / x ^ 2) (nhdsWithin 0 {0}ᶜ)
    (nhds (1 / 3))
```

### `PhyslibColdAtoms.Scattering.ShortRange.tendsto_ricJ'_div`

`ĵ'(x)/x → 2/3`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.tendsto_ricJ'_div :
  Filter.Tendsto (fun x => PhyslibColdAtoms.Scattering.ricJ' x / x) (nhdsWithin 0 {0}ᶜ)
    (nhds (2 / 3))
```

### `PhyslibColdAtoms.Scattering.ShortRange.tendsto_ricY`

`x ŷ(x) → -1` and `x² ŷ'(x) → 1`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.tendsto_ricY :
  Filter.Tendsto (fun x => x * PhyslibColdAtoms.Scattering.ricY x) (nhdsWithin 0 {0}ᶜ) (nhds (-1)) ∧
    Filter.Tendsto (fun x => x ^ 2 * PhyslibColdAtoms.Scattering.ricY' x) (nhdsWithin 0 {0}ᶜ)
      (nhds 1)
```

### `PhyslibColdAtoms.Scattering.ShortRange.tendsto_pWave_pFlux`

Value and flux at the range tend to those at zero energy.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.tendsto_pWave_pFlux
  (S : PhyslibColdAtoms.Scattering.ShortRange) :
  Filter.Tendsto (fun k => S.pWave k S.range) (nhds 0) (nhds (S.pWave 0 S.range)) ∧
    Filter.Tendsto (fun k => S.pFlux k S.range) (nhds 0) (nhds (S.pFlux 0 S.range))
```

### `PhyslibColdAtoms.Scattering.ShortRange.tendsto_pSin_div`

At low energy `D/k → -r⁴v'/3`, taken from the zero-energy wave.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.tendsto_pSin_div {S : PhyslibColdAtoms.Scattering.ShortRange}
  (hR : 0 < S.range) :
  Filter.Tendsto (fun k => S.pSin k / k) (nhdsWithin 0 {0}ᶜ) (nhds (-S.pFlux 0 S.range / 3))
```

Hypotheses:

- `hR : 0 < S.range`

### `PhyslibColdAtoms.Scattering.ShortRange.tendsto_pCos_mul`

At low energy `k²C → 3v(∞)`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.tendsto_pCos_mul {S : PhyslibColdAtoms.Scattering.ShortRange}
  (hR : 0 < S.range) :
  Filter.Tendsto (fun k => k ^ 2 * S.pCos k) (nhdsWithin 0 {0}ᶜ) (nhds (3 * S.pFar))
```

Hypotheses:

- `hR : 0 < S.range`

### `PhyslibColdAtoms.Scattering.ShortRange.neg_pFlux_div`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.neg_pFlux_div {S : PhyslibColdAtoms.Scattering.ShortRange}
  (hA : S.pFar ≠ 0) : -S.pFlux 0 S.range / 3 / (3 * S.pFar) = -S.scatteringVolume
```

Hypotheses:

- `hA : S.pFar ≠ 0`

### `PhyslibColdAtoms.Scattering.ShortRange.tendsto_tan_pWave`

**Wigner's threshold law for the p-wave**: `tan δ₁/k³ → -V_p`, with `tan δ₁ = D/C`. The phase
shift vanishes like `k³`, not like `k` as in the s-wave.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.tendsto_tan_pWave
  {S : PhyslibColdAtoms.Scattering.ShortRange} (hR : 0 < S.range) (hA : S.pFar ≠ 0) :
  Filter.Tendsto (fun k => S.pSin k / S.pCos k / k ^ 3) (nhdsWithin 0 {0}ᶜ)
    (nhds (-S.scatteringVolume))
```

Hypotheses:

- `hR : 0 < S.range`
- `hA : S.pFar ≠ 0`

### `PhyslibColdAtoms.Scattering.ShortRange.tendsto_pAmplitude`

**The p-wave amplitude at low energy**: `f₁/k² → -V_p`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.tendsto_pAmplitude
  {S : PhyslibColdAtoms.Scattering.ShortRange} (hR : 0 < S.range) (hA : S.pFar ≠ 0) :
  Filter.Tendsto (fun k => S.pAmplitude k / ↑k ^ 2) (nhdsWithin 0 {0}ᶜ)
    (nhds ↑(-S.scatteringVolume))
```

Hypotheses:

- `hR : 0 < S.range`
- `hA : S.pFar ≠ 0`

## G. Cross-sections

### `PhyslibColdAtoms.Scattering.pScattering`

The scattering amplitude `3f₁ (n·e)` of the p-wave for a beam along the unit vector `e`.

```lean
def PhyslibColdAtoms.Scattering.pScattering (e : PhyslibColdAtoms.Scattering.Space3) (f : ℂ)
  (n : ↑PhyslibColdAtoms.Scattering.Direction) : ℂ
```

Definition:

```lean
noncomputable def pScattering (e : Space3) (f : ℂ) (n : Direction) : ℂ :=
  3 * f * (inner ℝ (n : Space3) e : ℝ)
```

### `PhyslibColdAtoms.Scattering.continuous_pScattering`

```lean
theorem PhyslibColdAtoms.Scattering.continuous_pScattering (e : PhyslibColdAtoms.Scattering.Space3)
  (f : ℂ) : Continuous (PhyslibColdAtoms.Scattering.pScattering e f)
```

### `PhyslibColdAtoms.Scattering.pScattering_neg`

The p-wave is odd.

```lean
theorem PhyslibColdAtoms.Scattering.pScattering_neg (e : PhyslibColdAtoms.Scattering.Space3) (f : ℂ)
  (n : ↑PhyslibColdAtoms.Scattering.Direction) :
  PhyslibColdAtoms.Scattering.pScattering e f (-n) = -PhyslibColdAtoms.Scattering.pScattering e f n
```

### `PhyslibColdAtoms.Scattering.totalCrossSection_pScattering`

**`σ = 12π|f₁|²`** for the p-wave of different atoms.

```lean
theorem PhyslibColdAtoms.Scattering.totalCrossSection_pScattering {e : PhyslibColdAtoms.Scattering.Space3}
  (he : ‖e‖ = 1) (f : ℂ) :
  PhyslibColdAtoms.Scattering.totalCrossSection (PhyslibColdAtoms.Scattering.pScattering e f) =
    12 * Real.pi * ‖f‖ ^ 2
```

Hypotheses:

- `he : ‖e‖ = 1`

### `PhyslibColdAtoms.Scattering.crossSection_s_add_p`

**s-wave and p-wave together**: different atoms have `4π|f₀|² + 12π|f₁|²`, identical bosons only
`8π|f₀|²` and identical fermions only `24π|f₁|²`.

```lean
theorem PhyslibColdAtoms.Scattering.crossSection_s_add_p {e : PhyslibColdAtoms.Scattering.Space3}
  (he : ‖e‖ = 1) (f₀ f₁ : ℂ) :
  (PhyslibColdAtoms.Scattering.totalCrossSection fun n =>
        f₀ + PhyslibColdAtoms.Scattering.pScattering e f₁ n) =
      4 * Real.pi * ‖f₀‖ ^ 2 + 12 * Real.pi * ‖f₁‖ ^ 2 ∧
    (PhyslibColdAtoms.Scattering.identicalCrossSection 1 fun n =>
          f₀ + PhyslibColdAtoms.Scattering.pScattering e f₁ n) =
        8 * Real.pi * ‖f₀‖ ^ 2 ∧
      (PhyslibColdAtoms.Scattering.identicalCrossSection (-1) fun n =>
          f₀ + PhyslibColdAtoms.Scattering.pScattering e f₁ n) =
        24 * Real.pi * ‖f₁‖ ^ 2
```

Hypotheses:

- `he : ‖e‖ = 1`

### `PhyslibColdAtoms.Scattering.ShortRange.tendsto_crossSection_fermions`

**Identical fermions stop colliding at low energy**: the p-wave cross-section is
`24πV_p² k⁴` to leading order, for every short-range potential away from a p-wave resonance.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.tendsto_crossSection_fermions
  {S : PhyslibColdAtoms.Scattering.ShortRange} (hR : 0 < S.range) (hA : S.pFar ≠ 0)
  {e : PhyslibColdAtoms.Scattering.Space3} (he : ‖e‖ = 1) :
  Filter.Tendsto
    (fun k =>
      (PhyslibColdAtoms.Scattering.identicalCrossSection (-1) fun n =>
          S.amplitude k + PhyslibColdAtoms.Scattering.pScattering e (S.pAmplitude k) n) /
        k ^ 4)
    (nhdsWithin 0 {0}ᶜ) (nhds (24 * Real.pi * S.scatteringVolume ^ 2))
```

Hypotheses:

- `hR : 0 < S.range`
- `hA : S.pFar ≠ 0`
- `he : ‖e‖ = 1`

### `PhyslibColdAtoms.Scattering.ShortRange.tendsto_crossSection_bosons_s_add_p`

**Bosons keep colliding**: with the same two waves their cross-section tends to `8πa²`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.tendsto_crossSection_bosons_s_add_p
  {S : PhyslibColdAtoms.Scattering.ShortRange} (hp : S.p 0 S.range ≠ 0)
  {e : PhyslibColdAtoms.Scattering.Space3} (he : ‖e‖ = 1) :
  Filter.Tendsto
    (fun k =>
      PhyslibColdAtoms.Scattering.identicalCrossSection 1 fun n =>
        S.amplitude k + PhyslibColdAtoms.Scattering.pScattering e (S.pAmplitude k) n)
    (nhdsWithin 0 {0}ᶜ) (nhds (8 * Real.pi * S.scatteringLength ^ 2))
```

Hypotheses:

- `hp : S.p 0 S.range ≠ 0`
- `he : ‖e‖ = 1`
