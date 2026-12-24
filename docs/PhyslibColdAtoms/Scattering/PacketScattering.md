# Wave packets in a potential: how much is not an s-wave

Module `PhyslibColdAtoms.Scattering.PacketScattering`, source [`PhyslibColdAtoms/Scattering/PacketScattering.lean`](../../../PhyslibColdAtoms/Scattering/PacketScattering.lean).

## Overview

The relative motion of two atoms is a square-integrable function `φ k` of the relative wave vector,
in turns per length. The kinetic energy multiplies it by a phase `e^{-iω(k)t}`; the potential `W`
multiplies its Fourier transform, the function of the distance vector `r`. All results hold to all
orders in the potential, for every packet, and with **every** partial wave included.

## Key results

* `norm_potentialOp_free_le` : if the free wave vanishes at `r = 0` at all times, the potential does
  at most `2π ∫|k||φ|dk · (∫W²|r|²dr)^{1/2}` to it.
* `norm_scattered_le_of_odd` : **fermions stop colliding.** For an odd packet the scattered wave has
  at most the norm `(t/ħ)` times that, and for wave vectors up to `q` this is of order `q`
  (`norm_scattered_le_of_odd_of_le`). No partial wave is left out.
* `norm_scattered_le` : without the symmetry it is at most `(t/ħ)∫|φ|dk·(∫W²dr)^{1/2}`.
* `norm_anisotropy_le` : **the scattered wave of any packet is even over all directions** up to
  `(t/ħ) 4π ∫|k||φ|dk · (∫W²|r|²dr)^{1/2}`; this one number bounds the p-wave, the d-wave and all
  higher waves together.

## Hypotheses

The potential is measurable and bounded, with a finite `∫W²|r|²`; its tail may be long, as `1/r⁶`.
A hard core is not covered; for sharp momenta `HigherWaves` has a bound that does not depend on
the height of the potential. The bounds grow with the time, because a packet that stays at the
potential keeps scattering.

### `PhyslibColdAtoms.Scattering.Packet`

Wave packets: square-integrable functions of the wave vector.

```lean
abbrev PhyslibColdAtoms.Scattering.Packet.{u_1} (S : Type u_1) [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] :
  AddSubgroup (S →ₘ[MeasureTheory.volume] ℂ)
```

Definition:

```lean
noncomputable abbrev Packet := Lp ℂ 2 (volume : Measure S)
```

## A. Multiplication by a bounded function

### `PhyslibColdAtoms.Scattering.memLp_mul_packet`

```lean
theorem PhyslibColdAtoms.Scattering.memLp_mul_packet.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {m : S → ℂ}
  (hm : Measurable m) {C : ℝ} (hC : ∀ (x : S), ‖m x‖ ≤ C)
  (f : ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  MeasureTheory.MemLp (fun x => m x * ↑↑f x) 2 MeasureTheory.volume
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hm : Measurable m`
- `hC : ∀ (x : S), ‖m x‖ ≤ C`

### `PhyslibColdAtoms.Scattering.norm_sq_packet`

```lean
theorem PhyslibColdAtoms.Scattering.norm_sq_packet.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S]
  (f : ↥(PhyslibColdAtoms.Scattering.Packet S)) : ‖f‖ ^ 2 = ∫ (x : S), ‖↑↑f x‖ ^ 2
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`

### `PhyslibColdAtoms.Scattering.norm_packet_le_of_ae`

```lean
theorem PhyslibColdAtoms.Scattering.norm_packet_le_of_ae.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S]
  {f g : ↥(PhyslibColdAtoms.Scattering.Packet S)} {C : ℝ} (h : ∀ᵐ (x : S), ‖↑↑f x‖ ≤ C * ‖↑↑g x‖) :
  ‖f‖ ≤ C * ‖g‖
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `h : ∀ᵐ (x : S), ‖↑↑f x‖ ≤ C * ‖↑↑g x‖`

### `PhyslibColdAtoms.Scattering.mulBy`

Multiplication by a bounded function.

```lean
def PhyslibColdAtoms.Scattering.mulBy.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] (m : S → ℂ)
  (hm : Measurable m) (C : ℝ) (hC : ∀ (x : S), ‖m x‖ ≤ C) :
  ↥(PhyslibColdAtoms.Scattering.Packet S) →L[ℂ] ↥(PhyslibColdAtoms.Scattering.Packet S)
```

Definition:

```lean
noncomputable def mulBy (m : S → ℂ) (hm : Measurable m) (C : ℝ) (hC : ∀ x, ‖m x‖ ≤ C) :
    Packet S →L[ℂ] Packet S :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_mul_packet hm hC f).toLp _
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add f g] with x hx
        rw [hx, Pi.add_apply, Pi.add_apply, mul_add]
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul c f] with x hx
        rw [hx, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring }
    |C| fun f => by
      refine norm_packet_le_of_ae ?_
      filter_upwards [(memLp_mul_packet hm hC f).coeFn_toLp] with x hx
      rw [LinearMap.coe_mk, AddHom.coe_mk, hx, norm_mul]
      exact mul_le_mul_of_nonneg_right ((hC x).trans (le_abs_self C)) (norm_nonneg _)
```

### `PhyslibColdAtoms.Scattering.coeFn_mulBy`

```lean
theorem PhyslibColdAtoms.Scattering.coeFn_mulBy.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {m : S → ℂ}
  (hm : Measurable m) {C : ℝ} (hC : ∀ (x : S), ‖m x‖ ≤ C)
  (f : ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  ↑↑((PhyslibColdAtoms.Scattering.mulBy m hm C hC) f) =ᵐ[MeasureTheory.volume] fun x => m x * ↑↑f x
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hm : Measurable m`
- `hC : ∀ (x : S), ‖m x‖ ≤ C`

## B. Free motion

### `PhyslibColdAtoms.Scattering.freePhase`

The phase `e^{-iω(k)t}`.

```lean
def PhyslibColdAtoms.Scattering.freePhase.{u_1} {S : Type u_1} (ω : S → ℝ) (t : ℝ) (k : S) : ℂ
```

Definition:

```lean
noncomputable def freePhase (ω : S → ℝ) (t : ℝ) (k : S) : ℂ := ph (-(ω k * t))
```

### `PhyslibColdAtoms.Scattering.measurable_freePhase`

```lean
theorem PhyslibColdAtoms.Scattering.measurable_freePhase.{u_1} {S : Type u_1} [MeasurableSpace S]
  {ω : S → ℝ} (hω : Measurable ω) (t : ℝ) : Measurable (PhyslibColdAtoms.Scattering.freePhase ω t)
```

Hypotheses:

- `hω : Measurable ω`

### `PhyslibColdAtoms.Scattering.norm_freePhase`

```lean
theorem PhyslibColdAtoms.Scattering.norm_freePhase.{u_1} {S : Type u_1} (ω : S → ℝ) (t : ℝ) (k : S) :
  ‖PhyslibColdAtoms.Scattering.freePhase ω t k‖ ≤ 1
```

### `PhyslibColdAtoms.Scattering.freeMotion`

Free motion for the time `t`: every wave vector turns its phase with its own frequency.

```lean
def PhyslibColdAtoms.Scattering.freeMotion.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] (ω : S → ℝ)
  (hω : Measurable ω) (t : ℝ) :
  ↥(PhyslibColdAtoms.Scattering.Packet S) ≃ₗᵢ[ℂ] ↥(PhyslibColdAtoms.Scattering.Packet S)
```

Definition:

```lean
noncomputable def freeMotion (ω : S → ℝ) (hω : Measurable ω) (t : ℝ) : Packet S ≃ₗᵢ[ℂ] Packet S where
  toLinearEquiv := LinearEquiv.ofLinearMap
    (mulBy (freePhase ω t) (measurable_freePhase hω t) 1 (norm_freePhase ω t) :
      Packet S →ₗ[ℂ] Packet S)
    (mulBy (freePhase ω (-t)) (measurable_freePhase hω (-t)) 1 (norm_freePhase ω (-t)) :
      Packet S →ₗ[ℂ] Packet S)
    (LinearMap.ext fun f => by
      refine Lp.ext ?_
      have h1 := coeFn_mulBy (measurable_freePhase hω (-t)) (norm_freePhase ω (-t)) f
      filter_upwards [coeFn_mulBy (measurable_freePhase hω t) (norm_freePhase ω t)
        (mulBy (freePhase ω (-t)) (measurable_freePhase hω (-t)) 1 (norm_freePhase ω (-t)) f), h1]
        with x hx hx1
      simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, LinearMap.id_apply]
      rw [hx, hx1, ← mul_assoc, freePhase, freePhase, ← ph_add]
      simp)
    (LinearMap.ext fun f => by
      refine Lp.ext ?_
      have h1 := coeFn_mulBy (measurable_freePhase hω t) (norm_freePhase ω t) f
      filter_upwards [coeFn_mulBy (measurable_freePhase hω (-t)) (norm_freePhase ω (-t))
        (mulBy (freePhase ω t) (measurable_freePhase hω t) 1 (norm_freePhase ω t) f), h1]
        with x hx hx1
      simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, LinearMap.id_apply]
      rw [hx, hx1, ← mul_assoc, freePhase, freePhase, ← ph_add]
      simp)
  norm_map' f := by
    have h1 := coeFn_mulBy (measurable_freePhase hω t) (norm_freePhase ω t) f
    have h2 : ‖mulBy (freePhase ω t) (measurable_freePhase hω t) 1 (norm_freePhase ω t) f‖ ^ 2 =
        ‖f‖ ^ 2 := by
      rw [norm_sq_packet, norm_sq_packet]
      refine integral_congr_ae ?_
      filter_upwards [h1] with x hx
      rw [hx, norm_mul, freePhase, norm_ph, one_mul]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2
```

### `PhyslibColdAtoms.Scattering.coeFn_freeMotion`

```lean
theorem PhyslibColdAtoms.Scattering.coeFn_freeMotion.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ω : S → ℝ}
  (hω : Measurable ω) (t : ℝ) (f : ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  ↑↑((PhyslibColdAtoms.Scattering.freeMotion ω hω t) f) =ᵐ[MeasureTheory.volume] fun k =>
    PhyslibColdAtoms.Scattering.freePhase ω t k * ↑↑f k
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hω : Measurable ω`

### `PhyslibColdAtoms.Scattering.continuous_freeMotion`

The free motion of a packet is continuous in time.

```lean
theorem PhyslibColdAtoms.Scattering.continuous_freeMotion.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ω : S → ℝ}
  (hω : Measurable ω) (f : ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  Continuous fun t => (PhyslibColdAtoms.Scattering.freeMotion ω hω t) f
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hω : Measurable ω`

## C. The potential

### `PhyslibColdAtoms.Scattering.potentialOp`

The potential `W`, a bounded function of the distance vector, acting on functions of the wave
vector.

```lean
def PhyslibColdAtoms.Scattering.potentialOp.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] (W : S → ℝ)
  (hW : Measurable W) (C : ℝ) (hC : ∀ (r : S), |W r| ≤ C) :
  ↥(PhyslibColdAtoms.Scattering.Packet S) →L[ℂ] ↥(PhyslibColdAtoms.Scattering.Packet S)
```

Definition:

```lean
noncomputable def potentialOp (W : S → ℝ) (hW : Measurable W) (C : ℝ) (hC : ∀ r, |W r| ≤ C) :
    Packet S →L[ℂ] Packet S :=
  ((Lp.fourierTransformₗᵢ S ℂ).symm.toContinuousLinearEquiv : Packet S →L[ℂ] Packet S) ∘L
    mulBy (fun r => (W r : ℂ)) (by fun_prop) C (fun r => by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hC r) ∘L
    ((Lp.fourierTransformₗᵢ S ℂ).toContinuousLinearEquiv : Packet S →L[ℂ] Packet S)
```

### `PhyslibColdAtoms.Scattering.potentialOp_apply`

```lean
theorem PhyslibColdAtoms.Scattering.potentialOp_apply.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {W : S → ℝ}
  {hW : Measurable W} {C : ℝ} {hC : ∀ (r : S), |W r| ≤ C}
  (f : ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  (PhyslibColdAtoms.Scattering.potentialOp W hW C hC) f =
    (MeasureTheory.Lp.fourierTransformₗᵢ S ℂ).symm
      ((PhyslibColdAtoms.Scattering.mulBy (fun r => ↑(W r)) ⋯ C ⋯) (FourierTransform.fourier f))
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hW : Measurable W`
- `hC : ∀ (r : S), |W r| ≤ C`

### `PhyslibColdAtoms.Scattering.isSymmetric_potentialOp`

A real potential is a symmetric operator.

```lean
theorem PhyslibColdAtoms.Scattering.isSymmetric_potentialOp.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {W : S → ℝ}
  {hW : Measurable W} {C : ℝ} {hC : ∀ (r : S), |W r| ≤ C} :
  (↑(PhyslibColdAtoms.Scattering.potentialOp W hW C hC)).IsSymmetric
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hW : Measurable W`
- `hC : ∀ (r : S), |W r| ≤ C`

### `PhyslibColdAtoms.Scattering.norm_sq_potentialOp`

What the potential does to a packet, as an integral over the distance.

```lean
theorem PhyslibColdAtoms.Scattering.norm_sq_potentialOp.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {W : S → ℝ}
  {hW : Measurable W} {C : ℝ} {hC : ∀ (r : S), |W r| ≤ C}
  (f : ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  ‖(PhyslibColdAtoms.Scattering.potentialOp W hW C hC) f‖ ^ 2 =
    ∫ (r : S), W r ^ 2 * ‖↑↑(FourierTransform.fourier f) r‖ ^ 2
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hW : Measurable W`
- `hC : ∀ (r : S), |W r| ≤ C`

### `PhyslibColdAtoms.Scattering.norm_potentialOp_le_of_bound`

The potential on a packet whose Fourier transform is bounded by `D·h`.

```lean
theorem PhyslibColdAtoms.Scattering.norm_potentialOp_le_of_bound.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {W : S → ℝ}
  {hW : Measurable W} {C : ℝ} {hC : ∀ (r : S), |W r| ≤ C}
  {f : ↥(PhyslibColdAtoms.Scattering.Packet S)} {h : S → ℝ} {D : ℝ} (hD : 0 ≤ D)
  (hb : ∀ᵐ (r : S), ‖↑↑(FourierTransform.fourier f) r‖ ≤ D * h r)
  (hi : MeasureTheory.Integrable (fun r => W r ^ 2 * h r ^ 2) MeasureTheory.volume) :
  ‖(PhyslibColdAtoms.Scattering.potentialOp W hW C hC) f‖ ≤ D * √(∫ (r : S), W r ^ 2 * h r ^ 2)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hW : Measurable W`
- `hC : ∀ (r : S), |W r| ≤ C`
- `hD : 0 ≤ D`
- `hb : ∀ᵐ (r : S), ‖↑↑(FourierTransform.fourier f) r‖ ≤ D * h r`
- `hi : MeasureTheory.Integrable (fun r => W r ^ 2 * h r ^ 2) MeasureTheory.volume`

### `PhyslibColdAtoms.Scattering.integrable_freePhase_mul`

```lean
theorem PhyslibColdAtoms.Scattering.integrable_freePhase_mul.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ω : S → ℝ}
  {φ : ↥(PhyslibColdAtoms.Scattering.Packet S)} (hω : Measurable ω)
  (h1 : MeasureTheory.Integrable (↑↑φ) MeasureTheory.volume) (s : ℝ) :
  MeasureTheory.Integrable (fun k => PhyslibColdAtoms.Scattering.freePhase ω s k * ↑↑φ k)
    MeasureTheory.volume
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hω : Measurable ω`
- `h1 : MeasureTheory.Integrable (↑↑φ) MeasureTheory.volume`

### `PhyslibColdAtoms.Scattering.fourier_freeMotion_ae`

The free packet as a function of the distance vector is a Fourier integral.

```lean
theorem PhyslibColdAtoms.Scattering.fourier_freeMotion_ae.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ω : S → ℝ}
  {hω : Measurable ω} {φ : ↥(PhyslibColdAtoms.Scattering.Packet S)}
  (h1 : MeasureTheory.Integrable (↑↑φ) MeasureTheory.volume) (s : ℝ) :
  ↑↑(FourierTransform.fourier
          ((PhyslibColdAtoms.Scattering.freeMotion ω hω s) φ)) =ᵐ[MeasureTheory.volume]
    FourierTransform.fourier fun k => PhyslibColdAtoms.Scattering.freePhase ω s k * ↑↑φ k
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hω : Measurable ω`
- `h1 : MeasureTheory.Integrable (↑↑φ) MeasureTheory.volume`

### `PhyslibColdAtoms.Scattering.norm_fourier_free_le`

At every distance the free packet is at most `∫|φ|`.

```lean
theorem PhyslibColdAtoms.Scattering.norm_fourier_free_le.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ω : S → ℝ}
  {φ : ↥(PhyslibColdAtoms.Scattering.Packet S)} (s : ℝ) (r : S) :
  ‖FourierTransform.fourier (fun k => PhyslibColdAtoms.Scattering.freePhase ω s k * ↑↑φ k) r‖ ≤
    ∫ (k : S), ‖↑↑φ k‖
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`

### `PhyslibColdAtoms.Scattering.norm_fourier_free_le_mul`

A free packet that vanishes at distance zero is at most `2π|r|∫|k||φ|` at the distance `r`.

```lean
theorem PhyslibColdAtoms.Scattering.norm_fourier_free_le_mul.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ω : S → ℝ}
  {φ : ↥(PhyslibColdAtoms.Scattering.Packet S)}
  (h1 : MeasureTheory.Integrable (↑↑φ) MeasureTheory.volume)
  (hk : MeasureTheory.Integrable (fun k => ‖k‖ * ‖↑↑φ k‖) MeasureTheory.volume) (s : ℝ)
  (h0 : ∫ (k : S), PhyslibColdAtoms.Scattering.freePhase ω s k * ↑↑φ k = 0) (hω : Measurable ω)
  (r : S) :
  ‖FourierTransform.fourier (fun k => PhyslibColdAtoms.Scattering.freePhase ω s k * ↑↑φ k) r‖ ≤
    (2 * Real.pi * ∫ (k : S), ‖k‖ * ‖↑↑φ k‖) * ‖r‖
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `h1 : MeasureTheory.Integrable (↑↑φ) MeasureTheory.volume`
- `hk : MeasureTheory.Integrable (fun k => ‖k‖ * ‖↑↑φ k‖) MeasureTheory.volume`
- `h0 : ∫ (k : S), PhyslibColdAtoms.Scattering.freePhase ω s k * ↑↑φ k = 0`
- `hω : Measurable ω`

### `PhyslibColdAtoms.Scattering.norm_potentialOp_free_le`

**The potential hardly meets a wave that vanishes at distance zero.**

```lean
theorem PhyslibColdAtoms.Scattering.norm_potentialOp_free_le.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {W : S → ℝ}
  {hW : Measurable W} {C : ℝ} {hC : ∀ (r : S), |W r| ≤ C} {ω : S → ℝ} {hω : Measurable ω}
  {φ : ↥(PhyslibColdAtoms.Scattering.Packet S)}
  (h1 : MeasureTheory.Integrable (↑↑φ) MeasureTheory.volume)
  (hk : MeasureTheory.Integrable (fun k => ‖k‖ * ‖↑↑φ k‖) MeasureTheory.volume)
  (hr : MeasureTheory.Integrable (fun r => W r ^ 2 * ‖r‖ ^ 2) MeasureTheory.volume) (s : ℝ)
  (h0 : ∫ (k : S), PhyslibColdAtoms.Scattering.freePhase ω s k * ↑↑φ k = 0) :
  ‖(PhyslibColdAtoms.Scattering.potentialOp W hW C hC)
        ((PhyslibColdAtoms.Scattering.freeMotion ω hω s) φ)‖ ≤
    (2 * Real.pi * ∫ (k : S), ‖k‖ * ‖↑↑φ k‖) * √(∫ (r : S), W r ^ 2 * ‖r‖ ^ 2)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hW : Measurable W`
- `hC : ∀ (r : S), |W r| ≤ C`
- `hω : Measurable ω`
- `h1 : MeasureTheory.Integrable (↑↑φ) MeasureTheory.volume`
- `hk : MeasureTheory.Integrable (fun k => ‖k‖ * ‖↑↑φ k‖) MeasureTheory.volume`
- `hr : MeasureTheory.Integrable (fun r => W r ^ 2 * ‖r‖ ^ 2) MeasureTheory.volume`
- `h0 : ∫ (k : S), PhyslibColdAtoms.Scattering.freePhase ω s k * ↑↑φ k = 0`

## D. How much is scattered

### `PhyslibColdAtoms.Scattering.integral_const_bound`

```lean
theorem PhyslibColdAtoms.Scattering.integral_const_bound {ħ : ℝ} {f : ℝ → ℝ} {B t : ℝ} (hħ : 0 < ħ)
  (ht : 0 ≤ t) (hf : Continuous f) (h : ∀ (s : ℝ), f s ≤ B) :
  (∫ (s : ℝ) in 0..t, f s) / ħ ≤ t / ħ * B
```

Hypotheses:

- `hħ : 0 < ħ`
- `ht : 0 ≤ t`
- `hf : Continuous f`
- `h : ∀ (s : ℝ), f s ≤ B`

### `PhyslibColdAtoms.Scattering.continuous_norm_potential`

```lean
theorem PhyslibColdAtoms.Scattering.continuous_norm_potential.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {W : S → ℝ}
  {hW : Measurable W} {C : ℝ} {hC : ∀ (r : S), |W r| ≤ C} {ω : S → ℝ} {hω : Measurable ω}
  (χ : ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  Continuous fun s =>
    ‖(PhyslibColdAtoms.Scattering.potentialOp W hW C hC)
        ((PhyslibColdAtoms.Scattering.freeMotion ω hω s) χ)‖
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hW : Measurable W`
- `hC : ∀ (r : S), |W r| ≤ C`
- `hω : Measurable ω`

### `PhyslibColdAtoms.Scattering.norm_scattered_le`

For every packet the scattered wave is at most `(t/ħ)∫|φ|·(∫W²)^{1/2}`.

```lean
theorem PhyslibColdAtoms.Scattering.norm_scattered_le.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {W : S → ℝ}
  {hW : Measurable W} {C : ℝ} {hC : ∀ (r : S), |W r| ≤ C} {ω : S → ℝ} {hω : Measurable ω}
  {φ : ↥(PhyslibColdAtoms.Scattering.Packet S)} {ħ : ℝ}
  {c : ℝ → ↥(PhyslibColdAtoms.Scattering.Packet S)}
  (h :
    PhyslibColdAtoms.Scattering.IsWave ħ (PhyslibColdAtoms.Scattering.freeMotion ω hω)
      (PhyslibColdAtoms.Scattering.potentialOp W hW C hC) φ c)
  (hħ : 0 < ħ) (h1 : MeasureTheory.Integrable (↑↑φ) MeasureTheory.volume)
  (hr : MeasureTheory.Integrable (fun r => W r ^ 2) MeasureTheory.volume) {t : ℝ} (ht : 0 ≤ t) :
  ‖c t - φ‖ ≤ t / ħ * ((∫ (k : S), ‖↑↑φ k‖) * √(∫ (r : S), W r ^ 2))
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hW : Measurable W`
- `hC : ∀ (r : S), |W r| ≤ C`
- `hω : Measurable ω`
- `h : PhyslibColdAtoms.Scattering.IsWave ħ (PhyslibColdAtoms.Scattering.freeMotion ω hω) (PhyslibColdAtoms.Scattering.potentialOp W hW C hC) φ c`
- `hħ : 0 < ħ`
- `h1 : MeasureTheory.Integrable (↑↑φ) MeasureTheory.volume`
- `hr : MeasureTheory.Integrable (fun r => W r ^ 2) MeasureTheory.volume`
- `ht : 0 ≤ t`

### `PhyslibColdAtoms.Scattering.integral_free_odd`

An odd packet vanishes at distance zero, at all times.

```lean
theorem PhyslibColdAtoms.Scattering.integral_free_odd.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ω : S → ℝ}
  {φ : ↥(PhyslibColdAtoms.Scattering.Packet S)} (hodd : ∀ᵐ (k : S), ↑↑φ (-k) = -↑↑φ k)
  (heven : ∀ (k : S), ω (-k) = ω k) (s : ℝ) :
  ∫ (k : S), PhyslibColdAtoms.Scattering.freePhase ω s k * ↑↑φ k = 0
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hodd : ∀ᵐ (k : S), ↑↑φ (-k) = -↑↑φ k`
- `heven : ∀ (k : S), ω (-k) = ω k`

### `PhyslibColdAtoms.Scattering.norm_scattered_le_of_odd`

**Identical fermions stop colliding when they are slow**, with all partial waves and all orders
of the potential included: for an odd packet the scattered wave has at most the norm
`(t/ħ) 2π∫|k||φ|dk (∫W²|r|²dr)^{1/2}`.

```lean
theorem PhyslibColdAtoms.Scattering.norm_scattered_le_of_odd.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {W : S → ℝ}
  {hW : Measurable W} {C : ℝ} {hC : ∀ (r : S), |W r| ≤ C} {ω : S → ℝ} {hω : Measurable ω}
  {φ : ↥(PhyslibColdAtoms.Scattering.Packet S)} {ħ : ℝ}
  {c : ℝ → ↥(PhyslibColdAtoms.Scattering.Packet S)}
  (h :
    PhyslibColdAtoms.Scattering.IsWave ħ (PhyslibColdAtoms.Scattering.freeMotion ω hω)
      (PhyslibColdAtoms.Scattering.potentialOp W hW C hC) φ c)
  (hħ : 0 < ħ) (hodd : ∀ᵐ (k : S), ↑↑φ (-k) = -↑↑φ k) (heven : ∀ (k : S), ω (-k) = ω k)
  (h1 : MeasureTheory.Integrable (↑↑φ) MeasureTheory.volume)
  (hk : MeasureTheory.Integrable (fun k => ‖k‖ * ‖↑↑φ k‖) MeasureTheory.volume)
  (hr : MeasureTheory.Integrable (fun r => W r ^ 2 * ‖r‖ ^ 2) MeasureTheory.volume) {t : ℝ}
  (ht : 0 ≤ t) :
  ‖c t - φ‖ ≤ t / ħ * ((2 * Real.pi * ∫ (k : S), ‖k‖ * ‖↑↑φ k‖) * √(∫ (r : S), W r ^ 2 * ‖r‖ ^ 2))
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hW : Measurable W`
- `hC : ∀ (r : S), |W r| ≤ C`
- `hω : Measurable ω`
- `h : PhyslibColdAtoms.Scattering.IsWave ħ (PhyslibColdAtoms.Scattering.freeMotion ω hω) (PhyslibColdAtoms.Scattering.potentialOp W hW C hC) φ c`
- `hħ : 0 < ħ`
- `hodd : ∀ᵐ (k : S), ↑↑φ (-k) = -↑↑φ k`
- `heven : ∀ (k : S), ω (-k) = ω k`
- `h1 : MeasureTheory.Integrable (↑↑φ) MeasureTheory.volume`
- `hk : MeasureTheory.Integrable (fun k => ‖k‖ * ‖↑↑φ k‖) MeasureTheory.volume`
- `hr : MeasureTheory.Integrable (fun r => W r ^ 2 * ‖r‖ ^ 2) MeasureTheory.volume`
- `ht : 0 ≤ t`

### `PhyslibColdAtoms.Scattering.norm_scattered_le_of_odd_of_le`

For wave vectors up to `q` the bound is `q` times a number that does not know about the
momentum. For a general packet that factor `2πq|r|` is missing (`norm_scattered_le`).

```lean
theorem PhyslibColdAtoms.Scattering.norm_scattered_le_of_odd_of_le.{u_1} {S : Type u_1}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S]
  [BorelSpace S] {W : S → ℝ} {hW : Measurable W} {C : ℝ} {hC : ∀ (r : S), |W r| ≤ C} {ω : S → ℝ}
  {hω : Measurable ω} {φ : ↥(PhyslibColdAtoms.Scattering.Packet S)} {ħ : ℝ}
  {c : ℝ → ↥(PhyslibColdAtoms.Scattering.Packet S)}
  (h :
    PhyslibColdAtoms.Scattering.IsWave ħ (PhyslibColdAtoms.Scattering.freeMotion ω hω)
      (PhyslibColdAtoms.Scattering.potentialOp W hW C hC) φ c)
  (hħ : 0 < ħ) (hodd : ∀ᵐ (k : S), ↑↑φ (-k) = -↑↑φ k) (heven : ∀ (k : S), ω (-k) = ω k)
  (h1 : MeasureTheory.Integrable (↑↑φ) MeasureTheory.volume) {q : ℝ}
  (hq : ∀ᵐ (k : S), ↑↑φ k ≠ 0 → ‖k‖ ≤ q)
  (hr : MeasureTheory.Integrable (fun r => W r ^ 2 * ‖r‖ ^ 2) MeasureTheory.volume) {t : ℝ}
  (ht : 0 ≤ t) :
  ‖c t - φ‖ ≤ t / ħ * ((2 * Real.pi * q * ∫ (k : S), ‖↑↑φ k‖) * √(∫ (r : S), W r ^ 2 * ‖r‖ ^ 2))
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hW : Measurable W`
- `hC : ∀ (r : S), |W r| ≤ C`
- `hω : Measurable ω`
- `h : PhyslibColdAtoms.Scattering.IsWave ħ (PhyslibColdAtoms.Scattering.freeMotion ω hω) (PhyslibColdAtoms.Scattering.potentialOp W hW C hC) φ c`
- `hħ : 0 < ħ`
- `hodd : ∀ᵐ (k : S), ↑↑φ (-k) = -↑↑φ k`
- `heven : ∀ (k : S), ω (-k) = ω k`
- `h1 : MeasureTheory.Integrable (↑↑φ) MeasureTheory.volume`
- `hq : ∀ᵐ (k : S), ↑↑φ k ≠ 0 → ‖k‖ ≤ q`
- `hr : MeasureTheory.Integrable (fun r => W r ^ 2 * ‖r‖ ^ 2) MeasureTheory.volume`
- `ht : 0 ≤ t`

## E. How uneven the scattered wave is

### `PhyslibColdAtoms.Scattering.turnedOp`

A packet seen from a turned (or mirrored) frame, `k ↦ φ(σk)`.

```lean
def PhyslibColdAtoms.Scattering.turnedOp.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S]
  (σ : S ≃ₗᵢ[ℝ] S) :
  ↥(PhyslibColdAtoms.Scattering.Packet S) →L[ℂ] ↥(PhyslibColdAtoms.Scattering.Packet S)
```

Definition:

```lean
noncomputable def turnedOp : Packet S →L[ℂ] Packet S :=
  (Lp.compMeasurePreservingₗᵢ ℂ σ σ.measurePreserving).toContinuousLinearMap
```

### `PhyslibColdAtoms.Scattering.coeFn_turnedOp`

```lean
theorem PhyslibColdAtoms.Scattering.coeFn_turnedOp.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S]
  (σ : S ≃ₗᵢ[ℝ] S) (f : ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  ↑↑((PhyslibColdAtoms.Scattering.turnedOp σ) f) =ᵐ[MeasureTheory.volume] fun k => ↑↑f (σ k)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`

### `PhyslibColdAtoms.Scattering.turnedOp_freeMotion`

```lean
theorem PhyslibColdAtoms.Scattering.turnedOp_freeMotion.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ω : S → ℝ}
  {hω : Measurable ω} (σ : S ≃ₗᵢ[ℝ] S) (hσ : ∀ (k : S), ω (σ k) = ω k) (t : ℝ)
  (f : ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  (PhyslibColdAtoms.Scattering.turnedOp σ) ((PhyslibColdAtoms.Scattering.freeMotion ω hω t) f) =
    (PhyslibColdAtoms.Scattering.freeMotion ω hω t) ((PhyslibColdAtoms.Scattering.turnedOp σ) f)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hω : Measurable ω`
- `hσ : ∀ (k : S), ω (σ k) = ω k`

### `PhyslibColdAtoms.Scattering.fourier_turnedOp`

The Fourier transform of a turned packet is the turned Fourier transform.

```lean
theorem PhyslibColdAtoms.Scattering.fourier_turnedOp.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S]
  (σ : S ≃ₗᵢ[ℝ] S) (f : ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  FourierTransform.fourier ((PhyslibColdAtoms.Scattering.turnedOp σ) f) =
    (PhyslibColdAtoms.Scattering.turnedOp σ) (FourierTransform.fourier f)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`

### `PhyslibColdAtoms.Scattering.turnedOp_potentialOp`

```lean
theorem PhyslibColdAtoms.Scattering.turnedOp_potentialOp.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {W : S → ℝ}
  {hW : Measurable W} {C : ℝ} {hC : ∀ (r : S), |W r| ≤ C} (σ : S ≃ₗᵢ[ℝ] S)
  (hσ : ∀ (r : S), W (σ r) = W r) (f : ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  (PhyslibColdAtoms.Scattering.turnedOp σ) ((PhyslibColdAtoms.Scattering.potentialOp W hW C hC) f) =
    (PhyslibColdAtoms.Scattering.potentialOp W hW C hC) ((PhyslibColdAtoms.Scattering.turnedOp σ) f)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hW : Measurable W`
- `hC : ∀ (r : S), |W r| ≤ C`
- `hσ : ∀ (r : S), W (σ r) = W r`

### `PhyslibColdAtoms.Scattering.integral_turned`

```lean
theorem PhyslibColdAtoms.Scattering.integral_turned.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S]
  (σ : S ≃ₗᵢ[ℝ] S) {F : Type u_2} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : S → F) :
  ∫ (k : S), g (σ k) = ∫ (k : S), g k
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`

### `PhyslibColdAtoms.Scattering.integrable_turned`

```lean
theorem PhyslibColdAtoms.Scattering.integrable_turned.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S]
  (σ : S ≃ₗᵢ[ℝ] S) {F : Type u_2} [NormedAddCommGroup F] {g : S → F}
  (hg : MeasureTheory.Integrable g MeasureTheory.volume) :
  MeasureTheory.Integrable (fun k => g (σ k)) MeasureTheory.volume
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hg : MeasureTheory.Integrable g MeasureTheory.volume`

### `PhyslibColdAtoms.Scattering.coeFn_turned_sub`

```lean
theorem PhyslibColdAtoms.Scattering.coeFn_turned_sub.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S]
  (σ : S ≃ₗᵢ[ℝ] S) (f : ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  ↑↑((PhyslibColdAtoms.Scattering.turnedOp σ) f - f) =ᵐ[MeasureTheory.volume] fun k =>
    ↑↑f (σ k) - ↑↑f k
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`

### `PhyslibColdAtoms.Scattering.integral_free_turned_sub`

The difference of a packet and its turned copy vanishes at distance zero, at all times.

```lean
theorem PhyslibColdAtoms.Scattering.integral_free_turned_sub.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ω : S → ℝ}
  {φ : ↥(PhyslibColdAtoms.Scattering.Packet S)} (σ : S ≃ₗᵢ[ℝ] S) (hω : Measurable ω)
  (hσω : ∀ (k : S), ω (σ k) = ω k) (h1 : MeasureTheory.Integrable (↑↑φ) MeasureTheory.volume)
  (s : ℝ) :
  ∫ (k : S),
      PhyslibColdAtoms.Scattering.freePhase ω s k *
        ↑↑((PhyslibColdAtoms.Scattering.turnedOp σ) φ - φ) k =
    0
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hω : Measurable ω`
- `hσω : ∀ (k : S), ω (σ k) = ω k`
- `h1 : MeasureTheory.Integrable (↑↑φ) MeasureTheory.volume`

### `PhyslibColdAtoms.Scattering.turned_sub_moment`

Its first moment is at most twice that of the packet.

```lean
theorem PhyslibColdAtoms.Scattering.turned_sub_moment.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S]
  {φ : ↥(PhyslibColdAtoms.Scattering.Packet S)} (σ : S ≃ₗᵢ[ℝ] S)
  (hk : MeasureTheory.Integrable (fun k => ‖k‖ * ‖↑↑φ k‖) MeasureTheory.volume) :
  MeasureTheory.Integrable (fun k => ‖k‖ * ‖↑↑((PhyslibColdAtoms.Scattering.turnedOp σ) φ - φ) k‖)
      MeasureTheory.volume ∧
    ∫ (k : S), ‖k‖ * ‖↑↑((PhyslibColdAtoms.Scattering.turnedOp σ) φ - φ) k‖ ≤
      2 * ∫ (k : S), ‖k‖ * ‖↑↑φ k‖
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hk : MeasureTheory.Integrable (fun k => ‖k‖ * ‖↑↑φ k‖) MeasureTheory.volume`

### `PhyslibColdAtoms.Scattering.norm_anisotropy_le`

**Everything beyond the s-wave, bounded at once.** For a potential and a kinetic energy that do
not change under the rotation or reflection `σ`, the scattered wave of **any** packet is unchanged
too, up to the norm `(t/ħ) 4π∫|k||φ|dk (∫W²|r|²dr)^{1/2}`. A pure s-wave would not change at all, so
this bounds the p-wave, the d-wave and all higher waves together, to all orders.

```lean
theorem PhyslibColdAtoms.Scattering.norm_anisotropy_le.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {W : S → ℝ}
  {hW : Measurable W} {C : ℝ} {hC : ∀ (r : S), |W r| ≤ C} {ω : S → ℝ} {hω : Measurable ω}
  {φ : ↥(PhyslibColdAtoms.Scattering.Packet S)} {ħ : ℝ}
  {c : ℝ → ↥(PhyslibColdAtoms.Scattering.Packet S)} (σ : S ≃ₗᵢ[ℝ] S)
  (h :
    PhyslibColdAtoms.Scattering.IsWave ħ (PhyslibColdAtoms.Scattering.freeMotion ω hω)
      (PhyslibColdAtoms.Scattering.potentialOp W hW C hC) φ c)
  (hħ : 0 < ħ) (hσω : ∀ (k : S), ω (σ k) = ω k) (hσW : ∀ (r : S), W (σ r) = W r)
  (h1 : MeasureTheory.Integrable (↑↑φ) MeasureTheory.volume)
  (hk : MeasureTheory.Integrable (fun k => ‖k‖ * ‖↑↑φ k‖) MeasureTheory.volume)
  (hr : MeasureTheory.Integrable (fun r => W r ^ 2 * ‖r‖ ^ 2) MeasureTheory.volume) {t : ℝ}
  (ht : 0 ≤ t) :
  ‖(PhyslibColdAtoms.Scattering.turnedOp σ) (c t - φ) - (c t - φ)‖ ≤
    t / ħ * ((4 * Real.pi * ∫ (k : S), ‖k‖ * ‖↑↑φ k‖) * √(∫ (r : S), W r ^ 2 * ‖r‖ ^ 2))
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hW : Measurable W`
- `hC : ∀ (r : S), |W r| ≤ C`
- `hω : Measurable ω`
- `h : PhyslibColdAtoms.Scattering.IsWave ħ (PhyslibColdAtoms.Scattering.freeMotion ω hω) (PhyslibColdAtoms.Scattering.potentialOp W hW C hC) φ c`
- `hħ : 0 < ħ`
- `hσω : ∀ (k : S), ω (σ k) = ω k`
- `hσW : ∀ (r : S), W (σ r) = W r`
- `h1 : MeasureTheory.Integrable (↑↑φ) MeasureTheory.volume`
- `hk : MeasureTheory.Integrable (fun k => ‖k‖ * ‖↑↑φ k‖) MeasureTheory.volume`
- `hr : MeasureTheory.Integrable (fun r => W r ^ 2 * ‖r‖ ^ 2) MeasureTheory.volume`
- `ht : 0 ≤ t`
