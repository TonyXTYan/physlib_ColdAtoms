# The wave of a pair after the collision of a smooth beam

Module `PhyslibColdAtoms.Scattering.SmoothPairs`, source [`PhyslibColdAtoms/Scattering/SmoothPairs.lean`](../../../PhyslibColdAtoms/Scattering/SmoothPairs.lean).

## Overview

`FlightTime` asks four things of the wave of a pair: that it has a size, that it is steady (it hardly changes over a momentum `1/T`), that its atoms have a mean square velocity, and that few pairs
are near the edge of the selection. Here all four follow from the beam. The collision acts on the relative momentum alone. So a change of the total momentum changes the final wave exactly
as much as the beam, and a change of the relative momentum changes it by at most a constant times the slopes of the beam (`AngularMomentum`).

## Key results

* `SmoothBeam k₁ k₂ A F` : a beam of pairs with smooth packets for each total momentum, that changes smoothly with the total momentum too.
* `smoothBeam_product` : a product of a wave of the total momentum and a packet of the relative momentum is one.
* `LongTail.exists_steady_final` : **the final wave of a pair is steady**, `lam = C/T`.
* `LongTail.exists_wave_of_beam` : **all that `FlightTime` asks of the wave, from the beam and the shape of the selection.**

## Hypotheses

The potential is bounded outside the core and `|U| ≤ D/r⁶` from some distance on. The relative momenta of the beam have sizes from `k₁ > 0` to `k₂`. The selections have edges of finite area.

## A. Smooth packets

### `PhyslibColdAtoms.Scattering.SmoothBeam`

**A smooth beam of pairs.** For each total momentum `P` it is a packet of relative momenta with sizes from `k₁` to `k₂`. `m P` bounds the packet, its two slopes along each ray and
its change between any two momenta. With the total momentum the beam changes by at most `A|a|` in the mean square, and `A` also bounds `m` and the mean square of the total momentum.

```lean
structure PhyslibColdAtoms.Scattering.SmoothBeam (k₁ k₂ A : ℝ)
  (F : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.SquareIntegrable) : Prop
```

Definition:

```lean
structure SmoothBeam (k₁ k₂ A : ℝ) (F : Space3 → SquareIntegrable) : Prop where
  nonneg : 0 ≤ A
  packets : ∃ (φ : Space3 → Space3 → ℂ) (h : ∀ P, IsPacket k₁ k₂ (φ P)) (m : Space3 → ℝ), (∀ P, F P = (h P).memLp.toLp (φ P)) ∧ (∀ P, RayBounds (m P) (φ P)) ∧
    (∀ P K K', ‖φ P K - φ P K'‖ ≤ m P * ‖K - K'‖) ∧ (∀ P, m P ≤ A) ∧ Integrable (fun P => m P ^ 2) ∧ ∫ P, m P ^ 2 ≤ A ^ 2
  centre : ∀ a, ∫⁻ P, ENNReal.ofReal (‖F (P - a) - F P‖ ^ 2) ≤ ENNReal.ofReal ((A * ‖a‖) ^ 2)
  moment : ∫⁻ P, ENNReal.ofReal ((‖P‖ * ‖F P‖) ^ 2) ≤ ENNReal.ofReal (A ^ 2)
```

### `PhyslibColdAtoms.Scattering.shell_bounds`

The size of a packet from its largest amplitude, and its change when it is moved. `v` is the volume of the shell.

```lean
theorem PhyslibColdAtoms.Scattering.shell_bounds (k₁ k₂ : ℝ) :
  ∃ v,
    0 ≤ v ∧
      ∀ {θ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {B ℓ : ℝ}
        (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ),
        0 ≤ B →
          0 ≤ ℓ →
            (∀ (K : PhyslibColdAtoms.Scattering.Space3), ‖θ K‖ ≤ B) →
              (∀ (K K' : PhyslibColdAtoms.Scattering.Space3), ‖θ K - θ K'‖ ≤ ℓ * ‖K - K'‖) →
                ‖MeasureTheory.MemLp.toLp θ ⋯‖ ≤ v * B ∧
                  ∀ (b : PhyslibColdAtoms.Scattering.Space3),
                    ‖PhyslibColdAtoms.Scattering.shift b (MeasureTheory.MemLp.toLp θ ⋯) -
                          MeasureTheory.MemLp.toLp θ ⋯‖ ≤
                      v * (ℓ * ‖b‖)
```

## B. From the momenta of both atoms to the total and the relative momentum

### `PhyslibColdAtoms.Scattering.lintegral_sites`

Integrals over the momenta of both atoms, up to fixed ones, as integrals over the total and the relative momentum.

```lean
theorem PhyslibColdAtoms.Scattering.lintegral_sites (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (a b : PhyslibColdAtoms.Scattering.Space3)
  {g : PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3 → ENNReal}
  (mg : Measurable g) :
  ∫⁻ (κ :
      PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3),
      g (a + WithLp.fst κ, b + WithLp.snd κ) =
    ∫⁻ (P : PhyslibColdAtoms.Scattering.Space3) (K : PhyslibColdAtoms.Scattering.Space3),
      g (M.μ₁ • P + K, M.μ₂ • P - K)
```

Hypotheses:

- `mg : Measurable g`

### `PhyslibColdAtoms.Scattering.ofReal_add_sq_le`

```lean
theorem PhyslibColdAtoms.Scattering.ofReal_add_sq_le (x y : ℝ) :
  ENNReal.ofReal ((x + y) ^ 2) ≤ 2 * ENNReal.ofReal (x ^ 2) + 2 * ENNReal.ofReal (y ^ 2)
```

### `PhyslibColdAtoms.Scattering.lintegral_add_sq_le`

The square integral of a sum of a term with the total momentum and one with `m`.

```lean
theorem PhyslibColdAtoms.Scattering.lintegral_add_sq_le {u m : PhyslibColdAtoms.Scattering.Space3 → ℝ}
  {a b A : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (A0 : 0 ≤ A)
  (hu :
    ∫⁻ (P : PhyslibColdAtoms.Scattering.Space3), ENNReal.ofReal (u P ^ 2) ≤ ENNReal.ofReal (a ^ 2))
  (im : MeasureTheory.Integrable (fun P => m P ^ 2) MeasureTheory.volume)
  (hm : ∫ (P : PhyslibColdAtoms.Scattering.Space3), m P ^ 2 ≤ A ^ 2) :
  ∫⁻ (P : PhyslibColdAtoms.Scattering.Space3), ENNReal.ofReal ((u P + b * m P) ^ 2) ≤
    ENNReal.ofReal ((2 * (a + b * A)) ^ 2)
```

Hypotheses:

- `a0 : 0 ≤ a`
- `b0 : 0 ≤ b`
- `A0 : 0 ≤ A`
- `hu : ∫⁻ (P : PhyslibColdAtoms.Scattering.Space3), ENNReal.ofReal (u P ^ 2) ≤ ENNReal.ofReal (a ^ 2)`
- `im : MeasureTheory.Integrable (fun P => m P ^ 2) MeasureTheory.volume`
- `hm : ∫ (P : PhyslibColdAtoms.Scattering.Space3), m P ^ 2 ≤ A ^ 2`

### `PhyslibColdAtoms.Scattering.smoothBeam_product`

**A product beam is smooth**: a wave `χ` of the total momentum with a slope in the mean square and a mean square momentum, times a smooth packet `φ` of the relative momentum.

```lean
theorem PhyslibColdAtoms.Scattering.smoothBeam_product {k₁ k₂ a m : ℝ}
  {χ : PhyslibColdAtoms.Scattering.Space3 → ℂ} (ha : 0 ≤ a) (mχ : Measurable χ)
  (hχ : ∀ (P : PhyslibColdAtoms.Scattering.Space3), ‖χ P‖ ≤ a)
  (sq :
    ∫⁻ (P : PhyslibColdAtoms.Scattering.Space3), ENNReal.ofReal (‖χ P‖ ^ 2) ≤
      ENNReal.ofReal (a ^ 2))
  (slope :
    ∀ (b : PhyslibColdAtoms.Scattering.Space3),
      ∫⁻ (P : PhyslibColdAtoms.Scattering.Space3), ENNReal.ofReal (‖χ (P - b) - χ P‖ ^ 2) ≤
        ENNReal.ofReal ((a * ‖b‖) ^ 2))
  (mom :
    ∫⁻ (P : PhyslibColdAtoms.Scattering.Space3), ENNReal.ofReal ((‖P‖ * ‖χ P‖) ^ 2) ≤
      ENNReal.ofReal (a ^ 2))
  {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ)
  (hφ : PhyslibColdAtoms.Scattering.RayBounds m φ)
  (hl : ∀ (K K' : PhyslibColdAtoms.Scattering.Space3), ‖φ K - φ K'‖ ≤ m * ‖K - K'‖) :
  PhyslibColdAtoms.Scattering.SmoothBeam k₁ k₂ (a * (m + ‖MeasureTheory.MemLp.toLp φ ⋯‖)) fun P =>
    χ P • MeasureTheory.MemLp.toLp φ ⋯
```

Hypotheses:

- `ha : 0 ≤ a`
- `mχ : Measurable χ`
- `hχ : ∀ (P : PhyslibColdAtoms.Scattering.Space3), ‖χ P‖ ≤ a`
- `sq : ∫⁻ (P : PhyslibColdAtoms.Scattering.Space3), ENNReal.ofReal (‖χ P‖ ^ 2) ≤ ENNReal.ofReal (a ^ 2)`
- `slope : ∀ (b : PhyslibColdAtoms.Scattering.Space3), ∫⁻ (P : PhyslibColdAtoms.Scattering.Space3), ENNReal.ofReal (‖χ (P - b) - χ P‖ ^ 2) ≤ ENNReal.ofReal ((a * ‖b‖) ^ 2)`
- `mom : ∫⁻ (P : PhyslibColdAtoms.Scattering.Space3), ENNReal.ofReal ((‖P‖ * ‖χ P‖) ^ 2) ≤ ENNReal.ofReal (a ^ 2)`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `hφ : PhyslibColdAtoms.Scattering.RayBounds m φ`
- `hl : ∀ (K K' : PhyslibColdAtoms.Scattering.Space3), ‖φ K - φ K'‖ ≤ m * ‖K - K'‖`

### `PhyslibColdAtoms.Scattering.LongTail.exists_final_bounds`

What the collision of a smooth beam leaves, for each total momentum.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.exists_final_bounds {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (k₁ k₂ : ℝ) :
  ∃ C,
    0 ≤ C ∧
      ∀ {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {m : ℝ}
        (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ),
        PhyslibColdAtoms.Scattering.RayBounds m φ →
          (∀ (K K' : PhyslibColdAtoms.Scattering.Space3), ‖φ K - φ K'‖ ≤ m * ‖K - K'‖) →
            ‖MeasureTheory.MemLp.toLp φ ⋯‖ ≤ C * m ∧
              (∀ᵐ (K : PhyslibColdAtoms.Scattering.Space3),
                  ‖↑↑((PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD)
                                (MeasureTheory.MemLp.toLp φ ⋯))
                          K‖ ≤
                      C * m ∧
                    (k₂ < ‖K‖ →
                      ↑↑((PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD)
                                (MeasureTheory.MemLp.toLp φ ⋯))
                          K =
                        0)) ∧
                ∀ (b : PhyslibColdAtoms.Scattering.Space3),
                  ‖PhyslibColdAtoms.Scattering.shift b
                          ((PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD)
                            (MeasureTheory.MemLp.toLp φ ⋯)) -
                        (PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD)
                          (MeasureTheory.MemLp.toLp φ ⋯)‖ ≤
                    C * m * ‖b‖
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`

### `PhyslibColdAtoms.Scattering.LongTail.exists_steady_final`

**The final wave of a pair is steady.** Nothing is cut out of it here.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.exists_steady_final {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (M : PhyslibColdAtoms.Scattering.TwoMasses) (k₁ k₂ : ℝ) :
  ∃ C,
    0 ≤ C ∧
      ∀ {F : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.SquareIntegrable}
        (hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume)
        {G : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
        (hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G) {A : ℝ},
        PhyslibColdAtoms.Scattering.SmoothBeam k₁ k₂ A F →
          ∀ (p p' : PhyslibColdAtoms.Scattering.Space3) (i : Fin 2 × Fin 2) {T : ℝ},
            0 < T →
              PhyslibColdAtoms.Scattering.Steady T (C * A / T)
                (MeasureTheory.MemLp.toLp
                  (PhyslibColdAtoms.Scattering.nearSelected p p' Set.univ G i) ⋯)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`

## C. Size, velocity and edge

### `PhyslibColdAtoms.Scattering.LongTail.exists_ae_final_le`

The final amplitudes are bounded, and the relative momenta have sizes of at most `k₂`.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.exists_ae_final_le {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (M : PhyslibColdAtoms.Scattering.TwoMasses) (k₁ k₂ : ℝ) :
  ∃ C,
    0 ≤ C ∧
      ∀ {F : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.SquareIntegrable}
        {G : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ},
        PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G →
          ∀ {A : ℝ},
            PhyslibColdAtoms.Scattering.SmoothBeam k₁ k₂ A F →
              ∀ (a b : PhyslibColdAtoms.Scattering.Space3),
                ∀ᵐ (κ :
                  PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                    PhyslibColdAtoms.Scattering.Space3),
                  ‖G (a + WithLp.fst κ) (b + WithLp.snd κ)‖ ≤ C * A ∧
                    (k₂ < ‖M.μ₂ • (a + WithLp.fst κ) - M.μ₁ • (b + WithLp.snd κ)‖ →
                      G (a + WithLp.fst κ) (b + WithLp.snd κ) = 0)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`

### `PhyslibColdAtoms.Scattering.LongTail.lintegral_weight`

A weight that depends on the total momentum.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.lintegral_weight {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (M : PhyslibColdAtoms.Scattering.TwoMasses)
  {F : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.SquareIntegrable}
  {G : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G)
  (a b : PhyslibColdAtoms.Scattering.Space3) {w : PhyslibColdAtoms.Scattering.Space3 → ℝ}
  (mw : Measurable w) :
  ∫⁻ (κ :
      PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3),
      ENNReal.ofReal
        ((w (a + WithLp.fst κ + (b + WithLp.snd κ)) * ‖G (a + WithLp.fst κ) (b + WithLp.snd κ)‖) ^
          2) =
    ∫⁻ (P : PhyslibColdAtoms.Scattering.Space3), ENNReal.ofReal ((w P * ‖F P‖) ^ 2)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G`
- `mw : Measurable w`

### `PhyslibColdAtoms.Scattering.LongTail.norm_pairVelocity_le`

The velocities of the two atoms from their total and relative momentum.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.norm_pairVelocity_le
  (M : PhyslibColdAtoms.Scattering.TwoMasses) (B : PhyslibColdAtoms.Scattering.BraggBeams)
  (P₀ p p' : PhyslibColdAtoms.Scattering.Space3) (T₁ T₂ : ℝ) (i k : Fin 2 × Fin 2)
  (κ :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
      PhyslibColdAtoms.Scattering.Space3) :
  ‖PhyslibColdAtoms.Scattering.pairVelocity (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) k κ‖ ≤
    2 * (M.ħ / (2 * M.m₁) + M.ħ / (2 * M.m₂)) *
      (2 * (‖p‖ + ‖p'‖) +
          ‖PhyslibColdAtoms.Scattering.site p p' i.1 + WithLp.fst κ +
              (-PhyslibColdAtoms.Scattering.site p p' i.2 + WithLp.snd κ)‖ +
        ‖M.μ₂ • (PhyslibColdAtoms.Scattering.site p p' i.1 + WithLp.fst κ) -
            M.μ₁ • (-PhyslibColdAtoms.Scattering.site p p' i.2 + WithLp.snd κ)‖)
```

### `PhyslibColdAtoms.Scattering.LongTail.exists_wave_of_beam`

**All that `FlightTime` asks of the wave of a pair, from the beam.** The selections `E` of the four states before the pulses and `S` of the counts have edges of finite area. `lam` and `e` fall like
`1/√t`, because the wave is cut off at sharp edges.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.exists_wave_of_beam {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (M : PhyslibColdAtoms.Scattering.TwoMasses)
  {F : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume)
  {G : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G) {k₁ k₂ A : ℝ}
  (hF : PhyslibColdAtoms.Scattering.SmoothBeam k₁ k₂ A F)
  (K : PhyslibColdAtoms.Scattering.FlightNumbers) (B : PhyslibColdAtoms.Scattering.BraggBeams)
  (P₀ p p' : PhyslibColdAtoms.Scattering.Space3) (T₁ T₂ : ℝ)
  {E :
    Fin 2 × Fin 2 → Set (PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3)}
  (mE : ∀ (i : Fin 2 × Fin 2), MeasurableSet (E i))
  {S :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (mS : MeasurableSet S) {β : ℝ} (hβ : 0 ≤ β)
  (aE :
    ∀ (i : Fin 2 × Fin 2),
      PhyslibColdAtoms.Scattering.EdgeArea (PhyslibColdAtoms.Scattering.bothIn (E i)) β)
  (aS : PhyslibColdAtoms.Scattering.EdgeArea S β) :
  ∃ N V c,
    0 < N ∧
      0 ≤ c ∧
        ∀ {t : ℝ},
          1 ≤ t →
            { a := K.a, m := K.m, n := K.n, r := K.r, q := K.q, w := K.w, σ := K.σ, ρ₀ := K.ρ₀,
                  ρ₁ := K.ρ₁, τ := K.τ, N := N, V := V }.Wave
              (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) S t (c / √t) (c / √t) fun i =>
              MeasureTheory.MemLp.toLp (PhyslibColdAtoms.Scattering.nearSelected p p' (E i) G i) ⋯
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume`
- `hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G`
- `hF : PhyslibColdAtoms.Scattering.SmoothBeam k₁ k₂ A F`
- `mE : ∀ (i : Fin 2 × Fin 2), MeasurableSet (E i)`
- `mS : MeasurableSet S`
- `hβ : 0 ≤ β`
- `aE : ∀ (i : Fin 2 × Fin 2), PhyslibColdAtoms.Scattering.EdgeArea (PhyslibColdAtoms.Scattering.bothIn (E i)) β`
- `aS : PhyslibColdAtoms.Scattering.EdgeArea S β`
