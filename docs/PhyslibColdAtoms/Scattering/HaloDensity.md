# How dense the momenta of two colliding Gaussian atoms are

Module `PhyslibColdAtoms.Scattering.HaloDensity`, source [`PhyslibColdAtoms/Scattering/HaloDensity.lean`](../../../PhyslibColdAtoms/Scattering/HaloDensity.lean).

## Overview

Two Gaussian atoms with the widths `l s₁` and `l s₂` in space collide. Their momenta before the collision fill a volume of about `1/l³` each. The scattered atoms fill the halo, a shell of the thickness `1/l`. How often do two atoms of
*different* pairs fit together like a pair? Each of them alone has a momentum near a given one of the halo with a density of about `1/l⁷`, when that momentum isn't in the beam. A pair has it about as often. So there are about `1/l` as many
accidental coincidences as true ones: **wide atoms have a thin halo, and there an accidental partner rarely fits.**

## Key results

* `LongTail.exists_scattered_le` : the scattered amplitude of a narrow beam is at most `C/l²` at every momentum, at all energies.
* `exists_density_le` : the density of the momenta away from the beam is at most `C/l⁷`.
* `SixTail.exists_selected_ge` : a pair of slow atoms has the selected momenta with a density of at least `c/l⁷`.
* `SixTail.exists_accidental_le` : **the accidental coincidences are at most the part `C/l` of the true ones**, for one other pair.

## A. Gaussians of width `1/l`

### `PhyslibColdAtoms.Scattering.integral_exp_scale`

A Gaussian that is `l` times as narrow has a volume `l³` times as small.

```lean
theorem PhyslibColdAtoms.Scattering.integral_exp_scale (a : ℝ) {l : ℝ} (hl : 0 < l)
  (q : PhyslibColdAtoms.Scattering.Space3) :
  ∫ (x : PhyslibColdAtoms.Scattering.Space3), Real.exp (-(a * l ^ 2 * ‖x - q‖ ^ 2)) =
    (l ^ 3)⁻¹ * ∫ (x : PhyslibColdAtoms.Scattering.Space3), Real.exp (-(a * ‖x‖ ^ 2))
```

Hypotheses:

- `hl : 0 < l`

### `PhyslibColdAtoms.Scattering.integral_exp_pos`

```lean
theorem PhyslibColdAtoms.Scattering.integral_exp_pos {a : ℝ} (ha : 0 < a) :
  0 < ∫ (x : PhyslibColdAtoms.Scattering.Space3), Real.exp (-(a * ‖x‖ ^ 2))
```

Hypotheses:

- `ha : 0 < a`

### `PhyslibColdAtoms.Scattering.exp_neg_le_inv`

```lean
theorem PhyslibColdAtoms.Scattering.exp_neg_le_inv {y : ℝ} (hy : 0 < y) : Real.exp (-y) ≤ y⁻¹
```

Hypotheses:

- `hy : 0 < y`

### `PhyslibColdAtoms.Scattering.pairExponent_scale`

```lean
theorem PhyslibColdAtoms.Scattering.pairExponent_scale {s₁ s₂ μ₁ μ₂ : ℝ} (l : ℝ)
  (Q D : PhyslibColdAtoms.Scattering.Space3) :
  PhyslibColdAtoms.Scattering.pairExponent (l * s₁) (l * s₂) μ₁ μ₂ Q D =
    l ^ 2 * PhyslibColdAtoms.Scattering.pairExponent s₁ s₂ μ₁ μ₂ Q D
```

### `PhyslibColdAtoms.Scattering.le_pairExponent`

The exponent of two Gaussian atoms grows at least like the squares of both offsets.

```lean
theorem PhyslibColdAtoms.Scattering.le_pairExponent {s₁ s₂ μ₁ μ₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂)
  (hμ : μ₁ + μ₂ = 1) (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (Q D : PhyslibColdAtoms.Scattering.Space3) :
  min (s₁ ^ 2) (s₂ ^ 2) / 4 * (‖Q‖ ^ 2 + ‖D‖ ^ 2) ≤
    PhyslibColdAtoms.Scattering.pairExponent s₁ s₂ μ₁ μ₂ Q D
```

Hypotheses:

- `h₁ : 0 < s₁`
- `h₂ : 0 < s₂`
- `hμ : μ₁ + μ₂ = 1`
- `hμ₁ : 0 ≤ μ₁`
- `hμ₂ : 0 ≤ μ₂`

### `PhyslibColdAtoms.Scattering.pairExponent_le`

... and at most like them.

```lean
theorem PhyslibColdAtoms.Scattering.pairExponent_le {s₁ s₂ μ₁ μ₂ : ℝ} (hμ : μ₁ + μ₂ = 1) (hμ₁ : 0 ≤ μ₁)
  (hμ₂ : 0 ≤ μ₂) (Q D : PhyslibColdAtoms.Scattering.Space3) :
  PhyslibColdAtoms.Scattering.pairExponent s₁ s₂ μ₁ μ₂ Q D ≤
    2 * (s₁ ^ 2 + s₂ ^ 2) * (‖Q‖ ^ 2 + ‖D‖ ^ 2)
```

Hypotheses:

- `hμ : μ₁ + μ₂ = 1`
- `hμ₁ : 0 ≤ μ₁`
- `hμ₂ : 0 ≤ μ₂`

### `PhyslibColdAtoms.Scattering.pairAmp_scale_le`

```lean
theorem PhyslibColdAtoms.Scattering.pairAmp_scale_le {s₁ s₂ μ₁ μ₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂)
  (hμ : μ₁ + μ₂ = 1) (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (q₁ q₂ : PhyslibColdAtoms.Scattering.Space3)
  (l : ℝ) (P K : PhyslibColdAtoms.Scattering.Space3) :
  PhyslibColdAtoms.Scattering.pairAmp (l * s₁) (l * s₂) μ₁ μ₂ q₁ q₂ P K ≤
    Real.exp
      (-(min (s₁ ^ 2) (s₂ ^ 2) / 4 * l ^ 2 * (‖P - (q₁ + q₂)‖ ^ 2 + ‖K - (μ₂ • q₁ - μ₁ • q₂)‖ ^ 2)))
```

Hypotheses:

- `h₁ : 0 < s₁`
- `h₂ : 0 < s₂`
- `hμ : μ₁ + μ₂ = 1`
- `hμ₁ : 0 ≤ μ₁`
- `hμ₂ : 0 ≤ μ₂`

### `PhyslibColdAtoms.Scattering.exists_whole_ge`

**How many pairs there are**: at least `c/l⁶`.

```lean
theorem PhyslibColdAtoms.Scattering.exists_whole_ge {s₁ s₂ μ₁ μ₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂)
  (hμ : μ₁ + μ₂ = 1) (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂)
  (q₁ q₂ x₁ x₂ : PhyslibColdAtoms.Scattering.Space3) :
  ∃ c > 0,
    ∀ l > 0,
      c * (l ^ 6)⁻¹ ≤
        ∫ (P : PhyslibColdAtoms.Scattering.Space3) (K : PhyslibColdAtoms.Scattering.Space3),
          ‖PhyslibColdAtoms.Scattering.twoAtomsAt (l * s₁) (l * s₂) μ₁ μ₂ q₁ q₂ x₁ x₂ P K‖ ^ 2
```

Hypotheses:

- `h₁ : 0 < s₁`
- `h₂ : 0 < s₂`
- `hμ : μ₁ + μ₂ = 1`
- `hμ₁ : 0 ≤ μ₁`
- `hμ₂ : 0 ≤ μ₂`

## B. The scattered amplitude of a narrow beam

### `PhyslibColdAtoms.Scattering.integral_beam_sphere_le`

**A narrow beam meets a sphere** in a spot of the size `1/l²`, or it misses it. The first factor is left over for amplitudes that grow with the energy.

```lean
theorem PhyslibColdAtoms.Scattering.integral_beam_sphere_le {ω k : ℝ} (hω : 0 < ω) (hk : 0 < k)
  (n₀ : ↑PhyslibColdAtoms.Scattering.Direction) {l r : ℝ} (hl : 1 ≤ l) (hr : 0 < r) :
  ∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
      Real.exp (-(ω * l ^ 2 * ‖r • ↑e - k • ↑n₀‖ ^ 2)) ∂PhyslibColdAtoms.Scattering.solidAngle ≤
    Real.exp (-(ω * (r - k) ^ 2 / 2)) * (32 * Real.pi / (ω * k ^ 2) * (l ^ 2)⁻¹)
```

Hypotheses:

- `hω : 0 < ω`
- `hk : 0 < k`
- `hl : 1 ≤ l`
- `hr : 0 < r`

### `PhyslibColdAtoms.Scattering.LongTail.exists_scattered_le`

**The scattered amplitude of a narrow beam** is at most `C/l²`, at every momentum.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.exists_scattered_le {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) {ω k : ℝ} (hω : 0 < ω)
  (hk : 0 < k) (n₀ : ↑PhyslibColdAtoms.Scattering.Direction) :
  ∃ C,
    0 ≤ C ∧
      ∀ (l : ℝ),
        1 ≤ l →
          ∀ {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {A : ℝ},
            Continuous φ →
              0 ≤ A →
                (∀ (K : PhyslibColdAtoms.Scattering.Space3),
                    ‖φ K‖ ≤ A * Real.exp (-(ω * l ^ 2 * ‖K - k • ↑n₀‖ ^ 2))) →
                  ∀ (K : PhyslibColdAtoms.Scattering.Space3),
                    K ≠ 0 → ‖L.scatteredMomenta φ K‖ ≤ C * (l ^ 2)⁻¹ * A
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hω : 0 < ω`
- `hk : 0 < k`

## C. The density of the momenta away from the beam

### `PhyslibColdAtoms.Scattering.haloBound`

A bound for the amplitude after the collision: the beam about `(P₀, K₀)` and the halo.

```lean
def PhyslibColdAtoms.Scattering.haloBound (ω C l : ℝ) (P₀ K₀ : PhyslibColdAtoms.Scattering.Space3)
  (y : PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3) : ENNReal
```

Definition:

```lean
noncomputable def haloBound (ω C l : ℝ) (P₀ K₀ : Space3) (y : Space3 × Space3) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(ω * l ^ 2 * (‖y.1 - P₀‖ ^ 2 + ‖y.2 - K₀‖ ^ 2))) + C * (l ^ 2)⁻¹ * Real.exp (-(ω * l ^ 2 * ‖y.1 - P₀‖ ^ 2)))
```

### `PhyslibColdAtoms.Scattering.measurable_haloBound`

```lean
theorem PhyslibColdAtoms.Scattering.measurable_haloBound (ω C l : ℝ)
  (P₀ K₀ : PhyslibColdAtoms.Scattering.Space3) :
  Measurable (PhyslibColdAtoms.Scattering.haloBound ω C l P₀ K₀)
```

### `PhyslibColdAtoms.Scattering.exists_density_le`

**The density away from the beam.** On any family of momenta `(P, T P)` that keeps the distance `d` from the beam there are at most `C'/l⁷` atoms.

```lean
theorem PhyslibColdAtoms.Scattering.exists_density_le {ω d C : ℝ} (hω : 0 < ω) (hd : 0 < d) (hC : 0 ≤ C) :
  ∃ C',
    0 ≤ C' ∧
      ∀ (l : ℝ),
        1 ≤ l →
          ∀ (P₀ K₀ : PhyslibColdAtoms.Scattering.Space3)
            (T : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3),
            (∀ (P : PhyslibColdAtoms.Scattering.Space3), d ≤ ‖P - P₀‖ + ‖T P - K₀‖) →
              ∫⁻ (P : PhyslibColdAtoms.Scattering.Space3),
                  PhyslibColdAtoms.Scattering.haloBound ω C l P₀ K₀ (P, T P) ^ 2 ≤
                ENNReal.ofReal (C' * (l ^ 7)⁻¹)
```

Hypotheses:

- `hω : 0 < ω`
- `hd : 0 < d`
- `hC : 0 ≤ C`

## D. True and accidental coincidences

### `PhyslibColdAtoms.Scattering.SixTail.exists_selected_ge`

**How densely a pair has the selected momenta**: at least `c/l⁷`, in each of the two directions together.

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.exists_selected_ge {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R κ₀ : ℝ} (H : PhyslibColdAtoms.Scattering.SixTail L D R κ₀) (h0 : L.outerSin 0 ≠ 0)
  (ha : L.scatteringLength ≠ 0) :
  ∃ k₀ > 0,
    ∀ k ∈ Set.Ioo 0 k₀,
      ∀ {s₁ s₂ μ₁ μ₂ : ℝ},
        0 < s₁ →
          0 < s₂ →
            μ₁ + μ₂ = 1 →
              0 ≤ μ₁ →
                0 ≤ μ₂ →
                  ∀ (q₁ q₂ x₁ x₂ : PhyslibColdAtoms.Scattering.Space3)
                    (n₀ n n' : ↑PhyslibColdAtoms.Scattering.Direction) {w : ℝ},
                    0 < w →
                      μ₂ • q₁ - μ₁ • q₂ = k • ↑n₀ →
                        n ≠ n₀ →
                          n' ≠ n₀ →
                            (x₁ ≠ x₂ → w < k) →
                              ∃ c > 0,
                                ∃ l₀ > 0,
                                  ∀ (l : ℝ),
                                    l₀ < l →
                                      c * (l ^ 7)⁻¹ ≤
                                        ∫ (P : PhyslibColdAtoms.Scattering.Space3) in
                                          Metric.ball (q₁ + q₂) w,
                                          ‖L.outMomenta
                                                  (PhyslibColdAtoms.Scattering.twoAtomsAt (l * s₁)
                                                    (l * s₂) μ₁ μ₂ q₁ q₂ x₁ x₂ P)
                                                  (k • ↑n)‖ ^
                                              2 +
                                            ‖L.outMomenta
                                                  (PhyslibColdAtoms.Scattering.twoAtomsAt (l * s₁)
                                                    (l * s₂) μ₁ μ₂ q₁ q₂ x₁ x₂ P)
                                                  (k • ↑n')‖ ^
                                              2
```

Hypotheses:

- `H : PhyslibColdAtoms.Scattering.SixTail L D R κ₀`
- `h0 : L.outerSin 0 ≠ 0`
- `ha : L.scatteringLength ≠ 0`

### `PhyslibColdAtoms.Scattering.SixTail.exists_accidental_le`

**The accidental coincidences of two Gaussian atoms**, for one other pair, are at most the part `C/l` of the true ones: `C` doesn't depend on the widths `l s₁`, `l s₂` of the atoms or on the size `η` of the selection. The beam must be
outside the window of total momenta around the selected directions.

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.exists_accidental_le {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R κ₀ : ℝ} (H : PhyslibColdAtoms.Scattering.SixTail L D R κ₀) (h0 : L.outerSin 0 ≠ 0)
  (ha : L.scatteringLength ≠ 0) :
  ∃ k₀ > 0,
    ∀ k ∈ Set.Ioo 0 k₀,
      ∀ (M : PhyslibColdAtoms.Scattering.TwoMasses) {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂)
        (q₁ q₂ x₁ x₂ : PhyslibColdAtoms.Scattering.Space3)
        (n₀ n n' : ↑PhyslibColdAtoms.Scattering.Direction) {w : ℝ},
        0 < w →
          M.μ₂ • q₁ - M.μ₁ • q₂ = k • ↑n₀ →
            w < ‖k • ↑n - k • ↑n₀‖ →
              w < ‖k • ↑n' - k • ↑n₀‖ →
                (x₁ ≠ x₂ → w < k) →
                  ∃ C,
                    0 ≤ C ∧
                      ∃ l₀ > 0,
                        ∀ {l : ℝ} (hl : 0 < l),
                          l₀ < l →
                            ∃ η₀ > 0,
                              ∀ η ∈ Set.Ioo 0 η₀,
                                ∀
                                  {F :
                                    PhyslibColdAtoms.Scattering.Space3 →
                                      PhyslibColdAtoms.Scattering.SquareIntegrable},
                                  (F = fun P =>
                                      MeasureTheory.MemLp.toLp
                                        (PhyslibColdAtoms.Scattering.twoAtomsAt (l * s₁) (l * s₂)
                                          M.μ₁ M.μ₂ q₁ q₂ x₁ x₂ P)
                                        ⋯) →
                                    ∀
                                      (hF2 :
                                        MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2)
                                          MeasureTheory.volume)
                                      {G :
                                        PhyslibColdAtoms.Scattering.Space3 →
                                          PhyslibColdAtoms.Scattering.Space3 → ℂ}
                                      (hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal ⋯ ⋯ M F G)
                                      (mE :
                                        MeasurableSet
                                          (M.selected (Metric.ball (q₁ + q₂) w) (Metric.ball 0 η)))
                                      {f :
                                        Fin 2 × Fin 2 →
                                          ↥(PhyslibColdAtoms.Scattering.Packet
                                              (PhyslibColdAtoms.Scattering.Both
                                                PhyslibColdAtoms.Scattering.Space3
                                                PhyslibColdAtoms.Scattering.Space3))},
                                      (f = fun i =>
                                          MeasureTheory.MemLp.toLp
                                            (PhyslibColdAtoms.Scattering.nearSelected (k • ↑n)
                                              (k • ↑n')
                                              (M.selected (Metric.ball (q₁ + q₂) w)
                                                (Metric.ball 0 η))
                                              G i)
                                            ⋯) →
                                        ∀ {ρ₁ ρ₂ : Type} [inst : Fintype ρ₁] [inst_1 : Fintype ρ₂],
                                          PhyslibColdAtoms.Scattering.accidental
                                              (PhyslibColdAtoms.Scattering.extend
                                                (PhyslibColdAtoms.Scattering.LongTail.wholeFinal ⋯ ⋯
                                                  M hF2 hG (q₁ + q₂) (k • ↑n) (k • ↑n')))
                                              (M.selected (Metric.closedBall (q₁ + q₂) w)
                                                (Metric.closedBall 0 η)) ≤
                                            C / l *
                                              (PhyslibColdAtoms.Scattering.sizeOf₂ f ^ 2 *
                                                PhyslibColdAtoms.Scattering.sizeOf₂
                                                    (PhyslibColdAtoms.Scattering.extend
                                                      (PhyslibColdAtoms.Scattering.LongTail.wholeFinal
                                                        ⋯ ⋯ M hF2 hG (q₁ + q₂) (k • ↑n)
                                                        (k • ↑n'))) ^
                                                  2)
```

Hypotheses:

- `H : PhyslibColdAtoms.Scattering.SixTail L D R κ₀`
- `h0 : L.outerSin 0 ≠ 0`
- `ha : L.scatteringLength ≠ 0`
