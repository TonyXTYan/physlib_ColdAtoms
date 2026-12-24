# Two atoms of different mass

Module `PhyslibColdAtoms.Scattering.ReducedMass`, source [`PhyslibColdAtoms/Scattering/ReducedMass.lean`](../../../PhyslibColdAtoms/Scattering/ReducedMass.lean).

## Overview

Two atoms with masses `m₁` and `m₂` interact through `V(|x₁ - x₂|)`. In the coordinates
`X = (m₁x₁ + m₂x₂)/M` (centre of mass, `M = m₁ + m₂`) and `x = x₁ - x₂` the kinetic energy splits
into that of a free particle of mass `M` and that of one particle of the reduced mass
`m_r = m₁m₂/M`. The interaction only concerns the second.

For equal masses `m_r = m/2`. So everything in this folder that is written for two atoms of mass `m`
holds for two different atoms with `m` replaced by `2m_r`. The potential enters as
`U = 2m_r V/ħ²`, and the coupling becomes `g = 2πħ²a/m_r`.

## Key results

* `kinetic_eq`, `momentum_eq` : `p₁²/2m₁ + p₂²/2m₂ = P²/2M + p²/2m_r`.
* `laplacian_separation` : **the same for waves**, for every wave of two atoms that is twice
  differentiable, in any dimension: `Δ₁/m₁ + Δ₂/m₂ = Δ_X/M + Δ_x/m_r`.
* `schroedinger_product` : a centre-of-mass wave times a relative wave solves the equation of two
  atoms, and the energies add up.
* `ShortRange.two_species_equation` : the wave `e^{iK·X} u(r)/r` of a pair that moves with total
  momentum `ħK` has the energy `ħ²K²/2M + ħ²k²/2m_r`.
* `speciesCoupling`, `ShortRange.integral_speciesPotential_mul_pairWave`,
  `ShortRange.flux_pairWave_species`, `ShortRange.tendsto_speciesCoupling_born`,
  `ShortRange.tendsto_species_energy_sub_contact` : **the coupling is `2πħ²a/m_r`**, by the
  same two ways as for equal masses.
* `speciesCoupling_self`, `ShortRange.speciesPotential_self` : equal masses give back `4πħ²a/m` and
  the potential used before.

## A. The reduced mass

### `PhyslibColdAtoms.Scattering.reducedMass`

The reduced mass `m₁m₂/(m₁ + m₂)`.

```lean
def PhyslibColdAtoms.Scattering.reducedMass (m₁ m₂ : ℝ) : ℝ
```

Definition:

```lean
noncomputable def reducedMass (m₁ m₂ : ℝ) : ℝ := m₁ * m₂ / (m₁ + m₂)
```

### `PhyslibColdAtoms.Scattering.reducedMass_comm`

```lean
theorem PhyslibColdAtoms.Scattering.reducedMass_comm (m₁ m₂ : ℝ) :
  PhyslibColdAtoms.Scattering.reducedMass m₁ m₂ = PhyslibColdAtoms.Scattering.reducedMass m₂ m₁
```

### `PhyslibColdAtoms.Scattering.two_mul_reducedMass_self`

For equal masses `2m_r = m`.

```lean
theorem PhyslibColdAtoms.Scattering.two_mul_reducedMass_self (m : ℝ) :
  2 * PhyslibColdAtoms.Scattering.reducedMass m m = m
```

### `PhyslibColdAtoms.Scattering.reducedMass_pos`

```lean
theorem PhyslibColdAtoms.Scattering.reducedMass_pos {m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) :
  0 < PhyslibColdAtoms.Scattering.reducedMass m₁ m₂
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`

### `PhyslibColdAtoms.Scattering.inv_reducedMass`

`1/m_r = 1/m₁ + 1/m₂`.

```lean
theorem PhyslibColdAtoms.Scattering.inv_reducedMass {m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) :
  (PhyslibColdAtoms.Scattering.reducedMass m₁ m₂)⁻¹ = m₁⁻¹ + m₂⁻¹
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`

### `PhyslibColdAtoms.Scattering.reducedMass_lt_left`

The reduced mass is smaller than either mass.

```lean
theorem PhyslibColdAtoms.Scattering.reducedMass_lt_left {m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) :
  PhyslibColdAtoms.Scattering.reducedMass m₁ m₂ < m₁
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`

### `PhyslibColdAtoms.Scattering.min_le_two_mul_reducedMass`

It is at least half of the smaller mass, with equality for equal masses.

```lean
theorem PhyslibColdAtoms.Scattering.min_le_two_mul_reducedMass {m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) :
  min m₁ m₂ ≤ 2 * PhyslibColdAtoms.Scattering.reducedMass m₁ m₂
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`

### `PhyslibColdAtoms.Scattering.reducedMass_lt_of_lt`

A heavier partner gives a larger reduced mass.

```lean
theorem PhyslibColdAtoms.Scattering.reducedMass_lt_of_lt {m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) {m₃ : ℝ}
  (h : m₂ < m₃) :
  PhyslibColdAtoms.Scattering.reducedMass m₁ m₂ < PhyslibColdAtoms.Scattering.reducedMass m₁ m₃
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `h : m₂ < m₃`

## B. Centre of mass and relative motion, classically

### `PhyslibColdAtoms.Scattering.centre`

The centre of mass.

```lean
def PhyslibColdAtoms.Scattering.centre.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] (m₁ m₂ : ℝ) (x₁ x₂ : E) : E
```

Definition:

```lean
noncomputable def centre (m₁ m₂ : ℝ) (x₁ x₂ : E) : E :=
  (m₁ / (m₁ + m₂)) • x₁ + (m₂ / (m₁ + m₂)) • x₂
```

### `PhyslibColdAtoms.Scattering.sub_centre_left`

Atom one seen from the centre of mass.

```lean
theorem PhyslibColdAtoms.Scattering.sub_centre_left.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {m₁ m₂ : ℝ} (hM : m₁ + m₂ ≠ 0) (x₁ x₂ : E) :
  x₁ - PhyslibColdAtoms.Scattering.centre m₁ m₂ x₁ x₂ = (m₂ / (m₁ + m₂)) • (x₁ - x₂)
```

Hypotheses:

- `hM : m₁ + m₂ ≠ 0`

### `PhyslibColdAtoms.Scattering.sub_centre_right`

Atom two seen from the centre of mass, on the opposite side.

```lean
theorem PhyslibColdAtoms.Scattering.sub_centre_right.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {m₁ m₂ : ℝ} (hM : m₁ + m₂ ≠ 0) (x₁ x₂ : E) :
  x₂ - PhyslibColdAtoms.Scattering.centre m₁ m₂ x₁ x₂ = -((m₁ / (m₁ + m₂)) • (x₁ - x₂))
```

Hypotheses:

- `hM : m₁ + m₂ ≠ 0`

### `PhyslibColdAtoms.Scattering.centre_swap`

Exchange of two atoms of equal mass leaves the centre of mass alone.

```lean
theorem PhyslibColdAtoms.Scattering.centre_swap.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] (m : ℝ) (x₁ x₂ : E) :
  PhyslibColdAtoms.Scattering.centre m m x₂ x₁ = PhyslibColdAtoms.Scattering.centre m m x₁ x₂
```

### `PhyslibColdAtoms.Scattering.kinetic_eq`

**Kinetic energy splits**: `½m₁v₁² + ½m₂v₂² = ½MV² + ½m_r v²`.

```lean
theorem PhyslibColdAtoms.Scattering.kinetic_eq.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {m₁ m₂ : ℝ} (hM : m₁ + m₂ ≠ 0) (v₁ v₂ : E) :
  m₁ / 2 * ‖v₁‖ ^ 2 + m₂ / 2 * ‖v₂‖ ^ 2 =
    (m₁ + m₂) / 2 * ‖PhyslibColdAtoms.Scattering.centre m₁ m₂ v₁ v₂‖ ^ 2 +
      PhyslibColdAtoms.Scattering.reducedMass m₁ m₂ / 2 * ‖v₁ - v₂‖ ^ 2
```

Hypotheses:

- `hM : m₁ + m₂ ≠ 0`

### `PhyslibColdAtoms.Scattering.momentum_eq`

The momentum of the relative motion, `m_r(v₁ - v₂) = (m₂p₁ - m₁p₂)/M`.

```lean
theorem PhyslibColdAtoms.Scattering.momentum_eq.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] (m₁ m₂ : ℝ) (v₁ v₂ : E) :
  PhyslibColdAtoms.Scattering.reducedMass m₁ m₂ • (v₁ - v₂) =
    (m₂ / (m₁ + m₂)) • m₁ • v₁ - (m₁ / (m₁ + m₂)) • m₂ • v₂
```

## C. Functions that are twice differentiable at a point

### `PhyslibColdAtoms.Scattering.TwiceDiffAt`

`f` is differentiable near `x` and its derivative is differentiable at `x`. This is less than
two continuous derivatives, so it covers a radial wave at a point where the potential is only
continuous there.

```lean
structure PhyslibColdAtoms.Scattering.TwiceDiffAt.{u_1, u_2} {E : Type u_1} {F : Type u_2}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F)
  (x : E) : Prop
```

Definition:

```lean
structure TwiceDiffAt (f : E → F) (x : E) : Prop where
  near : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y
  fderiv : DifferentiableAt ℝ (fderiv ℝ f) x
```

### `ContDiffAt.twiceDiffAt`

```lean
theorem ContDiffAt.twiceDiffAt.{u_1, u_2} {E : Type u_1} {F : Type u_2} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}
  (h : ContDiffAt ℝ 2 f x) : PhyslibColdAtoms.Scattering.TwiceDiffAt f x
```

Hypotheses:

- `h : ContDiffAt ℝ 2 f x`

### `PhyslibColdAtoms.Scattering.TwiceDiffAt.fderiv_affine`

```lean
theorem PhyslibColdAtoms.Scattering.TwiceDiffAt.fderiv_affine.{u_1, u_2, u_3} {E : Type u_1} {F : Type u_2}
  {G : Type u_3} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {A : E →L[ℝ] G} {c : G} {Φ : G → F} {x : E}
  (h : PhyslibColdAtoms.Scattering.TwiceDiffAt Φ (A x + c)) :
  (fderiv ℝ fun y => Φ (A y + c)) =ᶠ[nhds x] fun y => fderiv ℝ Φ (A y + c) ∘SL A
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.TwiceDiffAt Φ (A x + c)`

### `PhyslibColdAtoms.Scattering.TwiceDiffAt.affine`

An affine change of variables keeps the property.

```lean
theorem PhyslibColdAtoms.Scattering.TwiceDiffAt.affine.{u_1, u_2, u_3} {E : Type u_1} {F : Type u_2}
  {G : Type u_3} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {A : E →L[ℝ] G} {c : G} {Φ : G → F} {x : E}
  (h : PhyslibColdAtoms.Scattering.TwiceDiffAt Φ (A x + c)) :
  PhyslibColdAtoms.Scattering.TwiceDiffAt (fun y => Φ (A y + c)) x
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.TwiceDiffAt Φ (A x + c)`

### `PhyslibColdAtoms.Scattering.TwiceDiffAt.fderiv_fderiv_affine`

Second derivatives after an affine change of variables.

```lean
theorem PhyslibColdAtoms.Scattering.TwiceDiffAt.fderiv_fderiv_affine.{u_1, u_2, u_3} {E : Type u_1}
  {F : Type u_2} {G : Type u_3} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {A : E →L[ℝ] G} {c : G} {Φ : G → F}
  {x : E} (h : PhyslibColdAtoms.Scattering.TwiceDiffAt Φ (A x + c)) (v w : E) :
  ((fderiv ℝ (fderiv ℝ fun y => Φ (A y + c)) x) v) w =
    ((fderiv ℝ (fderiv ℝ Φ) (A x + c)) (A v)) (A w)
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.TwiceDiffAt Φ (A x + c)`

### `PhyslibColdAtoms.Scattering.TwiceDiffAt.mul`

```lean
theorem PhyslibColdAtoms.Scattering.TwiceDiffAt.mul.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {x : E} {f g : E → ℂ} (hf : PhyslibColdAtoms.Scattering.TwiceDiffAt f x)
  (hg : PhyslibColdAtoms.Scattering.TwiceDiffAt g x) :
  PhyslibColdAtoms.Scattering.TwiceDiffAt (fun y => f y * g y) x
```

Hypotheses:

- `hf : PhyslibColdAtoms.Scattering.TwiceDiffAt f x`
- `hg : PhyslibColdAtoms.Scattering.TwiceDiffAt g x`

### `PhyslibColdAtoms.Scattering.TwiceDiffAt.fderiv_fderiv_clm`

Second derivative along a direction of a constant times a function.

```lean
theorem PhyslibColdAtoms.Scattering.TwiceDiffAt.fderiv_fderiv_clm.{u_1, u_2, u_3} {E : Type u_1}
  {F : Type u_2} {G : Type u_3} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {x : E} (L : F →L[ℝ] G) {f : E → F}
  (hf : PhyslibColdAtoms.Scattering.TwiceDiffAt f x) (v w : E) :
  ((fderiv ℝ (fderiv ℝ fun y => L (f y)) x) v) w = L (((fderiv ℝ (fderiv ℝ f) x) v) w)
```

Hypotheses:

- `hf : PhyslibColdAtoms.Scattering.TwiceDiffAt f x`

### `PhyslibColdAtoms.Scattering.TwiceDiffAt.clm`

```lean
theorem PhyslibColdAtoms.Scattering.TwiceDiffAt.clm.{u_1, u_2, u_3} {E : Type u_1} {F : Type u_2}
  {G : Type u_3} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {x : E} (L : F →L[ℝ] G) {f : E → F}
  (hf : PhyslibColdAtoms.Scattering.TwiceDiffAt f x) :
  PhyslibColdAtoms.Scattering.TwiceDiffAt (fun y => L (f y)) x
```

Hypotheses:

- `hf : PhyslibColdAtoms.Scattering.TwiceDiffAt f x`

## D. Centre of mass and relative motion of a wave

### `PhyslibColdAtoms.Scattering.laplacian_eq_sum`

```lean
theorem PhyslibColdAtoms.Scattering.laplacian_eq_sum.{u_1, u_2} {E : Type u_1} {F : Type u_2}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] (f : E → F) (x : E) :
  Laplacian.laplacian f x =
    ∑ i, ((fderiv ℝ (fderiv ℝ f) x) ((stdOrthonormalBasis ℝ E) i)) ((stdOrthonormalBasis ℝ E) i)
```

Hypotheses:

- `[FiniteDimensional ℝ E]`

### `PhyslibColdAtoms.Scattering.laplacian_clm`

A linear map can be taken out of the Laplacian.

```lean
theorem PhyslibColdAtoms.Scattering.laplacian_clm.{u_1, u_2, u_3} {E : Type u_1} {F : Type u_2}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {G : Type u_3} [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G)
  {f : E → F} {x : E} (hf : PhyslibColdAtoms.Scattering.TwiceDiffAt f x) :
  Laplacian.laplacian (fun y => L (f y)) x = L (Laplacian.laplacian f x)
```

Hypotheses:

- `[FiniteDimensional ℝ E]`
- `hf : PhyslibColdAtoms.Scattering.TwiceDiffAt f x`

### `PhyslibColdAtoms.Scattering.laplacian_separation`

**Centre of mass and relative motion separate**, for every wave `Φ(X, x)` of two atoms that is
twice differentiable at the point, in any dimension: the kinetic energy
`Δ₁/m₁ + Δ₂/m₂` is `Δ_X/M + Δ_x/m_r`.

```lean
theorem PhyslibColdAtoms.Scattering.laplacian_separation.{u_1, u_2} {E : Type u_1} {F : Type u_2}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) {Φ : E × E → F} {x₁ x₂ : E}
  (hΦ :
    PhyslibColdAtoms.Scattering.TwiceDiffAt Φ
      (PhyslibColdAtoms.Scattering.centre m₁ m₂ x₁ x₂, x₁ - x₂)) :
  m₁⁻¹ •
        Laplacian.laplacian (fun y => Φ (PhyslibColdAtoms.Scattering.centre m₁ m₂ y x₂, y - x₂))
          x₁ +
      m₂⁻¹ •
        Laplacian.laplacian (fun y => Φ (PhyslibColdAtoms.Scattering.centre m₁ m₂ x₁ y, x₁ - y))
          x₂ =
    (m₁ + m₂)⁻¹ •
        Laplacian.laplacian (fun X => Φ (X, x₁ - x₂))
          (PhyslibColdAtoms.Scattering.centre m₁ m₂ x₁ x₂) +
      (PhyslibColdAtoms.Scattering.reducedMass m₁ m₂)⁻¹ •
        Laplacian.laplacian (fun x => Φ (PhyslibColdAtoms.Scattering.centre m₁ m₂ x₁ x₂, x))
          (x₁ - x₂)
```

Hypotheses:

- `[FiniteDimensional ℝ E]`
- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hΦ : PhyslibColdAtoms.Scattering.TwiceDiffAt Φ (PhyslibColdAtoms.Scattering.centre m₁ m₂ x₁ x₂, x₁ - x₂)`

### `PhyslibColdAtoms.Scattering.schroedinger_product`

**Product waves of two atoms.** If `χ` solves the free equation for the mass `M` at the centre
of mass, and `ψ` the equation for the reduced mass with the potential energy `V` at the relative
position, then `χ(X) ψ(x)` solves the equation of the two atoms, with the sum of the energies.

```lean
theorem PhyslibColdAtoms.Scattering.schroedinger_product.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂)
  {ħ V Ec Er : ℝ} {χ ψ : E → ℂ} {x₁ x₂ : E}
  (hχ : PhyslibColdAtoms.Scattering.TwiceDiffAt χ (PhyslibColdAtoms.Scattering.centre m₁ m₂ x₁ x₂))
  (hψ : PhyslibColdAtoms.Scattering.TwiceDiffAt ψ (x₁ - x₂))
  (eχ :
    -↑(ħ ^ 2 / (2 * (m₁ + m₂))) *
        Laplacian.laplacian χ (PhyslibColdAtoms.Scattering.centre m₁ m₂ x₁ x₂) =
      ↑Ec * χ (PhyslibColdAtoms.Scattering.centre m₁ m₂ x₁ x₂))
  (eψ :
    -↑(ħ ^ 2 / (2 * PhyslibColdAtoms.Scattering.reducedMass m₁ m₂)) *
          Laplacian.laplacian ψ (x₁ - x₂) +
        ↑V * ψ (x₁ - x₂) =
      ↑Er * ψ (x₁ - x₂)) :
  -↑(ħ ^ 2 / (2 * m₁)) *
          Laplacian.laplacian
            (fun y => χ (PhyslibColdAtoms.Scattering.centre m₁ m₂ y x₂) * ψ (y - x₂)) x₁ -
        ↑(ħ ^ 2 / (2 * m₂)) *
          Laplacian.laplacian
            (fun y => χ (PhyslibColdAtoms.Scattering.centre m₁ m₂ x₁ y) * ψ (x₁ - y)) x₂ +
      ↑V * (χ (PhyslibColdAtoms.Scattering.centre m₁ m₂ x₁ x₂) * ψ (x₁ - x₂)) =
    ↑(Ec + Er) * (χ (PhyslibColdAtoms.Scattering.centre m₁ m₂ x₁ x₂) * ψ (x₁ - x₂))
```

Hypotheses:

- `[FiniteDimensional ℝ E]`
- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hχ : PhyslibColdAtoms.Scattering.TwiceDiffAt χ (PhyslibColdAtoms.Scattering.centre m₁ m₂ x₁ x₂)`
- `hψ : PhyslibColdAtoms.Scattering.TwiceDiffAt ψ (x₁ - x₂)`
- `eχ : -↑(ħ ^ 2 / (2 * (m₁ + m₂))) * Laplacian.laplacian χ (PhyslibColdAtoms.Scattering.centre m₁ m₂ x₁ x₂) = ↑Ec * χ (PhyslibColdAtoms.Scattering.centre m₁ m₂ x₁ x₂)`
- `eψ : -↑(ħ ^ 2 / (2 * PhyslibColdAtoms.Scattering.reducedMass m₁ m₂)) * Laplacian.laplacian ψ (x₁ - x₂) + ↑V * ψ (x₁ - x₂) = ↑Er * ψ (x₁ - x₂)`

### `PhyslibColdAtoms.Scattering.laplacian_planeWave`

A plane wave `e^{iK·X}` has the Laplacian `-|K|² e^{iK·X}`.

```lean
theorem PhyslibColdAtoms.Scattering.laplacian_planeWave.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (K X : E) :
  PhyslibColdAtoms.Scattering.TwiceDiffAt (fun Y => Complex.exp (Complex.I * ↑(inner ℝ K Y))) X ∧
    Laplacian.laplacian (fun Y => Complex.exp (Complex.I * ↑(inner ℝ K Y))) X =
      -↑(‖K‖ ^ 2) * Complex.exp (Complex.I * ↑(inner ℝ K X))
```

Hypotheses:

- `[FiniteDimensional ℝ E]`

## E. The radial wave of two different atoms

### `PhyslibColdAtoms.Scattering.twiceDiffAt_radial`

A function of the distance alone is twice differentiable where its radial part is.

```lean
theorem PhyslibColdAtoms.Scattering.twiceDiffAt_radial {f f' : ℝ → ℝ} {f'' : ℝ}
  {x : PhyslibColdAtoms.Scattering.Space3} (hx : x ≠ 0)
  (hf : ∀ᶠ (r : ℝ) in nhds ‖x‖, HasDerivAt f (f' r) r) (hf' : HasDerivAt f' f'' ‖x‖) :
  PhyslibColdAtoms.Scattering.TwiceDiffAt (fun y => f ‖y‖) x
```

Hypotheses:

- `hx : x ≠ 0`
- `hf : ∀ᶠ (r : ℝ) in nhds ‖x‖, HasDerivAt f (f' r) r`
- `hf' : HasDerivAt f' f'' ‖x‖`

### `PhyslibColdAtoms.Scattering.twiceDiffAt_radialWave`

So is `u(|x|)/|x|` for a radial wave `u`, where the potential is continuous.

```lean
theorem PhyslibColdAtoms.Scattering.twiceDiffAt_radialWave {W u p : ℝ → ℝ} {M : ℝ}
  (h : PhyslibColdAtoms.Scattering.IsRadialWave W u p)
  (hW : PhyslibColdAtoms.Scattering.BoundedBy W M) {x : PhyslibColdAtoms.Scattering.Space3}
  (hx : x ≠ 0) (hc : ContinuousAt W ‖x‖) :
  PhyslibColdAtoms.Scattering.TwiceDiffAt (fun y => u ‖y‖ / ‖y‖) x
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsRadialWave W u p`
- `hW : PhyslibColdAtoms.Scattering.BoundedBy W M`
- `hx : x ≠ 0`
- `hc : ContinuousAt W ‖x‖`

### `PhyslibColdAtoms.Scattering.ShortRange.speciesPotential`

The potential energy `V = ħ²U/(2m_r)` of two different atoms at distance `r`.

```lean
def PhyslibColdAtoms.Scattering.ShortRange.speciesPotential (S : PhyslibColdAtoms.Scattering.ShortRange)
  (m₁ m₂ r : ℝ) : ℝ
```

Definition:

```lean
noncomputable def speciesPotential (r : ℝ) : ℝ := ℏ ^ 2 / (2 * reducedMass m₁ m₂) * S.U r
```

### `PhyslibColdAtoms.Scattering.ShortRange.speciesPotential_eq`

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.speciesPotential_eq
  (S : PhyslibColdAtoms.Scattering.ShortRange) (m₁ m₂ : ℝ) :
  S.speciesPotential m₁ m₂ = S.potential (2 * PhyslibColdAtoms.Scattering.reducedMass m₁ m₂)
```

### `PhyslibColdAtoms.Scattering.ShortRange.speciesPotential_self`

Equal masses give back the potential of two atoms of mass `m`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.speciesPotential_self
  (S : PhyslibColdAtoms.Scattering.ShortRange) (m : ℝ) : S.speciesPotential m m = S.potential m
```

### `PhyslibColdAtoms.Scattering.ShortRange.speciesWave`

The wave `e^{iK·X} u(r)/r` of two atoms with total momentum `ħK` and no relative angular
momentum.

```lean
def PhyslibColdAtoms.Scattering.ShortRange.speciesWave (S : PhyslibColdAtoms.Scattering.ShortRange)
  (m₁ m₂ : ℝ) (K : PhyslibColdAtoms.Scattering.Space3) (k : ℝ)
  (x₁ x₂ : PhyslibColdAtoms.Scattering.Space3) : ℂ
```

Definition:

```lean
noncomputable def speciesWave (K : Space3) (k : ℝ) (x₁ x₂ : Space3) : ℂ :=
  Complex.exp (Complex.I * (inner ℝ K (centre m₁ m₂ x₁ x₂) : ℝ)) *
    (S.u k ‖x₁ - x₂‖ / ‖x₁ - x₂‖ : ℝ)
```

### `PhyslibColdAtoms.Scattering.ShortRange.speciesWave_zero`

With the centre of mass at rest this is the wave used for equal masses.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.speciesWave_zero (S : PhyslibColdAtoms.Scattering.ShortRange)
  (m₁ m₂ k : ℝ) (x₁ x₂ : PhyslibColdAtoms.Scattering.Space3) :
  S.speciesWave m₁ m₂ 0 k x₁ x₂ = ↑(S.twoAtomWave k x₁ x₂)
```

### `PhyslibColdAtoms.Scattering.ShortRange.two_species_equation`

**The Schrödinger equation of two different atoms**, at every pair of positions outside the core
where `V` is continuous:
`(-ħ²Δ₁/2m₁ - ħ²Δ₂/2m₂ + V)Ψ = (ħ²K²/2M + ħ²k²/2m_r)Ψ`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.two_species_equation
  (S : PhyslibColdAtoms.Scattering.ShortRange) {m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂)
  (K : PhyslibColdAtoms.Scattering.Space3) (k : ℝ) {x₁ x₂ : PhyslibColdAtoms.Scattering.Space3}
  (hx : x₁ ≠ x₂) (hc : ContinuousAt S.U ‖x₁ - x₂‖) :
  -↑(↑Constants.ℏ ^ 2 / (2 * m₁)) * Laplacian.laplacian (fun y => S.speciesWave m₁ m₂ K k y x₂) x₁ -
        ↑(↑Constants.ℏ ^ 2 / (2 * m₂)) *
          Laplacian.laplacian (fun y => S.speciesWave m₁ m₂ K k x₁ y) x₂ +
      ↑(S.speciesPotential m₁ m₂ ‖x₁ - x₂‖) * S.speciesWave m₁ m₂ K k x₁ x₂ =
    ↑(↑Constants.ℏ ^ 2 * ‖K‖ ^ 2 / (2 * (m₁ + m₂)) +
          ↑Constants.ℏ ^ 2 * k ^ 2 / (2 * PhyslibColdAtoms.Scattering.reducedMass m₁ m₂)) *
      S.speciesWave m₁ m₂ K k x₁ x₂
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hx : x₁ ≠ x₂`
- `hc : ContinuousAt S.U ‖x₁ - x₂‖`

## F. The coupling

### `PhyslibColdAtoms.Scattering.speciesCoupling`

The coupling of two different atoms with scattering length `a`: `g = 2πħ²a/m_r`.

```lean
def PhyslibColdAtoms.Scattering.speciesCoupling (m₁ m₂ a : ℝ) : ℝ
```

Definition:

```lean
noncomputable def speciesCoupling (m₁ m₂ a : ℝ) : ℝ :=
  2 * Real.pi * ℏ ^ 2 * a / reducedMass m₁ m₂
```

### `PhyslibColdAtoms.Scattering.speciesCoupling_eq`

It is `4πħ²a/m` with `2m_r` in the place of `m`.

```lean
theorem PhyslibColdAtoms.Scattering.speciesCoupling_eq (m₁ m₂ a : ℝ) :
  PhyslibColdAtoms.Scattering.speciesCoupling m₁ m₂ a =
    4 * Real.pi * ↑Constants.ℏ ^ 2 * a / (2 * PhyslibColdAtoms.Scattering.reducedMass m₁ m₂)
```

### `PhyslibColdAtoms.Scattering.speciesCoupling_self`

**Equal masses give back `4πħ²a/m`.**

```lean
theorem PhyslibColdAtoms.Scattering.speciesCoupling_self (m a : ℝ) :
  PhyslibColdAtoms.Scattering.speciesCoupling m m a = 4 * Real.pi * ↑Constants.ℏ ^ 2 * a / m
```

### `PhyslibColdAtoms.Scattering.speciesCoupling_comm`

```lean
theorem PhyslibColdAtoms.Scattering.speciesCoupling_comm (m₁ m₂ a : ℝ) :
  PhyslibColdAtoms.Scattering.speciesCoupling m₁ m₂ a =
    PhyslibColdAtoms.Scattering.speciesCoupling m₂ m₁ a
```

### `PhyslibColdAtoms.Scattering.ShortRange.integral_speciesPotential_mul_pairWave`

**The coupling of two different atoms, first way**: without a core, `∫ V ψ₀ d³x = 2πħ²a/m_r`,
with `ψ₀` the zero-energy wave of the relative motion that is `1` far away.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.integral_speciesPotential_mul_pairWave
  (S : PhyslibColdAtoms.Scattering.ShortRange) (m₁ m₂ : ℝ) (hc : S.core = 0)
  (hp : S.p 0 S.range ≠ 0) :
  ∫ (x : PhyslibColdAtoms.Scattering.Space3), S.speciesPotential m₁ m₂ ‖x‖ * S.pairWave ‖x‖ =
    PhyslibColdAtoms.Scattering.speciesCoupling m₁ m₂ S.scatteringLength
```

Hypotheses:

- `hc : S.core = 0`
- `hp : S.p 0 S.range ≠ 0`

### `PhyslibColdAtoms.Scattering.ShortRange.flux_pairWave_species`

With or without a core, `ħ²/2m_r` times the flux of the zero-energy wave through a sphere
outside the range is the same coupling.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.flux_pairWave_species
  (S : PhyslibColdAtoms.Scattering.ShortRange) (m₁ m₂ : ℝ) (hp : S.p 0 S.range ≠ 0) {r : ℝ}
  (hr : S.range < r) :
  ∃ s,
    HasDerivAt S.pairWave s r ∧
      ↑Constants.ℏ ^ 2 / (2 * PhyslibColdAtoms.Scattering.reducedMass m₁ m₂) *
          (4 * Real.pi * r ^ 2 * s) =
        PhyslibColdAtoms.Scattering.speciesCoupling m₁ m₂ S.scatteringLength
```

Hypotheses:

- `hp : S.p 0 S.range ≠ 0`
- `hr : S.range < r`

### `PhyslibColdAtoms.Scattering.ShortRange.speciesCoupling_le_integral`

For repulsion the bare potential overestimates the coupling.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.speciesCoupling_le_integral
  (S : PhyslibColdAtoms.Scattering.ShortRange) {m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂)
  (hc : S.core = 0) (hU : ∀ (r : ℝ), 0 ≤ r → 0 ≤ S.U r) :
  PhyslibColdAtoms.Scattering.speciesCoupling m₁ m₂ S.scatteringLength ≤
    ∫ (x : PhyslibColdAtoms.Scattering.Space3), S.speciesPotential m₁ m₂ ‖x‖
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hc : S.core = 0`
- `hU : ∀ (r : ℝ), 0 ≤ r → 0 ≤ S.U r`

### `PhyslibColdAtoms.Scattering.ShortRange.tendsto_speciesCoupling_born`

Born approximation: for the weak potential `lV` the coupling divided by `l` tends to
`∫ V d³x`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.tendsto_speciesCoupling_born
  (S : PhyslibColdAtoms.Scattering.ShortRange) (m₁ m₂ : ℝ) (hc : S.core = 0) :
  Filter.Tendsto
    (fun l => PhyslibColdAtoms.Scattering.speciesCoupling m₁ m₂ (S.scale l).scatteringLength / l)
    (nhdsWithin 0 {0}ᶜ)
    (nhds (∫ (x : PhyslibColdAtoms.Scattering.Space3), S.speciesPotential m₁ m₂ ‖x‖))
```

Hypotheses:

- `hc : S.core = 0`

### `PhyslibColdAtoms.Scattering.ShortRange.tendsto_species_energy_sub_contact`

**The coupling of two different atoms, second way**: when the relative wave vanishes at a large
distance `L`, the s-wave levels `ħ²k²/2m_r` shift by `g|φₙ(0)|²` up to terms smaller than `1/L³`,
with `g = 2πħ²a/m_r`, hard core or not.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.tendsto_species_energy_sub_contact
  (S : PhyslibColdAtoms.Scattering.ShortRange) (m₁ m₂ : ℝ) (hp : S.p 0 S.range ≠ 0) {n : ℕ}
  (hn : 1 ≤ n) {k : ℝ → ℝ} (h1 : ∀ᶠ (L : ℝ) in Filter.atTop, |k L * L - ↑n * Real.pi| ≤ 1)
  (h0 : ∀ᶠ (L : ℝ) in Filter.atTop, S.u (k L) L = 0) :
  Filter.Tendsto
    (fun L =>
      L ^ 3 *
        (↑Constants.ℏ ^ 2 * k L ^ 2 / (2 * PhyslibColdAtoms.Scattering.reducedMass m₁ m₂) -
            ↑Constants.ℏ ^ 2 * (↑n * Real.pi / L) ^ 2 /
              (2 * PhyslibColdAtoms.Scattering.reducedMass m₁ m₂) -
          PhyslibColdAtoms.Scattering.contactEnergy
            (PhyslibColdAtoms.Scattering.speciesCoupling m₁ m₂ S.scatteringLength) n L))
    Filter.atTop (nhds 0)
```

Hypotheses:

- `hp : S.p 0 S.range ≠ 0`
- `hn : 1 ≤ n`
- `h1 : ∀ᶠ (L : ℝ) in Filter.atTop, |k L * L - ↑n * Real.pi| ≤ 1`
- `h0 : ∀ᶠ (L : ℝ) in Filter.atTop, S.u (k L) L = 0`

### `PhyslibColdAtoms.Scattering.ShortRange.eq_speciesCoupling_of_tendsto`

No other contact term does this.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.eq_speciesCoupling_of_tendsto
  (S : PhyslibColdAtoms.Scattering.ShortRange) (m₁ m₂ : ℝ) (hp : S.p 0 S.range ≠ 0) {g : ℝ} {n : ℕ}
  (hn : 1 ≤ n) {k : ℝ → ℝ} (h1 : ∀ᶠ (L : ℝ) in Filter.atTop, |k L * L - ↑n * Real.pi| ≤ 1)
  (h0 : ∀ᶠ (L : ℝ) in Filter.atTop, S.u (k L) L = 0)
  (hg :
    Filter.Tendsto
      (fun L =>
        L ^ 3 *
          (↑Constants.ℏ ^ 2 * k L ^ 2 / (2 * PhyslibColdAtoms.Scattering.reducedMass m₁ m₂) -
              ↑Constants.ℏ ^ 2 * (↑n * Real.pi / L) ^ 2 /
                (2 * PhyslibColdAtoms.Scattering.reducedMass m₁ m₂) -
            PhyslibColdAtoms.Scattering.contactEnergy g n L))
      Filter.atTop (nhds 0)) :
  g = PhyslibColdAtoms.Scattering.speciesCoupling m₁ m₂ S.scatteringLength
```

Hypotheses:

- `hp : S.p 0 S.range ≠ 0`
- `hn : 1 ≤ n`
- `h1 : ∀ᶠ (L : ℝ) in Filter.atTop, |k L * L - ↑n * Real.pi| ≤ 1`
- `h0 : ∀ᶠ (L : ℝ) in Filter.atTop, S.u (k L) L = 0`
- `hg : Filter.Tendsto (fun L => L ^ 3 * (↑Constants.ℏ ^ 2 * k L ^ 2 / (2 * PhyslibColdAtoms.Scattering.reducedMass m₁ m₂) - ↑Constants.ℏ ^ 2 * (↑n * Real.pi / L) ^ 2 / (2 * PhyslibColdAtoms.Scattering.reducedMass m₁ m₂) - PhyslibColdAtoms.Scattering.contactEnergy g n L)) Filter.atTop (nhds 0)`
