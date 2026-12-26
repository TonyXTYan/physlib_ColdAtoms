# Lasers with a part that turns against the atom

Module `PhyslibColdAtoms.Scattering.FarLasers`, source [`PhyslibColdAtoms/Scattering/FarLasers.lean`](../../../PhyslibColdAtoms/Scattering/FarLasers.lean).

## Overview

The two beams of a pulse couple an atom to its excited state in two ways. One is near the resonance, and the other one is off by the sum of the frequencies of the light and of the atom. This file adds such couplings to any lasers and shows that they change
little.

## Key results

* `Lasers.withFar` : lasers with further couplings that are on during a pulse.
* `Lasers.Turns.withFar_close` : **an atom at a known place ends almost as without these couplings**, up to `farOff`.
* `NearIdeal.withFar` : lasers that are near ideal stay near ideal.

## Hypotheses

Those of `FarCouplings`: the energies of the states that the further couplings join differ by at least `G`, for all momenta of interest.

### `PhyslibColdAtoms.Scattering.Lasers.withFar`

**Lasers with further couplings** `C`, which are on from the time `s₀` for the time `T`, with the strength `p` in time and the profile `h`.

```lean
def PhyslibColdAtoms.Scattering.Lasers.withFar.{u_1, u_2} {ι : Type u_1} {S : Type u_2}
  (L : PhyslibColdAtoms.Scattering.Lasers ι S) (C : ι → ι → ℂ) (p : ℝ → ℝ) (s₀ T : ℝ) (h : S → ℝ) :
  PhyslibColdAtoms.Scattering.Lasers ι S
```

Definition:

```lean
noncomputable def Lasers.withFar (L : Lasers ι S) (C : ι → ι → ℂ) (p : ℝ → ℝ) (s₀ T : ℝ) (h : S → ℝ) : Lasers ι S := by
  classical
  exact {
    energy := L.energy
    strength := fun i j s => if C i j = 0 then L.strength i j s else C i j * ((if s ∈ Ico s₀ (s₀ + T) then p (s - s₀) else 0 : ℝ) : ℂ)
    profile := fun i j v => if C i j = 0 then L.profile i j v else (h v : ℂ) }
```

### `PhyslibColdAtoms.Scattering.Lasers.Apart`

Couplings between other pairs of states than those that the lasers `L` join.

```lean
structure PhyslibColdAtoms.Scattering.Lasers.Apart.{u_1, u_2} {ι : Type u_1} {S : Type u_2}
  (L : PhyslibColdAtoms.Scattering.Lasers ι S) (C : ι → ι → ℂ) : Prop
```

Definition:

```lean
structure Lasers.Apart (L : Lasers ι S) (C : ι → ι → ℂ) : Prop where
  symm : ∀ i j, conj (C i j) = C j i
  diag : ∀ i, C i i = 0
  apart : ∀ i j, C i j ≠ 0 → ∀ s, L.strength i j s = 0
```

### `PhyslibColdAtoms.Scattering.Lasers.Apart.eq_zero`

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.Apart.eq_zero.{u_1, u_2} {ι : Type u_1} {S : Type u_2}
  {L : PhyslibColdAtoms.Scattering.Lasers ι S} {C : ι → ι → ℂ} (H : L.Apart C) {i j : ι} :
  C i j = 0 ↔ C j i = 0
```

Hypotheses:

- `H : L.Apart C`

### `PhyslibColdAtoms.Scattering.Lasers.Apart.apply`

The couplings of `L` and the further ones act on different pairs of states.

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.Apart.apply.{u_1, u_2} {ι : Type u_1} {S : Type u_2}
  {L : PhyslibColdAtoms.Scattering.Lasers ι S} {C : ι → ι → ℂ} {p : ℝ → ℝ} {s₀ T : ℝ} {h : S → ℝ}
  (H : L.Apart C) (i j : ι) (s : ℝ) (v : S) :
  (L.withFar C p s₀ T h).strength i j s * (L.withFar C p s₀ T h).profile i j v =
    L.strength i j s * L.profile i j v +
      C i j * ↑(if s ∈ Set.Ico s₀ (s₀ + T) then p (s - s₀) else 0) * ↑(h v)
```

Hypotheses:

- `H : L.Apart C`

### `PhyslibColdAtoms.Scattering.Lasers.Apart.switched`

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.Apart.switched.{u_1, u_2} {ι : Type u_1} {S : Type u_2}
  {L : PhyslibColdAtoms.Scattering.Lasers ι S} {C : ι → ι → ℂ} {p : ℝ → ℝ} {s₀ T : ℝ} {h : S → ℝ}
  (hL : PhyslibColdAtoms.Scattering.Lasers.Switched fun s i j => L.strength i j s)
  (cp : Continuous p) :
  PhyslibColdAtoms.Scattering.Lasers.Switched fun s i j => (L.withFar C p s₀ T h).strength i j s
```

Hypotheses:

- `hL : PhyslibColdAtoms.Scattering.Lasers.Switched fun s i j => L.strength i j s`
- `cp : Continuous p`

### `PhyslibColdAtoms.Scattering.uniform_withFar`

The profiles are uniformly continuous when those of `L` and `h` are.

```lean
theorem PhyslibColdAtoms.Scattering.uniform_withFar.{u_1, u_2} {ι : Type u_1} {S : Type u_2}
  {L : PhyslibColdAtoms.Scattering.Lasers ι S} {C : ι → ι → ℂ} {h : S → ℝ} [UniformSpace S]
  (p : ℝ → ℝ) (s₀ T : ℝ) (hL : ∀ (i j : ι), UniformContinuous (L.profile i j))
  (uh : UniformContinuous h) (i j : ι) : UniformContinuous ((L.withFar C p s₀ T h).profile i j)
```

Hypotheses:

- `hL : ∀ (i j : ι), UniformContinuous (L.profile i j)`
- `uh : UniformContinuous h`

### `PhyslibColdAtoms.Scattering.Lasers.Apart.oneAtom`

**These are proper lasers.**

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.Apart.oneAtom.{u_1, u_2} {ι : Type u_1} {S : Type u_2}
  {L : PhyslibColdAtoms.Scattering.Lasers ι S} {C : ι → ι → ℂ} {p : ℝ → ℝ} {s₀ T : ℝ} {h : S → ℝ}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S]
  [BorelSpace S] [Fintype ι] (H : L.Apart C) {A B : ℝ} (hL : L.OneAtom A B) (cp : Continuous p)
  (ch : Continuous h) (hh : ∀ (v : S), |h v| ≤ B) : ∃ A', (L.withFar C p s₀ T h).OneAtom A' B
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `H : L.Apart C`
- `hL : L.OneAtom A B`
- `cp : Continuous p`
- `ch : Continuous h`
- `hh : ∀ (v : S), |h v| ≤ B`

### `PhyslibColdAtoms.Scattering.norm_sub_le_of_turnRate`

Two atoms in the same lasers don't come apart.

```lean
theorem PhyslibColdAtoms.Scattering.norm_sub_le_of_turnRate.{u_1, u_2} {ι : Type u_1} {S : Type u_2}
  {L : PhyslibColdAtoms.Scattering.Lasers ι S} [Fintype ι] [DecidableEq ι] (hH : L.Hermitian)
  {u : S → S} {κ : S} {a b : ℝ} (hab : a ≤ b) {f g : ℝ → EuclideanSpace ℂ ι}
  (cf : ContinuousOn f (Set.Icc a b)) (cg : ContinuousOn g (Set.Icc a b))
  (df : ∀ s ∈ Set.Ico a b, HasDerivWithinAt f (L.turnRate u s κ (f s)) (Set.Ici s) s)
  (dg : ∀ s ∈ Set.Ico a b, HasDerivWithinAt g (L.turnRate u s κ (g s)) (Set.Ici s) s) :
  ‖f b - g b‖ ≤ ‖f a - g a‖
```

Hypotheses:

- `hH : L.Hermitian`
- `hab : a ≤ b`
- `cf : ContinuousOn f (Set.Icc a b)`
- `cg : ContinuousOn g (Set.Icc a b)`
- `df : ∀ s ∈ Set.Ico a b, HasDerivWithinAt f (L.turnRate u s κ (f s)) (Set.Ici s) s`
- `dg : ∀ s ∈ Set.Ico a b, HasDerivWithinAt g (L.turnRate u s κ (g s)) (Set.Ici s) s`

### `PhyslibColdAtoms.Scattering.Lasers.Turns.withFar_close`

**An atom at a known place ends almost as without the further couplings.** `w₀` bounds the sum of the couplings of each state, `b` and `b'` the couplings and their slopes in the pulse, `G` the differences of the energies of the states that they join, and `a` how fast the lasers `L` change the state
during the pulse.

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.Turns.withFar_close.{u_1, u_2} {ι : Type u_1} {S : Type u_2}
  {L : PhyslibColdAtoms.Scattering.Lasers ι S} {C : ι → ι → ℂ} {p : ℝ → ℝ} {s₀ T : ℝ} {h : S → ℝ}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S]
  [BorelSpace S] [Fintype ι] [DecidableEq ι] (H : L.Apart C) {A B : ℝ} (hL : L.OneAtom A B)
  {p' : ℝ → ℝ} (dp : ∀ (s : ℝ), HasDerivAt p (p' s) s) (ch : Continuous h)
  (hh : ∀ (v : S), |h v| ≤ B) {u : S → S} (mu : Measurable u) {σ₀ σ₁ : ℝ} (T0 : 0 ≤ T)
  (h0 : σ₀ ≤ s₀) (h1 : s₀ + T ≤ σ₁) {D₁ : Set S} {w₀ a b b' G : ℝ} (w0 : 0 ≤ w₀)
  (row : ∀ (i : ι), ∑ j, ‖C i j‖ ≤ w₀) (a0 : 0 ≤ a) (hG : 0 < G)
  (field : ∀ s ∈ Set.Icc 0 T, ∀ κ ∈ D₁, w₀ * (|p s| * |h (u κ)|) ≤ b)
  (slope : ∀ s ∈ Set.Icc 0 T, ∀ κ ∈ D₁, w₀ * (|p' s| * |h (u κ)|) ≤ b')
  (gap : ∀ κ ∈ D₁, ∀ (i j : ι), C i j ≠ 0 → G ≤ |L.energy i κ - L.energy j κ|)
  (rate :
    ∀ s ∈ Set.Ico s₀ (s₀ + T), ∀ κ ∈ D₁, ∀ (x : EuclideanSpace ℂ ι), ‖L.turnRate u s κ x‖ ≤ a * ‖x‖)
  {W : ℝ → S → Matrix ι ι ℂ} (hW : L.Turns u σ₀ σ₁ W) (W0 : ∀ (κ : S), W σ₀ κ = 1) :
  ∃ W',
    (L.withFar C p s₀ T h).Turns u σ₀ σ₁ W' ∧
      (∀ (κ : S), W' σ₀ κ = 1) ∧
        ∀ κ ∈ D₁,
          ∀ (i : ι),
            ‖PhyslibColdAtoms.Scattering.Lasers.amplitudes W' κ i σ₁ -
                  PhyslibColdAtoms.Scattering.Lasers.amplitudes W κ i σ₁‖ ≤
              PhyslibColdAtoms.Scattering.farOff a b b' G T
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `H : L.Apart C`
- `hL : L.OneAtom A B`
- `dp : ∀ (s : ℝ), HasDerivAt p (p' s) s`
- `ch : Continuous h`
- `hh : ∀ (v : S), |h v| ≤ B`
- `mu : Measurable u`
- `T0 : 0 ≤ T`
- `h0 : σ₀ ≤ s₀`
- `h1 : s₀ + T ≤ σ₁`
- `w0 : 0 ≤ w₀`
- `row : ∀ (i : ι), ∑ j, ‖C i j‖ ≤ w₀`
- `a0 : 0 ≤ a`
- `hG : 0 < G`
- `field : ∀ s ∈ Set.Icc 0 T, ∀ κ ∈ D₁, w₀ * (|p s| * |h (u κ)|) ≤ b`
- `slope : ∀ s ∈ Set.Icc 0 T, ∀ κ ∈ D₁, w₀ * (|p' s| * |h (u κ)|) ≤ b'`
- `gap : ∀ κ ∈ D₁, ∀ (i j : ι), C i j ≠ 0 → G ≤ |L.energy i κ - L.energy j κ|`
- `rate : ∀ s ∈ Set.Ico s₀ (s₀ + T), ∀ κ ∈ D₁, ∀ (x : EuclideanSpace ℂ ι), ‖L.turnRate u s κ x‖ ≤ a * ‖x‖`
- `hW : L.Turns u σ₀ σ₁ W`
- `W0 : ∀ (κ : S), W σ₀ κ = 1`

### `PhyslibColdAtoms.Scattering.NearIdeal.withFar`

**Lasers that are near ideal stay near ideal** with couplings between states with very different energies.

```lean
theorem PhyslibColdAtoms.Scattering.NearIdeal.withFar {p : ℝ → ℝ} {s₀ T : ℝ} {ρ : Type} [Fintype ρ]
  [DecidableEq ρ]
  {L : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ) PhyslibColdAtoms.Scattering.Space3}
  {C : Fin 2 ⊕ ρ → Fin 2 ⊕ ρ → ℂ} {h : PhyslibColdAtoms.Scattering.Space3 → ℝ} (H : L.Apart C)
  {A B : ℝ} (hL : L.OneAtom A B) {p' : ℝ → ℝ} (dp : ∀ (s : ℝ), HasDerivAt p (p' s) s)
  (ch : Continuous h) (hh : ∀ (v : PhyslibColdAtoms.Scattering.Space3), |h v| ≤ B)
  {u : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3} (mu : Measurable u)
  {σ₀ σ₁ : ℝ} (T0 : 0 ≤ T) (h0 : σ₀ ≤ s₀) (h1 : s₀ + T ≤ σ₁)
  {D₁ : Set PhyslibColdAtoms.Scattering.Space3} {w₀ a b b' G : ℝ} (w0 : 0 ≤ w₀)
  (row : ∀ (i : Fin 2 ⊕ ρ), ∑ j, ‖C i j‖ ≤ w₀) (a0 : 0 ≤ a) (hG : 0 < G)
  (field : ∀ s ∈ Set.Icc 0 T, ∀ κ ∈ D₁, w₀ * (|p s| * |h (u κ)|) ≤ b)
  (slope : ∀ s ∈ Set.Icc 0 T, ∀ κ ∈ D₁, w₀ * (|p' s| * |h (u κ)|) ≤ b')
  (gap : ∀ κ ∈ D₁, ∀ (i j : Fin 2 ⊕ ρ), C i j ≠ 0 → G ≤ |L.energy i κ - L.energy j κ|)
  (rate :
    ∀ s ∈ Set.Ico s₀ (s₀ + T),
      ∀ κ ∈ D₁, ∀ (x : EuclideanSpace ℂ (Fin 2 ⊕ ρ)), ‖L.turnRate u s κ x‖ ≤ a * ‖x‖)
  {M : ℝ → PhyslibColdAtoms.Scattering.Space3 → Matrix (Fin 2) (Fin 2) ℂ} {i : Fin 2} {γ : ℂ}
  {z : ℝ} (near : PhyslibColdAtoms.Scattering.NearIdeal L M u σ₀ σ₁ D₁ i γ z) :
  PhyslibColdAtoms.Scattering.NearIdeal (L.withFar C p s₀ T h) M u σ₀ σ₁ D₁ i γ
    (z + PhyslibColdAtoms.Scattering.farOff a b b' G T)
```

Hypotheses:

- `H : L.Apart C`
- `hL : L.OneAtom A B`
- `dp : ∀ (s : ℝ), HasDerivAt p (p' s) s`
- `ch : Continuous h`
- `hh : ∀ (v : PhyslibColdAtoms.Scattering.Space3), |h v| ≤ B`
- `mu : Measurable u`
- `T0 : 0 ≤ T`
- `h0 : σ₀ ≤ s₀`
- `h1 : s₀ + T ≤ σ₁`
- `w0 : 0 ≤ w₀`
- `row : ∀ (i : Fin 2 ⊕ ρ), ∑ j, ‖C i j‖ ≤ w₀`
- `a0 : 0 ≤ a`
- `hG : 0 < G`
- `field : ∀ s ∈ Set.Icc 0 T, ∀ κ ∈ D₁, w₀ * (|p s| * |h (u κ)|) ≤ b`
- `slope : ∀ s ∈ Set.Icc 0 T, ∀ κ ∈ D₁, w₀ * (|p' s| * |h (u κ)|) ≤ b'`
- `gap : ∀ κ ∈ D₁, ∀ (i j : Fin 2 ⊕ ρ), C i j ≠ 0 → G ≤ |L.energy i κ - L.energy j κ|`
- `rate : ∀ s ∈ Set.Ico s₀ (s₀ + T), ∀ κ ∈ D₁, ∀ (x : EuclideanSpace ℂ (Fin 2 ⊕ ρ)), ‖L.turnRate u s κ x‖ ≤ a * ‖x‖`
- `near : PhyslibColdAtoms.Scattering.NearIdeal L M u σ₀ σ₁ D₁ i γ z`
