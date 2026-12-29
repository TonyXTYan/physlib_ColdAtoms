# Pairs in other states that the detectors count as well

Module `PhyslibColdAtoms.Scattering.OtherStates`, source [`PhyslibColdAtoms/Scattering/OtherStates.lean`](../../../PhyslibColdAtoms/Scattering/OtherStates.lean).

## Overview

A detector sees the momentum of an atom and not whether the atom has emitted a photon, is still excited or sits on another rung of the momentum ladder. Some of these atoms may have the momentum of a selected one. This file shows that `S`
stays near `2√2` whatever outcomes the detectors give to pairs in other states, because lasers that are near ideal leave only a few of them.

## Key results

* `otherPairs` : the pairs with an atom outside the two states of its pulse.
* `AtomLasers.eventually_others_le` : they are a part of the order `z²`.
* `LongTail.lasers_square_chsh_all` : **`S > 2√2 - δ` with these pairs counted in any way.**

## Hypotheses

Those of `SquareBell`.

## A. More counts

### `PhyslibColdAtoms.Scattering.abs_corr_add_le`

**Further counts change a correlation by at most twice their share.**

```lean
theorem PhyslibColdAtoms.Scattering.abs_corr_add_le {N e : Fin 2 → Fin 2 → ℝ} {y : ℝ}
  (hN : ∀ (i j : Fin 2), 0 ≤ N i j) (he : ∀ (i j : Fin 2), 0 ≤ e i j)
  (pos : 0 < PhyslibColdAtoms.Scattering.total N)
  (h : PhyslibColdAtoms.Scattering.total e ≤ y * PhyslibColdAtoms.Scattering.total N) :
  |((PhyslibQuantumMechanics.Bell.corr fun i j => N i j + e i j) /
          PhyslibColdAtoms.Scattering.total fun i j => N i j + e i j) -
        PhyslibQuantumMechanics.Bell.corr N / PhyslibColdAtoms.Scattering.total N| ≤
    2 * y
```

Hypotheses:

- `hN : ∀ (i j : Fin 2), 0 ≤ N i j`
- `he : ∀ (i j : Fin 2), 0 ≤ e i j`
- `pos : 0 < PhyslibColdAtoms.Scattering.total N`
- `h : PhyslibColdAtoms.Scattering.total e ≤ y * PhyslibColdAtoms.Scattering.total N`

### `PhyslibColdAtoms.Scattering.otherPairs`

**The pairs with an atom in another state** than the two of its pulse, with any momenta.

```lean
def PhyslibColdAtoms.Scattering.otherPairs {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  (x :
    (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))) :
  ℝ
```

Definition:

```lean
noncomputable def otherPairs (x : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)) : ℝ := sizeOf₂ x ^ 2 - ∑ i, ‖x (rung₂ i)‖ ^ 2
```

## B. Few pairs are in other states

### `PhyslibColdAtoms.Scattering.AtomLasers.eventually_others_le`

**Lasers that are near ideal leave few pairs in other states.**

```lean
theorem PhyslibColdAtoms.Scattering.AtomLasers.eventually_others_le {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  [DecidableEq ρ₁] [DecidableEq ρ₂] {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {C₁ C₂ : Type}
  {B B₁ B₂ : ℝ} {k₁ : PhyslibColdAtoms.Scattering.AtomLasers A₁ ρ₁ C₁ B₁}
  {k₂ : PhyslibColdAtoms.Scattering.AtomLasers A₂ ρ₂ C₂ B₂}
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  {σ ρ₀ ρ' z : ℝ} (N : k₁.Near k₂ D σ ρ₀ ρ' z) (z0 : 0 ≤ z)
  (I : PhyslibColdAtoms.Scattering.InTime A₁ A₂ B σ ρ₀ ρ') {t : ℕ → ℝ}
  (ht : Filter.Tendsto t Filter.atTop Filter.atTop) {φ₁ φ₂ : ℝ} (mD : MeasurableSet D)
  {f :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (hf :
    ∀ (i : Fin 2 × Fin 2),
      ∀ᵐ (κ :
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3),
        κ ∉ D → ↑↑(f i) κ = 0)
  (f0 : 0 < PhyslibColdAtoms.Scattering.sizeOf₂ f) {«δ» : ℝ} (δ0 : 0 < «δ») (δ1 : «δ» ≤ 1 / 5)
  (off : z ^ 2 ≤ «δ» / 60)
  {ψ :
    ℕ →
      Fin 2 × Fin 2 →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (hψ :
    Filter.Tendsto (fun n => ‖ψ n - PhyslibColdAtoms.Scattering.freeStart A₁ A₂ (t n) f‖)
      Filter.atTop (nhds 0)) :
  ∀ᶠ (n : ℕ) in Filter.atTop,
    ∀ {c₁ : C₁} {c₂ : C₂}
      {a b :
        ℝ →
          (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
            ↥(PhyslibColdAtoms.Scattering.Packet
                (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                  PhyslibColdAtoms.Scattering.Space3))},
      k₁.Flight k₂ c₁ c₂ (t n) σ ρ₀ ρ' φ₁ φ₂ a b →
        a 0 = PhyslibColdAtoms.Scattering.extend (ψ n) →
          9 / 10 * PhyslibColdAtoms.Scattering.sizeOf₂ f ^ 2 ≤
              ∑ i,
                PhyslibColdAtoms.Scattering.countIn D (b ρ' (PhyslibColdAtoms.Scattering.rung₂ i)) ∧
            PhyslibColdAtoms.Scattering.otherPairs (b ρ') ≤
              «δ» / 48 *
                ∑ i,
                  PhyslibColdAtoms.Scattering.countIn D (b ρ' (PhyslibColdAtoms.Scattering.rung₂ i))
```

Hypotheses:

- `N : k₁.Near k₂ D σ ρ₀ ρ' z`
- `z0 : 0 ≤ z`
- `I : PhyslibColdAtoms.Scattering.InTime A₁ A₂ B σ ρ₀ ρ'`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `mD : MeasurableSet D`
- `hf : ∀ (i : Fin 2 × Fin 2), ∀ᵐ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), κ ∉ D → ↑↑(f i) κ = 0`
- `f0 : 0 < PhyslibColdAtoms.Scattering.sizeOf₂ f`
- `δ0 : 0 < «δ»`
- `δ1 : «δ» ≤ 1 / 5`
- `off : z ^ 2 ≤ «δ» / 60`
- `hψ : Filter.Tendsto (fun n => ‖ψ n - PhyslibColdAtoms.Scattering.freeStart A₁ A₂ (t n) f‖) Filter.atTop (nhds 0)`

## C. `S` with these pairs

### `PhyslibColdAtoms.Scattering.LongTail.lasers_square_chsh_all`

**`S` of a colliding pair with lasers that are near ideal, when the detectors also count pairs in other states.** `e` are the counts that these pairs add to the four outcomes, in whatever way. When all flights of the two states alone end
with almost `S = 2√2` (`two`), the real lasers give `S > 2√2 - δ`, if they change the amplitudes by at most the part `z` and its square is at most `δ/60`.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.lasers_square_chsh_all {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  [DecidableEq ρ₁] [DecidableEq ρ₂] {L : PhyslibColdAtoms.Scattering.LongTail} {D R : ℝ}
  (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (M : PhyslibColdAtoms.Scattering.TwoMasses)
  {F : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hF : Continuous F) (hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume)
  {G : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G)
  (B : PhyslibColdAtoms.Scattering.BraggBeams) {C B₁ B₂ z : ℝ}
  (P₀ : PhyslibColdAtoms.Scattering.Space3) {p p' : PhyslibColdAtoms.Scattering.Space3}
  (hp : p ≠ p') {T₁ T₂ σ ρ₀ ρ' : ℝ} {C₁ C₂ : Type}
  {k₁ : PhyslibColdAtoms.Scattering.AtomLasers (B.flying₁ M P₀ p p' T₁) ρ₁ C₁ B₁}
  {k₂ : PhyslibColdAtoms.Scattering.AtomLasers (B.flying₂ M P₀ p p' T₂) ρ₂ C₂ B₂} (z0 : 0 ≤ z)
  (hC :
    ∀ (κ : PhyslibColdAtoms.Scattering.Space3),
      (B.flying₁ M P₀ p p' T₁).mirrorBeam.strength κ ≤ C ∧
        (B.flying₁ M P₀ p p' T₁).splitBeam.strength κ ≤ C ∧
          (B.flying₂ M P₀ p p' T₂).mirrorBeam.strength κ ≤ C ∧
            (B.flying₂ M P₀ p p' T₂).splitBeam.strength κ ≤ C)
  {«δ» : ℝ} (hδ : 0 < «δ») (hδ' : «δ» ≤ 1 / 5) (off : z ^ 2 ≤ «δ» / 60)
  (g₁ : B.lasers.mirror₁.duration ≤ σ) (g₂ : B.lasers.mirror₂.duration ≤ σ)
  (j₁ : ρ₀ ≤ B.lasers.mirror₁.duration + T₁) (j₂ : ρ₀ ≤ B.lasers.mirror₂.duration + T₂)
  (g₃ : B.lasers.mirror₁.duration + T₁ + B.lasers.split₁.duration ≤ ρ')
  (g₄ : B.lasers.mirror₂.duration + T₂ + B.lasers.split₂.duration ≤ ρ') {w η : ℝ}
  (N :
    k₁.Near k₂
      (PhyslibColdAtoms.Scattering.bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) σ ρ₀ ρ'
      z)
  (held :
    0 <
      ∫ (P : PhyslibColdAtoms.Scattering.Space3) in Metric.ball P₀ w,
        PhyslibColdAtoms.Scattering.selWeight p p' (Metric.ball 0 η)
          ↑↑((PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) (F P)))
  {t : ℕ → ℝ} (ht : Filter.Tendsto t Filter.atTop Filter.atTop)
  {Φ : ℕ → PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hΦ :
    ∀ (n : ℕ),
      PhyslibColdAtoms.Scattering.IsWaveOfPair M (t n)
        (fun P => ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD ⋯ (t n)) (F P))) (Φ n))
  {a₀ a₁ b₀ b₁ : ℝ}
  (two :
    ∀
      {a b :
        ℝ →
          ℝ →
            ℕ →
              ℝ →
                Fin 2 × Fin 2 →
                  ↥(PhyslibColdAtoms.Scattering.Packet
                      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                        PhyslibColdAtoms.Scattering.Space3))},
      (∀ (φ₁ φ₂ : ℝ) (m : ℕ),
          PhyslibColdAtoms.Scattering.PairFlight (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂)
            (t m) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ m) (b φ₁ φ₂ m)) →
        (∀ (φ₁ φ₂ : ℝ) (m : ℕ) (i : Fin 2 × Fin 2),
            ↑↑(a φ₁ φ₂ m 0 i) =ᵐ[MeasureTheory.volume] fun κ =>
              PhyslibQuantumMechanics.Bragg.ph
                  (t m *
                    (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 +
                      ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) *
                PhyslibColdAtoms.Scattering.nearSelected p p'
                  (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) (Φ m) i κ) →
          ∀ᶠ (m : ℕ) in Filter.atTop,
            2 * √2 - «δ» / 6000 <
              PhyslibColdAtoms.Scattering.countCHSH
                (fun φ₁ φ₂ i j =>
                  PhyslibColdAtoms.Scattering.countIn
                    (PhyslibColdAtoms.Scattering.bothIn
                      (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)))
                    (b φ₁ φ₂ m ρ' (i, j)))
                a₀ a₁ b₀ b₁)
  {c₁ : C₁} {c₂ : C₂}
  {a b :
    ℝ →
      ℝ →
        ℕ →
          ℝ →
            (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
              ↥(PhyslibColdAtoms.Scattering.Packet
                  (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                    PhyslibColdAtoms.Scattering.Space3))}
  (fly : ∀ (φ₁ φ₂ : ℝ) (m : ℕ), k₁.Flight k₂ c₁ c₂ (t m) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ m) (b φ₁ φ₂ m))
  (start :
    ∀ (φ₁ φ₂ : ℝ) (m : ℕ) (i : Fin 2 × Fin 2),
      ↑↑(a φ₁ φ₂ m 0 (PhyslibColdAtoms.Scattering.rung₂ i)) =ᵐ[MeasureTheory.volume] fun κ =>
        PhyslibQuantumMechanics.Bragg.ph
            (t m *
              (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) *
          PhyslibColdAtoms.Scattering.nearSelected p p'
            (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) (Φ m) i κ)
  (empty :
    ∀ (φ₁ φ₂ : ℝ) (m : ℕ) (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)),
      (∀ (i : Fin 2 × Fin 2), j ≠ PhyslibColdAtoms.Scattering.rung₂ i) → a φ₁ φ₂ m 0 j = 0) :
  ∀ᶠ (m : ℕ) in Filter.atTop,
    ∀ (e : ℝ → ℝ → Fin 2 → Fin 2 → ℝ),
      (∀ (φ₁ φ₂ : ℝ) (i j : Fin 2), 0 ≤ e φ₁ φ₂ i j) →
        (∀ (φ₁ φ₂ : ℝ),
            PhyslibColdAtoms.Scattering.total (e φ₁ φ₂) ≤
              PhyslibColdAtoms.Scattering.otherPairs (b φ₁ φ₂ m ρ')) →
          2 * √2 - «δ» <
            PhyslibColdAtoms.Scattering.countCHSH
              (fun φ₁ φ₂ i j =>
                PhyslibColdAtoms.Scattering.countIn
                    (PhyslibColdAtoms.Scattering.bothIn
                      (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)))
                    (b φ₁ φ₂ m ρ' (PhyslibColdAtoms.Scattering.rung₂ (i, j))) +
                  e φ₁ φ₂ i j)
              a₀ a₁ b₀ b₁
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hF : Continuous F`
- `hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume`
- `hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G`
- `hp : p ≠ p'`
- `z0 : 0 ≤ z`
- `hC : ∀ (κ : PhyslibColdAtoms.Scattering.Space3), (B.flying₁ M P₀ p p' T₁).mirrorBeam.strength κ ≤ C ∧ (B.flying₁ M P₀ p p' T₁).splitBeam.strength κ ≤ C ∧ (B.flying₂ M P₀ p p' T₂).mirrorBeam.strength κ ≤ C ∧ (B.flying₂ M P₀ p p' T₂).splitBeam.strength κ ≤ C`
- `hδ : 0 < «δ»`
- `hδ' : «δ» ≤ 1 / 5`
- `off : z ^ 2 ≤ «δ» / 60`
- `g₁ : B.lasers.mirror₁.duration ≤ σ`
- `g₂ : B.lasers.mirror₂.duration ≤ σ`
- `j₁ : ρ₀ ≤ B.lasers.mirror₁.duration + T₁`
- `j₂ : ρ₀ ≤ B.lasers.mirror₂.duration + T₂`
- `g₃ : B.lasers.mirror₁.duration + T₁ + B.lasers.split₁.duration ≤ ρ'`
- `g₄ : B.lasers.mirror₂.duration + T₂ + B.lasers.split₂.duration ≤ ρ'`
- `N : k₁.Near k₂ (PhyslibColdAtoms.Scattering.bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) σ ρ₀ ρ' z`
- `held : 0 < ∫ (P : PhyslibColdAtoms.Scattering.Space3) in Metric.ball P₀ w, PhyslibColdAtoms.Scattering.selWeight p p' (Metric.ball 0 η) ↑↑((PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) (F P))`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `hΦ : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.IsWaveOfPair M (t n) (fun P => ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD ⋯ (t n)) (F P))) (Φ n)`
- `two : ∀ {a b : ℝ → ℝ → ℕ → ℝ → Fin 2 × Fin 2 → ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3))}, (∀ (φ₁ φ₂ : ℝ) (m : ℕ), PhyslibColdAtoms.Scattering.PairFlight (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) (t m) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ m) (b φ₁ φ₂ m)) → (∀ (φ₁ φ₂ : ℝ) (m : ℕ) (i : Fin 2 × Fin 2), ↑↑(a φ₁ φ₂ m 0 i) =ᵐ[MeasureTheory.volume] fun κ => PhyslibQuantumMechanics.Bragg.ph (t m * (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) * PhyslibColdAtoms.Scattering.nearSelected p p' (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) (Φ m) i κ) → ∀ᶠ (m : ℕ) in Filter.atTop, 2 * √2 - «δ» / 6000 < PhyslibColdAtoms.Scattering.countCHSH (fun φ₁ φ₂ i j => PhyslibColdAtoms.Scattering.countIn (PhyslibColdAtoms.Scattering.bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) (b φ₁ φ₂ m ρ' (i, j))) a₀ a₁ b₀ b₁`
- `fly : ∀ (φ₁ φ₂ : ℝ) (m : ℕ), k₁.Flight k₂ c₁ c₂ (t m) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ m) (b φ₁ φ₂ m)`
- `start : ∀ (φ₁ φ₂ : ℝ) (m : ℕ) (i : Fin 2 × Fin 2), ↑↑(a φ₁ φ₂ m 0 (PhyslibColdAtoms.Scattering.rung₂ i)) =ᵐ[MeasureTheory.volume] fun κ => PhyslibQuantumMechanics.Bragg.ph (t m * (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) * PhyslibColdAtoms.Scattering.nearSelected p p' (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) (Φ m) i κ`
- `empty : ∀ (φ₁ φ₂ : ℝ) (m : ℕ) (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), (∀ (i : Fin 2 × Fin 2), j ≠ PhyslibColdAtoms.Scattering.rung₂ i) → a φ₁ φ₂ m 0 j = 0`
