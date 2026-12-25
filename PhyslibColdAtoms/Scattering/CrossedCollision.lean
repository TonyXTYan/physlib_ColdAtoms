/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.CrossedPairs
import PhyslibColdAtoms.Scattering.LaserBeams

/-!
# The Bell test on a collision with every pair that the detectors see

## Overview

The first atom is found near `p` or `p'`, the second near `-p` or `-p'`. All four combinations count. For a crossed one the total momentum
is off by the momentum `q = p' - p` of the laser, and the relative momentum lies between `p` and `p'`, inside the sphere. The total
momentum is found in a window `W`.

## Key results

* `atomWave`, `atomWave_eq` : the wave of a pair in the momenta of the two atoms.
* `windowCHSH` : `S` from the four outcomes, for all pairs with a total momentum in `W`, with splitting pulses that may come late. The lasers are any
  `PulseSequence`, so each path of an atom may see the strength of the beams where it is.
* `windowTotal_eq`, `driftCHSH_gt` : the lasers don't change the number of pairs, so **lasers that drift from trial to trial give the mean of `S`**.
* `label_four_ge` : from one momentum of the atoms to all of them.
* `LongTail.window_chsh_ge` : the bound at each time after the collision.
* `LongTail.eventually_window_chsh` : **the bound long after the collision**.

## Hypotheses

The pulses of `LaserBeams` and one pair in each trial. The time of flight after the mirror pulse differs from the one before it by a fixed `T₁` for the
first atom and `T₂` for the second. A laser couples each momentum of an atom to one other momentum. An atom outside all the selected momenta gives no click, and the pair is not counted.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Bragg
open scoped Topology ENNReal ComplexConjugate

/-! ## A. Sums over the label and the offset -/

section Mean

variable {Λ X : Type*} [MeasurableSpace Λ] [MeasurableSpace X] {ρ : Measure Λ} {ν : Measure X}

/-- The sum of `f P x` over the label `P` and the offset `x` is finite. -/
structure HasSum₂ (ρ : Measure Λ) (ν : Measure X) (f : Λ → X → ℝ) : Prop where
  slice : ∀ P, Integrable (f P) ν
  all : Integrable (fun P => ∫ x, f P x ∂ν) ρ

/-- The sum of `f P x` over the label `P` and the offset `x`. -/
noncomputable def sum₂ (ρ : Measure Λ) (ν : Measure X) (f : Λ → X → ℝ) : ℝ := ∫ P, ∫ x, f P x ∂ν ∂ρ

variable {f g : Λ → X → ℝ}

lemma HasSum₂.sum {ι : Type*} (s : Finset ι) {F : ι → Λ → X → ℝ} (h : ∀ i, HasSum₂ ρ ν (F i)) : HasSum₂ ρ ν fun P x => ∑ i ∈ s, F i P x := by
  refine ⟨fun P => integrable_finsetSum _ fun i _ => (h i).slice P, ?_⟩
  simp only [fun P => integral_finsetSum s fun i _ => (h i).slice P]
  exact integrable_finsetSum _ fun i _ => (h i).all

lemma HasSum₂.add (hf : HasSum₂ ρ ν f) (hg : HasSum₂ ρ ν g) : HasSum₂ ρ ν (fun P x => f P x + g P x) ∧
    sum₂ ρ ν (fun P x => f P x + g P x) = sum₂ ρ ν f + sum₂ ρ ν g := by
  have e : ∀ P, ∫ x, (f P x + g P x) ∂ν = (∫ x, f P x ∂ν) + ∫ x, g P x ∂ν := fun P => integral_add (hf.slice P) (hg.slice P)
  exact ⟨⟨fun P => (hf.slice P).add (hg.slice P), by simp only [e]; exact hf.all.add hg.all⟩, by
    rw [sum₂, sum₂, sum₂, ← integral_add hf.all hg.all]; simp only [e]⟩

lemma HasSum₂.const_mul (hf : HasSum₂ ρ ν f) (c : ℝ) : HasSum₂ ρ ν (fun P x => c * f P x) ∧
    sum₂ ρ ν (fun P x => c * f P x) = c * sum₂ ρ ν f := by
  exact ⟨⟨fun P => (hf.slice P).const_mul c, by simp only [integral_const_mul]; exact hf.all.const_mul c⟩, by
    rw [sum₂, sum₂, ← integral_const_mul]; simp only [integral_const_mul]⟩

lemma sum₂_mono (hf : HasSum₂ ρ ν f) (hg : HasSum₂ ρ ν g) (h : ∀ᵐ P ∂ρ, ∀ᵐ x ∂ν, f P x ≤ g P x) : sum₂ ρ ν f ≤ sum₂ ρ ν g :=
  integral_mono_ae hf.all hg.all (h.mono fun P hP => integral_mono_ae (hf.slice P) (hg.slice P) hP)

/-- The numbers of `label_four_ge`: crossed pairs also dilute the others. -/
lemma dilute {T A D E Q C : ℝ} (hD : 0 < D) (hE : 0 ≤ E) (hQ : 0 ≤ Q) (hC : 0 ≤ C) {r : ℝ} (hr : 0 ≤ r) (hA : A ≤ r)
    (h : A * D - Q - C * E ≤ T) : A - Q / D - (C + r) * (E / D) ≤ T / (D + E) := by
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ h
  have e : (A - Q / D - (C + r) * (E / D)) * (D + E) = A * D + A * E - (Q + (C + r) * E) * (1 + E / D) := by field_simp; ring
  rw [e]
  have h1 := mul_le_mul_of_nonneg_right hA hE
  have h2 : 0 ≤ (Q + (C + r) * E) * (E / D) := by positivity
  linarith

/-- **From one momentum to all of them**, with crossed pairs. `N` counts the Bell pairs, `N'` the crossed ones, `c` is the correlation
of one momentum, and `Q` the price of the pulses. -/
theorem label_four_ge {c : ℝ → ℝ → Λ → X → ℝ} {N N' Q : Λ → X → ℝ} (hc : ∀ φ φ', HasSum₂ ρ ν (c φ φ')) (hg : HasSum₂ ρ ν g)
    (hN : HasSum₂ ρ ν N) (hN' : HasSum₂ ρ ν N') (hQ : HasSum₂ ρ ν Q) {C κ a₀ a₁ b₀ b₁ : ℝ} (hC : 0 ≤ C)
    (point : ∀ᵐ P ∂ρ, ∀ᵐ x ∂ν, 2 * Real.sqrt 2 * ((1 + κ) * g P x - κ * N P x) - Q P x - C * N' P x ≤
      bellS (fun φ φ' => c φ φ' P x) a₀ a₁ b₀ b₁)
    (h0 : 0 < sum₂ ρ ν N) (h0' : 0 ≤ sum₂ ρ ν N') (hQ0 : 0 ≤ sum₂ ρ ν Q) (hle : (1 + κ) * (sum₂ ρ ν g / sum₂ ρ ν N) - κ ≤ 1) :
    2 * Real.sqrt 2 * ((1 + κ) * (sum₂ ρ ν g / sum₂ ρ ν N) - κ) - sum₂ ρ ν Q / sum₂ ρ ν N -
        (C + 2 * Real.sqrt 2) * (sum₂ ρ ν N' / sum₂ ρ ν N) ≤
      bellS (fun φ φ' => sum₂ ρ ν (c φ φ') / (sum₂ ρ ν N + sum₂ ρ ν N')) a₀ a₁ b₀ b₁ := by
  obtain ⟨l1, e1⟩ := hg.const_mul (2 * Real.sqrt 2 * (1 + κ))
  obtain ⟨l2, e2⟩ := hN.const_mul (-(2 * Real.sqrt 2 * κ))
  obtain ⟨l3, e3⟩ := hQ.const_mul (-1)
  obtain ⟨l4, e4⟩ := hN'.const_mul (-C)
  obtain ⟨l5, e5⟩ := l1.add l2
  obtain ⟨l6, e6⟩ := l5.add l3
  obtain ⟨l7, e7⟩ := l6.add l4
  obtain ⟨r1, d1⟩ := (hc a₀ b₀).add (hc a₀ b₁)
  obtain ⟨r2, d2⟩ := r1.add (hc a₁ b₀)
  obtain ⟨r3, d3⟩ := (hc a₁ b₁).const_mul (-1)
  obtain ⟨r4, d4⟩ := r2.add r3
  have key := sum₂_mono l7 r4 <| point.mono fun P hP => by
    filter_upwards [hP] with x hx
    simp only [bellS] at hx
    linarith
  rw [e7, e6, e5, e4, e3, e2, e1, d4, d3, d2, d1] at key
  simp only [bellS]
  rw [← add_div, ← add_div, ← sub_div]
  refine dilute h0 h0' hQ0 hC (by positivity) (mul_le_of_le_one_right (by positivity) hle) ?_
  refine le_trans (le_of_eq ?_) (key.trans (le_of_eq (by ring)))
  field_simp
  ring

end Mean

/-- Sums of families that are continuous in the mean square are so too. -/
lemma tendsto_add_sq {Λ X : Type*} [TopologicalSpace Λ] [MeasurableSpace X] {ν : Measure X} {f g : Λ → X → ℂ}
    (hf : ∀ P, MemLp (f P) 2 ν) (hg : ∀ P, MemLp (g P) 2 ν) (tf : ∀ P₀, Tendsto (fun P => ∫ x, ‖f P x - f P₀ x‖ ^ 2 ∂ν) (𝓝 P₀) (𝓝 0))
    (tg : ∀ P₀, Tendsto (fun P => ∫ x, ‖g P x - g P₀ x‖ ^ 2 ∂ν) (𝓝 P₀) (𝓝 0)) :
    (∀ P, MemLp (fun x => f P x + g P x) 2 ν) ∧
      ∀ P₀, Tendsto (fun P => ∫ x, ‖(f P x + g P x) - (f P₀ x + g P₀ x)‖ ^ 2 ∂ν) (𝓝 P₀) (𝓝 0) := by
  refine ⟨fun P => (hf P).add (hg P), fun P₀ => ?_⟩
  have t2 := ((tf P₀).const_mul 2).add ((tg P₀).const_mul 2)
  rw [mul_zero, add_zero] at t2
  refine squeeze_zero (fun P => integral_nonneg fun x => sq_nonneg _) (fun P => ?_) t2
  have i1 : Integrable (fun x => ‖f P x - f P₀ x‖ ^ 2) ν := ((hf P).sub (hf P₀)).integrable_norm_pow two_ne_zero
  have i2 : Integrable (fun x => ‖g P x - g P₀ x‖ ^ 2) ν := ((hg P).sub (hg P₀)).integrable_norm_pow two_ne_zero
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul 2) (i2.const_mul 2)]
  refine integral_mono ((((hf P).add (hg P)).sub ((hf P₀).add (hg P₀))).integrable_norm_pow two_ne_zero)
    ((i1.const_mul 2).add (i2.const_mul 2)) fun x => ?_
  have h3 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f P x - f P₀ x) (g P x - g P₀ x)) 2
  have e : (f P x + g P x) - (f P₀ x + g P₀ x) = (f P x - f P₀ x) + (g P x - g P₀ x) := by ring
  simp only [e]
  nlinarith [sq_nonneg (‖f P x - f P₀ x‖ - ‖g P x - g P₀ x‖)]

/-! ## B. The wave of a pair and `S` -/

variable (M : TwoMasses) (B : PulseSequence M)

/-- The wave of a pair in the momenta `k₁`, `k₂` of the two atoms, a time `t` after the collision. `Ψ P` is the relative wave for the
total momentum `P`, which has the phase of the flight of the centre of mass. -/
noncomputable def atomWave (t : ℝ) (Ψ : Space3 → Space3 → ℂ) (k₁ k₂ : Space3) : ℂ :=
  energyPhase (M.ħ / (2 * M.total)) t ‖k₁ + k₂‖ * momenta (Ψ (k₁ + k₂)) (M.μ₂ • k₁ - M.μ₁ • k₂)

/-- For the offsets `μ₁P + a` and `μ₂P - b` the total momentum is `P + a - b`, and the relative one is `μ₂a + μ₁b`. -/
lemma atomWave_eq (t : ℝ) (Ψ : Space3 → Space3 → ℂ) (P a b : Space3) : atomWave M t Ψ (M.μ₁ • P + a) (M.μ₂ • P - b) =
    energyPhase (M.ħ / (2 * M.total)) t ‖P + (a - b)‖ * momenta (Ψ (P + (a - b))) (M.μ₂ • a + M.μ₁ • b) := by
  have h3 : M.μ₂ = 1 - M.μ₁ := by linarith [M.μ_add]
  have e1 : M.μ₁ • P + a + (M.μ₂ • P - b) = P + (a - b) := by rw [h3]; module
  have e2 : M.μ₂ • (M.μ₁ • P + a) - M.μ₁ • (M.μ₂ • P - b) = M.μ₂ • a + M.μ₁ • b := by module
  rw [atomWave, e1, e2]

/-- The amplitudes of the four combinations: the first atom near `p` or `p'`, the second near `-p` or `-p'`, each with the offset from
the total momentum `P` and the offset `x`. -/
noncomputable def fourState (t : ℝ) (Ψ : Space3 → Space3 → ℂ) (p p' P x : Space3) : PairState :=
  fourPair (atomWave M t Ψ (M.μ₁ • P + (p + x)) (M.μ₂ • P - (p + x))) (atomWave M t Ψ (M.μ₁ • P + (p + x)) (M.μ₂ • P - (p' + x)))
    (atomWave M t Ψ (M.μ₁ • P + (p' + x)) (M.μ₂ • P - (p + x))) (atomWave M t Ψ (M.μ₁ • P + (p' + x)) (M.μ₂ • P - (p' + x)))

variable {M} in
/-- **The four outcomes of one pair** with the total momentum `P` and the offset `x`. The mirror pulses come a time `t` after the collision, and the splitting pulses
`t + T₁` and `t + T₂` after them. -/
noncomputable def PulseSequence.outcome (B : PulseSequence M) (P₀ : Space3) (t T₁ T₂ : ℝ) (Ψ : Space3 → Space3 → ℂ) (p p' : Space3) (φ₁ φ₂ : ℝ) (P x : Space3) :
    Fin 2 → Fin 2 → ℝ :=
  branchProb (B.first P₀ p p' (t + T₁) φ₁ (M.μ₁ • P + x)) (B.second P₀ p p' (t + T₂) φ₂ (M.μ₂ • P - x)) (fourState M t Ψ p p' P x)

/-- **The CHSH value of every pair that the detectors see**, with real pulses: `P₀₀ + P₁₁ - P₀₁ - P₁₀` over the sum of the four, for the
total momenta in `W` and the offsets in `V`. The mirror pulses come a time `t` after the collision, and the splitting pulses `t + T₁` and
`t + T₂` after them. -/
noncomputable def windowCHSH (W : Set Space3) (P₀ : Space3) (t T₁ T₂ : ℝ) (Ψ : Space3 → Space3 → ℂ) (p p' : Space3) (V : Set Space3)
    (a₀ a₁ b₀ b₁ : ℝ) : ℝ :=
  bellS (fun φ₁ φ₂ => (∫ P in W, ∫ x in V, corr (B.outcome P₀ t T₁ T₂ Ψ p p' φ₁ φ₂ P x)) /
    ∫ P in W, ∫ x in V, (B.outcome P₀ t T₁ T₂ Ψ p p' φ₁ φ₂ P x 0 0 +
      B.outcome P₀ t T₁ T₂ Ψ p p' φ₁ φ₂ P x 0 1 +
      B.outcome P₀ t T₁ T₂ Ψ p p' φ₁ φ₂ P x 1 0 +
      B.outcome P₀ t T₁ T₂ Ψ p p' φ₁ φ₂ P x 1 1)) a₀ a₁ b₀ b₁

/-- The counts behind `windowCHSH`: the sum `P₀₀ + P₁₁ - P₀₁ - P₁₀` over the window. -/
noncomputable def windowCorr (W : Set Space3) (P₀ : Space3) (t T₁ T₂ : ℝ) (Ψ : Space3 → Space3 → ℂ) (p p' : Space3) (V : Set Space3)
    (φ₁ φ₂ : ℝ) : ℝ :=
  ∫ P in W, ∫ x in V, corr (B.outcome P₀ t T₁ T₂ Ψ p p' φ₁ φ₂ P x)

/-- The number of all four outcomes together. -/
noncomputable def windowTotal (W : Set Space3) (P₀ : Space3) (t T₁ T₂ : ℝ) (Ψ : Space3 → Space3 → ℂ) (p p' : Space3) (V : Set Space3)
    (φ₁ φ₂ : ℝ) : ℝ :=
  ∫ P in W, ∫ x in V, (B.outcome P₀ t T₁ T₂ Ψ p p' φ₁ φ₂ P x 0 0 +
    B.outcome P₀ t T₁ T₂ Ψ p p' φ₁ φ₂ P x 0 1 +
    B.outcome P₀ t T₁ T₂ Ψ p p' φ₁ φ₂ P x 1 0 +
    B.outcome P₀ t T₁ T₂ Ψ p p' φ₁ φ₂ P x 1 1)

/-- **The number of pairs that the detectors see doesn't depend on the lasers.** -/
theorem windowTotal_eq (B' : PulseSequence M) (W : Set Space3) (P₀ : Space3) (t T₁ T₂ : ℝ) (Ψ : Space3 → Space3 → ℂ) (p p' : Space3) (V : Set Space3)
    (φ₁ φ₂ φ₁' φ₂' : ℝ) : windowTotal M B W P₀ t T₁ T₂ Ψ p p' V φ₁ φ₂ = windowTotal M B' W P₀ t T₁ T₂ Ψ p p' V φ₁' φ₂' := by
  refine integral_congr_ae (ae_of_all _ fun P => integral_congr_ae (ae_of_all _ fun x => ?_))
  dsimp only [PulseSequence.outcome, fourState]
  rw [sum_branchProb (B.complete₁ _ _ _ _ _ _) (B.complete₂ _ _ _ _ _ _), sum_branchProb (B'.complete₁ _ _ _ _ _ _) (B'.complete₂ _ _ _ _ _ _)]

/-- **`S` when the lasers drift**: the counts of trials with different beams `B i`, `c i` of each kind, are added up before `S` is taken. -/
noncomputable def driftCHSH {ι : Type*} (I : Finset ι) (c : ι → ℝ) (B : ι → PulseSequence M) (W : Set Space3) (P₀ : Space3) (t T₁ T₂ : ℝ)
    (Ψ : Space3 → Space3 → ℂ) (p p' : Space3) (V : Set Space3) (a₀ a₁ b₀ b₁ : ℝ) : ℝ :=
  bellS (fun φ₁ φ₂ => (∑ i ∈ I, c i * windowCorr M (B i) W P₀ t T₁ T₂ Ψ p p' V φ₁ φ₂) /
    ∑ i ∈ I, c i * windowTotal M (B i) W P₀ t T₁ T₂ Ψ p p' V φ₁ φ₂) a₀ a₁ b₀ b₁

/-- **Lasers that drift from trial to trial** give the mean of the values of `S` for the beams of each trial, so at least the smallest of them. -/
theorem driftCHSH_gt {ι : Type*} {I : Finset ι} {c : ι → ℝ} (c0 : ∀ i ∈ I, 0 ≤ c i) (hc : 0 < ∑ i ∈ I, c i) {B : ι → PulseSequence M} {W : Set Space3}
    {P₀ : Space3} {t T₁ T₂ : ℝ} {Ψ : Space3 → Space3 → ℂ} {p p' : Space3} {V : Set Space3} {a₀ a₁ b₀ b₁ s : ℝ}
    (h : ∀ i ∈ I, s < windowCHSH M (B i) W P₀ t T₁ T₂ Ψ p p' V a₀ a₁ b₀ b₁) :
    s < driftCHSH M I c B W P₀ t T₁ T₂ Ψ p p' V a₀ a₁ b₀ b₁ := by
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = ∑ i ∈ I, c i := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = windowTotal M ((BraggLasers.square one_pos one_pos one_pos 0 0).sequence M) W P₀ t T₁ T₂ Ψ p p' V 0 0 := ⟨_, rfl⟩
  have eN : ∀ i φ₁ φ₂, windowTotal M (B i) W P₀ t T₁ T₂ Ψ p p' V φ₁ φ₂ = N := fun i φ₁ φ₂ => by rw [hN]; exact windowTotal_eq M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have e : driftCHSH M I c B W P₀ t T₁ T₂ Ψ p p' V a₀ a₁ b₀ b₁ = (∑ i ∈ I, c i * windowCHSH M (B i) W P₀ t T₁ T₂ Ψ p p' V a₀ a₁ b₀ b₁) / σ := by
    have e1 : ∀ i, windowCHSH M (B i) W P₀ t T₁ T₂ Ψ p p' V a₀ a₁ b₀ b₁ = bellS (fun φ₁ φ₂ => windowCorr M (B i) W P₀ t T₁ T₂ Ψ p p' V φ₁ φ₂ / N)
        a₀ a₁ b₀ b₁ := fun i =>
      congrArg (fun E => bellS E a₀ a₁ b₀ b₁) (funext fun φ₁ => funext fun φ₂ => by rw [← eN i φ₁ φ₂]; rfl)
    have e2 : ∀ φ₁ φ₂, (∑ i ∈ I, c i * windowCorr M (B i) W P₀ t T₁ T₂ Ψ p p' V φ₁ φ₂) / (∑ i ∈ I, c i * N) =
        (∑ i ∈ I, c i * (windowCorr M (B i) W P₀ t T₁ T₂ Ψ p p' V φ₁ φ₂ / N)) / σ := fun φ₁ φ₂ => by
      rw [← Finset.sum_mul, ← hσ, mul_comm σ, ← div_div, Finset.sum_div]
      simp only [mul_div_assoc]
    simp only [driftCHSH, eN, e2, e1, bellS, ← add_div, ← sub_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact congrArg (· / σ) (Finset.sum_congr rfl fun i _ => by ring)
  rw [e, lt_div_iff₀ (hσ ▸ hc), hσ, Finset.mul_sum]
  obtain ⟨j, hj, hj0⟩ : ∃ j ∈ I, 0 < c j := by
    by_contra hn
    push Not at hn
    exact hc.not_ge (Finset.sum_nonpos hn)
  refine Finset.sum_lt_sum (fun i hi => ?_) ⟨j, hj, ?_⟩
  · rw [mul_comm]; exact mul_le_mul_of_nonneg_left (h i hi).le (c0 i hi)
  · rw [mul_comm]; exact mul_lt_mul_of_pos_left (h j hj) hj0

/-- The relative momentum of a crossed pair with the first atom at `p`. -/
noncomputable def crossPoint (p p' : Space3) : Space3 := M.μ₂ • p + M.μ₁ • p'

/-- **A crossed pair has too little energy**: `|μ₂p + μ₁p'|² = k² - μ₁μ₂|p' - p|²` for `|p| = |p'| = k`. -/
theorem norm_crossPoint_sq {p p' : Space3} {k : ℝ} (hp : ‖p‖ = k) (hp' : ‖p'‖ = k) :
    ‖crossPoint M p p'‖ ^ 2 = k ^ 2 - M.μ₁ * M.μ₂ * ‖p' - p‖ ^ 2 := by
  have h3 : M.μ₂ = 1 - M.μ₁ := by linarith [M.μ_add]
  rw [crossPoint, norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, hp, hp', real_inner_comm p p', h3]
  ring

/-- The number of crossed pairs near two points, in terms of the settled momenta. -/
noncomputable def crossCount (W V : Set Space3) (p p' : Space3) (G : Space3 → Space3 → ℂ) : ℝ :=
  ∫ P in W, ∫ x in V, (‖G (P - (p' - p)) (crossPoint M p p' + x)‖ ^ 2 + ‖G (P + (p' - p)) (crossPoint M p' p + x)‖ ^ 2)

lemma fourState_eq (t : ℝ) (Ψ : Space3 → Space3 → ℂ) (p p' P x : Space3) : fourState M t Ψ p p' P x =
    fourPair (energyPhase (M.ħ / (2 * M.total)) t ‖P‖ * momenta (Ψ P) (p + x))
      (energyPhase (M.ħ / (2 * M.total)) t ‖P - (p' - p)‖ * momenta (Ψ (P - (p' - p))) (crossPoint M p p' + x))
      (energyPhase (M.ħ / (2 * M.total)) t ‖P + (p' - p)‖ * momenta (Ψ (P + (p' - p))) (crossPoint M p' p + x))
      (energyPhase (M.ħ / (2 * M.total)) t ‖P‖ * momenta (Ψ P) (p' + x)) := by
  have h3 : M.μ₂ = 1 - M.μ₁ := by linarith [M.μ_add]
  have a1 : ∀ a : Space3, P + (a - a) = P := fun a => by abel
  have a2 : P + ((p + x) - (p' + x)) = P - (p' - p) := by abel
  have a3 : P + ((p' + x) - (p + x)) = P + (p' - p) := by abel
  have a4 : ∀ a : Space3, M.μ₂ • a + M.μ₁ • a = a := fun a => by rw [h3]; module
  have a5 : ∀ a b : Space3, M.μ₂ • (a + x) + M.μ₁ • (b + x) = crossPoint M a b + x := fun a b => by rw [crossPoint, h3]; module
  rw [fourState, atomWave_eq, atomWave_eq, atomWave_eq, atomWave_eq, a1, a1, a2, a3, a4, a4, a5, a5]

section Facts

variable {U V : Space3 → Space3 → Branches}

/-- The correlation of a family of four amplitudes that is continuous in the mean square can be summed. -/
lemma hasSum_corr {ρ : Measure Space3} {ν : Measure Space3} (hU : ∀ P x, (U P x).Complete)
    (hV : ∀ P x, (V P x).Complete) (mU : ∀ P k i j, AEStronglyMeasurable (fun x => U P x k i j) ν)
    (mV : ∀ P k i j, AEStronglyMeasurable (fun x => V P x k i j) ν) (cU : ∀ x k i j, Continuous fun P => U P x k i j)
    (cV : ∀ x k i j, Continuous fun P => V P x k i j) {u v v' w : Space3 → Space3 → ℂ} (hu : ∀ P, MemLp (u P) 2 ν) (hv : ∀ P, MemLp (v P) 2 ν)
    (hv' : ∀ P, MemLp (v' P) 2 ν) (hw : ∀ P, MemLp (w P) 2 ν)
    (tu : ∀ P₀, Tendsto (fun P => ∫ x, ‖u P x - u P₀ x‖ ^ 2 ∂ν) (𝓝 P₀) (𝓝 0))
    (tv : ∀ P₀, Tendsto (fun P => ∫ x, ‖v P x - v P₀ x‖ ^ 2 ∂ν) (𝓝 P₀) (𝓝 0))
    (tv' : ∀ P₀, Tendsto (fun P => ∫ x, ‖v' P x - v' P₀ x‖ ^ 2 ∂ν) (𝓝 P₀) (𝓝 0))
    (tw : ∀ P₀, Tendsto (fun P => ∫ x, ‖w P x - w P₀ x‖ ^ 2 ∂ν) (𝓝 P₀) (𝓝 0))
    (hN : HasSum₂ ρ ν fun P x => (‖u P x‖ ^ 2 + ‖w P x‖ ^ 2) + (‖v P x‖ ^ 2 + ‖v' P x‖ ^ 2)) :
    HasSum₂ ρ ν fun P x => corr (branchProb (U P x) (V P x) (fourPair (u P x) (v P x) (v' P x) (w P x))) := by
  -- one outcome
  have part : ∀ k l i j, HasSum₂ ρ ν fun P x => outProb (U P x k) (V P x l) (fourPair (u P x) (v P x) (v' P x) (w P x)) i j := fun k l i j => by
    have amp : ∀ (a b : Fin 2) {f : Space3 → Space3 → ℂ}, (∀ P, MemLp (f P) 2 ν) →
        (∀ P₀, Tendsto (fun P => ∫ x, ‖f P x - f P₀ x‖ ^ 2 ∂ν) (𝓝 P₀) (𝓝 0)) →
        (∀ P, MemLp (fun x => U P x k i a * V P x l j b * f P x) 2 ν) ∧ ∀ P₀, Tendsto (fun P => ∫ x, ‖U P x k i a * V P x l j b * f P x -
          U P₀ x k i a * V P₀ x l j b * f P₀ x‖ ^ 2 ∂ν) (𝓝 P₀) (𝓝 0) := fun a b f hf tf =>
      tendsto_bounded_mul (k := fun P x => U P x k i a * V P x l j b) (fun P x => by
          rw [norm_mul]
          exact (mul_le_of_le_one_right (norm_nonneg _) ((hV P x).norm_entry_le l j b)).trans
            ((hU P x).norm_entry_le k i a))
        (fun P => (mU P k i a).mul (mV P l j b)) (fun x => (cU x k i a).mul (cV x l j b)) hf tf
    obtain ⟨m1, t1⟩ := amp 0 0 hu tu
    obtain ⟨m2, t2⟩ := amp 0 1 hv tv
    obtain ⟨m3, t3⟩ := amp 1 0 hv' tv'
    obtain ⟨m4, t4⟩ := amp 1 1 hw tw
    obtain ⟨m5, t5⟩ := tendsto_add_sq m1 m2 t1 t2
    obtain ⟨m6, t6⟩ := tendsto_add_sq m5 m3 t5 t3
    obtain ⟨m7, t7⟩ := tendsto_add_sq m6 m4 t6 t4
    have e : ∀ P x, outProb (U P x k) (V P x l) (fourPair (u P x) (v P x) (v' P x) (w P x)) i j =
        ‖U P x k i 0 * V P x l j 0 * u P x + U P x k i 0 * V P x l j 1 * v P x + U P x k i 1 * V P x l j 0 * v' P x +
          U P x k i 1 * V P x l j 1 * w P x‖ ^ 2 := fun P x => by rw [outProb_fourPair, Complex.normSq_eq_norm_sq]
    have i7 := fun P => (m7 P).integrable_norm_pow two_ne_zero
    refine ⟨fun P => by simp only [e]; exact i7 P, ?_⟩
    have c0 : Continuous fun P => ∫ x, ‖U P x k i 0 * V P x l j 0 * u P x + U P x k i 0 * V P x l j 1 * v P x + U P x k i 1 * V P x l j 0 * v' P x +
        U P x k i 1 * V P x l j 1 * w P x‖ ^ 2 ∂ν := by
      refine continuous_iff_continuousAt.2 fun P₀ => ?_
      have h1 := (tendsto_overlap_weight m7 m7 (m7 P₀) (m7 P₀) (t7 P₀) (t7 P₀)).2.const_mul (1 / 2)
      refine (h1.congr fun P => ?_).trans (le_of_eq ?_) <;>
        rw [branchWeight, integral_add (i7 _) (i7 _)] <;> ring_nf
    simp only [e]
    refine hN.all.mono' c0.aestronglyMeasurable (ae_of_all _ fun P => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun x => sq_nonneg _)]
    refine integral_mono (i7 P) (hN.slice P) fun x => ?_
    have h1 := sum_branchProb (hU P x) (hV P x) (u P x) (v P x) (v' P x) (w P x)
    have pos := branchProb_nonneg (U P x) (V P x) (fourPair (u P x) (v P x) (v' P x) (w P x))
    have p1 := pos 0 0
    have p2 := pos 0 1
    have p3 := pos 1 0
    have p4 := pos 1 1
    have h2 : outProb (U P x k) (V P x l) (fourPair (u P x) (v P x) (v' P x) (w P x)) i j ≤
        branchProb (U P x) (V P x) (fourPair (u P x) (v P x) (v' P x) (w P x)) i j :=
      (Finset.single_le_sum (f := fun l => outProb (U P x k) (V P x l) (fourPair (u P x) (v P x) (v' P x) (w P x)) i j) (fun _ _ => Complex.normSq_nonneg _)
        (Finset.mem_univ l)).trans (Finset.single_le_sum (f := fun k => ∑ l, outProb (U P x k) (V P x l) (fourPair (u P x) (v P x) (v' P x) (w P x)) i j)
          (fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ k))
    dsimp only
    rw [← e]
    refine h2.trans ?_
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith
  have one : ∀ i j, HasSum₂ ρ ν fun P x => branchProb (U P x) (V P x) (fourPair (u P x) (v P x) (v' P x) (w P x)) i j := fun i j =>
    HasSum₂.sum Finset.univ fun k => HasSum₂.sum Finset.univ fun l => part k l i j
  obtain ⟨h1, -⟩ := (one 0 0).add (one 1 1)
  obtain ⟨h2, -⟩ := (one 0 1).const_mul (-1)
  obtain ⟨h3, -⟩ := (one 1 0).const_mul (-1)
  obtain ⟨h4, -⟩ := h1.add h2
  obtain ⟨h5, -⟩ := h4.add h3
  have e : (fun (P : Space3) (x : Space3) => corr (branchProb (U P x) (V P x) (fourPair (u P x) (v P x) (v' P x) (w P x)))) =
      fun P x => branchProb (U P x) (V P x) (fourPair (u P x) (v P x) (v' P x) (w P x)) 0 0 +
        branchProb (U P x) (V P x) (fourPair (u P x) (v P x) (v' P x) (w P x)) 1 1 +
        -1 * branchProb (U P x) (V P x) (fourPair (u P x) (v P x) (v' P x) (w P x)) 0 1 +
        -1 * branchProb (U P x) (V P x) (fourPair (u P x) (v P x) (v' P x) (w P x)) 1 0 := by
    funext P x; rw [corr]; ring
  rw [e]; exact h5

end Facts

/-! ## C. After the collision -/

namespace LongTail

variable {L : LongTail} {D R : ℝ} (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6) (M : TwoMasses) (B : PulseSequence M)

include hR hD

/-- The momenta near one point, for a family of waves: their number, in terms of the settled momenta. -/
lemma integral_momenta_sel (c t : ℝ) (hc : 0 < c) (f : SquareIntegrable) (r : Space3) (V : Set Space3) :
    ∫ x in V, ‖momenta (flight hR hD hc t f) (r + x)‖ ^ 2 = selWeight r r V (settled hR hD hc t f) / 2 := by
  have e := (sel_congr r r V (memLp_settled hR hD hc t f).coeFn_toLp).2
  have m := (memLp_sel V (memLp_momenta (Lp.memLp (flight hR hD hc t f))) r).integrable_norm_pow two_ne_zero
  rw [settled, e, selWeight, branchWeight]
  simp only [norm_mul, RCLike.norm_conj, norm_energyPhase, one_mul]
  rw [integral_add m m]; ring

omit hR hD in
lemma selWeight_self (G : SquareIntegrable) (r : Space3) (V : Set Space3) :
    selWeight r r V G / 2 = ∫ x in V, ‖G (r + x)‖ ^ 2 := by
  have m := (memLp_sel V (Lp.memLp G) r).integrable_norm_pow two_ne_zero
  rw [selWeight, branchWeight, integral_add m m]; ring

omit hR hD in
/-- The number of crossed pairs as two sums over the total momentum. -/
lemma crossCount_eq {G : Space3 → SquareIntegrable} (hG : Continuous G) (hG2 : Integrable fun P => ‖G P‖ ^ 2) (W V : Set Space3)
    (p p' : Space3) : crossCount M W V p p' (fun P => G P) =
      (∫ P in W, selWeight (crossPoint M p p') (crossPoint M p p') V (G (P - (p' - p)))) / 2 +
        (∫ P in W, selWeight (crossPoint M p' p) (crossPoint M p' p) V (G (P + (p' - p)))) / 2 := by
  have i1 : Integrable (fun P => selWeight (crossPoint M p p') (crossPoint M p p') V (G (P - (p' - p)))) (volume.restrict W) :=
    (integrable_sel (ρ := volume.restrict W) (hG.comp (continuous_id.sub continuous_const)) (hG2.comp_sub_right (p' - p)).restrict (crossPoint M p p') (crossPoint M p p') V).2
  have i2 : Integrable (fun P => selWeight (crossPoint M p' p) (crossPoint M p' p) V (G (P + (p' - p)))) (volume.restrict W) :=
    (integrable_sel (ρ := volume.restrict W) (hG.comp (continuous_id.add continuous_const)) (hG2.comp_add_right (p' - p)).restrict (crossPoint M p' p) (crossPoint M p' p) V).2
  rw [crossCount, ← integral_div, ← integral_div, ← integral_add (i1.div_const 2) (i2.div_const 2)]
  refine integral_congr_ae (ae_of_all _ fun P => ?_)
  dsimp only
  rw [selWeight_self, selWeight_self]
  exact integral_add ((memLp_sel V (Lp.memLp _) _).integrable_norm_pow two_ne_zero)
    ((memLp_sel V (Lp.memLp _) _).integrable_norm_pow two_ne_zero)

omit hR hD in
/-- The number of crossed pairs doesn't change if the waves change on a null set. -/
lemma crossCount_congr {G G' : Space3 → Space3 → ℂ} (hG : ∀ P, G P =ᵐ[volume] G' P) (W V : Set Space3) (p p' : Space3) :
    crossCount M W V p p' G = crossCount M W V p p' G' := by
  have a : ∀ (P q : Space3), ∀ᵐ x ∂(volume.restrict V), G P (q + x) = G' P (q + x) := fun P q => by
    have h1 : ∀ᵐ x : Space3, G P (q + x) = G' P (q + x) :=
      (measurePreserving_add_left (volume : Measure Space3) q).quasiMeasurePreserving.ae (p := fun K => G P K = G' P K) (hG P)
    exact ae_restrict_of_ae h1
  refine integral_congr_ae (ae_of_all _ fun P => integral_congr_ae ?_)
  filter_upwards [a (P - (p' - p)) (crossPoint M p p'), a (P + (p' - p)) (crossPoint M p' p)] with x h1 h2
  rw [h1, h2]

section Time

variable {F : Space3 → SquareIntegrable} (hF : Continuous F) (hF2 : Integrable fun P => ‖F P‖ ^ 2) (P₀ p p' : Space3) {W V : Set Space3}
  (hW : MeasurableSet W) (hV : MeasurableSet V)
include hF hF2 hW hV

/-- **The bound at the time `t` of the mirror pulse**, with every pair that the detectors see. Beside the terms of `pulsed_chsh_ge` it
has the number of crossed pairs for each Bell pair. -/
theorem window_chsh_ge {κ σ τ : ℝ} (hκ : 0 < κ) (hσ : 0 < σ) (hτ : 0 < τ) {q : Space3 → ℝ} (cq : Continuous q) (q0 : ∀ P, 0 ≤ q P)
    (hq2 : IntegrableOn (fun P => q P * ‖F P‖ ^ 2) W) (t T₁ T₂ α : ℝ)
    (hq : ∀ P ∈ W, ∀ x ∈ V, ∃ c, B.PriceAt P₀ p p' P x κ c ∧ (1 + τ) * c + turnPrice κ σ (M.flightTurn T₁ T₂ P₀ (p' - p) P x) ≤ q P)
    (h0 : 0 < ∫ P in W, selWeight p p' V (settled hR hD M.c_pos t (F P))) :
    2 * Real.sqrt 2 * ((1 + (κ + σ + κ * σ)) * (2 * (ph (α + M.flightPhase T₁ T₂ P₀ p p') * (ph (-(2 * B.phase)) *
        ∫ P in W, selOverlap p p' V (settled hR hD M.c_pos t (F P)))).re / ∫ P in W, selWeight p p' V (settled hR hD M.c_pos t (F P))) -
          (κ + σ + κ * σ)) -
        (∫ P in W, q P * selWeight p p' V (settled hR hD M.c_pos t (F P))) / (∫ P in W, selWeight p p' V (settled hR hD M.c_pos t (F P))) -
        (4 + 16 / τ + 2 * Real.sqrt 2) * (crossCount M W V p p' (fun P => settled hR hD M.c_pos t (F P)) /
          ∫ P in W, selWeight p p' V (settled hR hD M.c_pos t (F P))) ≤
      windowCHSH M B W P₀ t T₁ T₂ (fun P => flight hR hD M.c_pos t (F P)) p p' V α (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) := by
  obtain ⟨A, hA⟩ : ∃ A, A = α + M.flightPhase T₁ T₂ P₀ p p' := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = κ + σ + κ * σ := ⟨_, rfl⟩
  have K0 : 0 < K := by rw [hK]; positivity
  rw [← hA, ← hK]
  obtain ⟨c1, c2⟩ := continuous_sel p p' V
  have cG : Continuous fun P => settled hR hD M.c_pos t (F P) := (continuous_settled hR hD M.c_pos t).comp hF
  have hG2 : Integrable fun P => ‖settled hR hD M.c_pos t (F P)‖ ^ 2 := by simpa only [norm_settled] using hF2
  obtain ⟨m, hm⟩ : ∃ m : Space3 → Space3 → ℂ, m = fun P => momenta (flight hR hD M.c_pos t (F P)) := ⟨_, rfl⟩
  have mm : ∀ P, MemLp (m P) 2 := fun P => by rw [hm]; exact memLp_momenta (Lp.memLp _)
  have mu : ∀ (r : Space3) P, MemLp (fun x => m P (r + x)) 2 (volume.restrict V) := fun r P => memLp_sel V (mm P) r
  -- the weight and the overlap in the settled momenta
  have eS := fun P => sel_congr p p' V (memLp_settled hR hD M.c_pos t (F P)).coeFn_toLp
  have eW : ∀ P, ∫ x in V, (‖m P (p + x)‖ ^ 2 + ‖m P (p' + x)‖ ^ 2) = selWeight p p' V (settled hR hD M.c_pos t (F P)) := fun P => by
    rw [settled, (eS P).2, selWeight, hm]
    simp only [branchWeight, norm_mul, RCLike.norm_conj, norm_energyPhase, one_mul]
  have eO : ∀ P, ∫ x in V, ph (-(2 * B.phase)) *
      (conj (conj (energyPhase M.c t ‖p + x‖) * m P (p + x)) * (conj (energyPhase M.c t ‖p' + x‖) * m P (p' + x))) =
        ph (-(2 * B.phase)) * selOverlap p p' V (settled hR hD M.c_pos t (F P)) := fun P => by
    rw [settled, (eS P).1, selOverlap, hm, integral_const_mul]; rfl
  have mE : ∀ (r : Space3) P, MemLp (fun x => conj (energyPhase M.c t ‖r + x‖) * m P (r + x)) 2 (volume.restrict V) := fun r P => by
    have h1 := memLp_sel V (memLp_settled hR hD M.c_pos t (F P)) r
    rw [hm]; exact h1
  have iW := (integrable_sel (ρ := volume.restrict W) cG hG2.restrict p p' V).2
  have iO := (integrable_sel (ρ := volume.restrict W) cG hG2.restrict p p' V).1
  -- the four sums
  have hN : HasSum₂ (volume.restrict W) (volume.restrict V) fun P x => ‖m P (p + x)‖ ^ 2 + ‖m P (p' + x)‖ ^ 2 :=
    ⟨fun P => integrable_weight (mu p P) (mu p' P), by simp only [eW]; exact iW⟩
  have eN : sum₂ (volume.restrict W) (volume.restrict V) (fun P x => ‖m P (p + x)‖ ^ 2 + ‖m P (p' + x)‖ ^ 2) =
      ∫ P in W, selWeight p p' V (settled hR hD M.c_pos t (F P)) := by rw [sum₂]; simp only [eW]
  have hQ : HasSum₂ (volume.restrict W) (volume.restrict V) fun P x => q P * (‖m P (p + x)‖ ^ 2 + ‖m P (p' + x)‖ ^ 2) := by
    refine ⟨fun P => (hN.slice P).const_mul _, ?_⟩
    simp only [integral_const_mul, eW]
    refine (hq2.const_mul 2).mono' (cq.mul (c2.comp cG)).aestronglyMeasurable (ae_of_all _ fun P => ?_)
    have h1 := selWeight_le p p' V (settled hR hD M.c_pos t (F P))
    rw [norm_settled] at h1
    rw [Real.norm_of_nonneg (mul_nonneg (q0 P) (selWeight_nonneg _ _ _ _))]
    linarith [mul_le_mul_of_nonneg_left h1 (q0 P)]
  have eQ : sum₂ (volume.restrict W) (volume.restrict V) (fun P x => q P * (‖m P (p + x)‖ ^ 2 + ‖m P (p' + x)‖ ^ 2)) =
      ∫ P in W, q P * selWeight p p' V (settled hR hD M.c_pos t (F P)) := by rw [sum₂]; simp only [integral_const_mul, eW]
  have io : ∀ P, Integrable (fun x => ph (-(2 * B.phase)) *
      (conj (conj (energyPhase M.c t ‖p + x‖) * m P (p + x)) * (conj (energyPhase M.c t ‖p' + x‖) * m P (p' + x)))) (volume.restrict V) :=
    fun P => (integrable_overlap (mE p P) (mE p' P)).const_mul _
  have eg1 : ∀ P, ∫ x in V, 2 * (ph A * (ph (-(2 * B.phase)) *
      (conj (conj (energyPhase M.c t ‖p + x‖) * m P (p + x)) * (conj (energyPhase M.c t ‖p' + x‖) * m P (p' + x))))).re =
        2 * (ph A * (ph (-(2 * B.phase)) * selOverlap p p' V (settled hR hD M.c_pos t (F P)))).re := fun P => by
    rw [integral_const_mul, ← eO, ← integral_const_mul (ph A)]
    congr 1
    exact Complex.reCLM.integral_comp_comm ((io P).const_mul (ph A))
  have hg : HasSum₂ (volume.restrict W) (volume.restrict V) fun P x => 2 * (ph A * (ph (-(2 * B.phase)) *
      (conj (conj (energyPhase M.c t ‖p + x‖) * m P (p + x)) * (conj (energyPhase M.c t ‖p' + x‖) * m P (p' + x))))).re := by
    refine ⟨fun P => (((io P).const_mul (ph A)).re).const_mul 2, ?_⟩
    simp only [eg1]
    exact (((iO.const_mul _).const_mul (ph A)).re).const_mul 2
  have eg : sum₂ (volume.restrict W) (volume.restrict V) (fun P x => 2 * (ph A * (ph (-(2 * B.phase)) *
      (conj (conj (energyPhase M.c t ‖p + x‖) * m P (p + x)) * (conj (energyPhase M.c t ‖p' + x‖) * m P (p' + x))))).re) =
        2 * (ph A * (ph (-(2 * B.phase)) * ∫ P in W, selOverlap p p' V (settled hR hD M.c_pos t (F P)))).re := by
    rw [sum₂]
    simp only [eg1]
    rw [integral_const_mul, ← integral_const_mul (ph (-(2 * B.phase))), ← integral_const_mul (ph A)]
    congr 1
    exact Complex.reCLM.integral_comp_comm ((iO.const_mul _).const_mul (ph A))
  -- the crossed pairs
  have eC : ∀ P, ∫ x in V, (‖m (P - (p' - p)) (crossPoint M p p' + x)‖ ^ 2 + ‖m (P + (p' - p)) (crossPoint M p' p + x)‖ ^ 2) =
      selWeight (crossPoint M p p') (crossPoint M p p') V (settled hR hD M.c_pos t (F (P - (p' - p)))) / 2 +
        selWeight (crossPoint M p' p) (crossPoint M p' p) V (settled hR hD M.c_pos t (F (P + (p' - p)))) / 2 := fun P => by
    rw [integral_add ((mu _ _).integrable_norm_pow two_ne_zero) ((mu _ _).integrable_norm_pow two_ne_zero), hm]
    dsimp only
    rw [integral_momenta_sel, integral_momenta_sel]
  have j1 : Integrable (fun P => selWeight (crossPoint M p p') (crossPoint M p p') V (settled hR hD M.c_pos t (F (P - (p' - p)))))
      (volume.restrict W) := (integrable_sel (ρ := volume.restrict W) (cG.comp (continuous_id.sub continuous_const)) (hG2.comp_sub_right (p' - p)).restrict (crossPoint M p p') (crossPoint M p p') V).2
  have j2 : Integrable (fun P => selWeight (crossPoint M p' p) (crossPoint M p' p) V (settled hR hD M.c_pos t (F (P + (p' - p)))))
      (volume.restrict W) := (integrable_sel (ρ := volume.restrict W) (cG.comp (continuous_id.add continuous_const)) (hG2.comp_add_right (p' - p)).restrict (crossPoint M p' p) (crossPoint M p' p) V).2
  have hN' : HasSum₂ (volume.restrict W) (volume.restrict V) fun P x =>
      ‖m (P - (p' - p)) (crossPoint M p p' + x)‖ ^ 2 + ‖m (P + (p' - p)) (crossPoint M p' p + x)‖ ^ 2 :=
    ⟨fun P => ((mu _ _).integrable_norm_pow two_ne_zero).add ((mu _ _).integrable_norm_pow two_ne_zero), by
      simp only [eC]; exact (j1.div_const 2).add (j2.div_const 2)⟩
  have eN' : sum₂ (volume.restrict W) (volume.restrict V) (fun P x =>
      ‖m (P - (p' - p)) (crossPoint M p p' + x)‖ ^ 2 + ‖m (P + (p' - p)) (crossPoint M p' p + x)‖ ^ 2) =
        crossCount M W V p p' (fun P => settled hR hD M.c_pos t (F P)) := by
    rw [crossCount_eq M cG hG2, sum₂]
    simp only [eC]
    rw [← integral_div, ← integral_div]
    exact integral_add (j1.div_const 2) (j2.div_const 2)
  -- the amplitudes with the phase of the centre of mass
  have cE : ∀ s : Space3, Continuous fun P : Space3 => energyPhase (M.ħ / (2 * M.total)) t ‖P + s‖ := fun s =>
    (continuous_energyPhase _ t).comp (by fun_prop)
  have amp : ∀ s r : Space3, (∀ P, MemLp (fun x => energyPhase (M.ħ / (2 * M.total)) t ‖P + s‖ * m (P + s) (r + x)) 2 (volume.restrict V)) ∧
      ∀ P₁, Tendsto (fun P => ∫ x in V, ‖energyPhase (M.ħ / (2 * M.total)) t ‖P + s‖ * m (P + s) (r + x) -
        energyPhase (M.ħ / (2 * M.total)) t ‖P₁ + s‖ * m (P₁ + s) (r + x)‖ ^ 2) (𝓝 P₁) (𝓝 0) := fun s r =>
    tendsto_bounded_mul (k := fun P _ => energyPhase (M.ħ / (2 * M.total)) t ‖P + s‖) (f := fun P x => m (P + s) (r + x))
      (fun P x => (norm_energyPhase _ _ _).le) (fun P => aestronglyMeasurable_const) (fun x => cE s) (fun P => mu r (P + s)) (fun P₁ => by
        rw [hm]
        exact tendsto_momenta_sub hR hD (F := fun P => F (P + s)) (hF.comp (continuous_id.add continuous_const)) M.c_pos t V r P₁)
  obtain ⟨u1, u2⟩ := amp 0 p
  obtain ⟨w1, w2⟩ := amp 0 p'
  obtain ⟨v1, v2⟩ := amp (-(p' - p)) (crossPoint M p p')
  obtain ⟨y1, y2⟩ := amp (p' - p) (crossPoint M p' p)
  simp only [add_zero] at u1 u2 w1 w2
  simp only [← sub_eq_add_neg] at v1 v2
  have nE : ∀ (P : Space3) (z : ℂ), ‖energyPhase (M.ħ / (2 * M.total)) t ‖P‖ * z‖ = ‖z‖ := fun P z => by
    rw [norm_mul, norm_energyPhase, one_mul]
  have U1 := fun φ (P x : Space3) => B.complete₁ P₀ p p' (t + T₁) φ (M.μ₁ • P + x)
  have U2 := fun φ (P x : Space3) => B.complete₂ P₀ p p' (t + T₂) φ (M.μ₂ • P - x)
  have hc : ∀ φ₁ φ₂, HasSum₂ (volume.restrict W) (volume.restrict V) fun P x => corr (B.outcome P₀ t T₁ T₂ (fun P => flight hR hD M.c_pos t (F P)) p p' φ₁ φ₂ P x) := fun φ₁ φ₂ => by
    have h := hasSum_corr (ρ := volume.restrict W) (ν := volume.restrict V) (U1 φ₁) (U2 φ₂)
      (fun P k i j => ((B.cont₁ P₀ p p' (t + T₁) φ₁ k i j).comp (by fun_prop : Continuous fun x : Space3 => M.μ₁ • P + x)).aestronglyMeasurable)
      (fun P k i j => ((B.cont₂ P₀ p p' (t + T₂) φ₂ k i j).comp (by fun_prop : Continuous fun x : Space3 => M.μ₂ • P - x)).aestronglyMeasurable)
      (fun x k i j => (B.cont₁ P₀ p p' (t + T₁) φ₁ k i j).comp (by fun_prop : Continuous fun P : Space3 => M.μ₁ • P + x))
      (fun x k i j => (B.cont₂ P₀ p p' (t + T₂) φ₂ k i j).comp (by fun_prop : Continuous fun P : Space3 => M.μ₂ • P - x)) u1 v1 y1 w1 u2 v2 y2 w2
      (by simp only [nE]; exact (hN.add hN').1)
    simp only [PulseSequence.outcome, fourState_eq]
    rw [hm] at h
    exact h
  have eT : ∀ φ₁ φ₂, ∫ P in W, ∫ x in V,
      (B.outcome P₀ t T₁ T₂ (fun P => flight hR hD M.c_pos t (F P)) p p' φ₁ φ₂ P x 0 0 +
      B.outcome P₀ t T₁ T₂ (fun P => flight hR hD M.c_pos t (F P)) p p' φ₁ φ₂ P x 0 1 +
      B.outcome P₀ t T₁ T₂ (fun P => flight hR hD M.c_pos t (F P)) p p' φ₁ φ₂ P x 1 0 +
      B.outcome P₀ t T₁ T₂ (fun P => flight hR hD M.c_pos t (F P)) p p' φ₁ φ₂ P x 1 1) =
      (∫ P in W, selWeight p p' V (settled hR hD M.c_pos t (F P))) + crossCount M W V p p' (fun P => settled hR hD M.c_pos t (F P)) :=
    fun φ₁ φ₂ => by
      rw [← eN, ← eN', ← (hN.add hN').2, sum₂]
      refine integral_congr_ae (ae_of_all _ fun P => integral_congr_ae (ae_of_all _ fun x => ?_))
      dsimp only
      rw [PulseSequence.outcome, fourState_eq, sum_branchProb (U1 φ₁ P x) (U2 φ₂ P x), nE, nE, nE, nE, hm]
  have hle : (1 + K) * (2 * (ph A * (ph (-(2 * B.phase)) * ∫ P in W, selOverlap p p' V (settled hR hD M.c_pos t (F P)))).re /
      ∫ P in W, selWeight p p' V (settled hR hD M.c_pos t (F P))) - K ≤ 1 := by
    have n1 := norm_integral_le_of_norm_le (iW.div_const 2) (ae_of_all _ fun P => norm_selOverlap_le p p' V (Lp.memLp
      (settled hR hD M.c_pos t (F P))))
    rw [integral_div] at n1
    have n2 := (Complex.re_le_norm (ph A * (ph (-(2 * B.phase)) * ∫ P in W, selOverlap p p' V (settled hR hD M.c_pos t (F P)))))
    rw [norm_mul, norm_mul, norm_ph, norm_ph, one_mul, one_mul] at n2
    have n3 : 2 * (ph A * (ph (-(2 * B.phase)) * ∫ P in W, selOverlap p p' V (settled hR hD M.c_pos t (F P)))).re /
        (∫ P in W, selWeight p p' V (settled hR hD M.c_pos t (F P))) ≤ 1 := by rw [div_le_one h0]; linarith
    have := mul_le_mul_of_nonneg_left n3 (by positivity : 0 ≤ 1 + K)
    linarith
  have key := label_four_ge (ρ := volume.restrict W) (ν := volume.restrict V) hc hg hN hN' hQ (C := 4 + 16 / τ) (κ := K) (a₀ := α)
    (a₁ := α + Real.pi / 2) (b₀ := 3 * Real.pi / 4) (b₁ := 5 * Real.pi / 4) (by positivity) ((ae_restrict_mem hW).mono fun P hP => by
      filter_upwards [ae_restrict_mem hV] with x hx
      obtain ⟨c, hc, hcq⟩ := hq P hP x hx
      have h := hc σ hσ τ hτ t T₁ T₂ (energyPhase (M.ħ / (2 * M.total)) t ‖P‖ * m P (p + x))
        (energyPhase (M.ħ / (2 * M.total)) t ‖P - (p' - p)‖ * m (P - (p' - p)) (crossPoint M p p' + x))
        (energyPhase (M.ħ / (2 * M.total)) t ‖P + (p' - p)‖ * m (P + (p' - p)) (crossPoint M p' p + x))
        (energyPhase (M.ħ / (2 * M.total)) t ‖P‖ * m P (p' + x)) α
      rw [nE, nE, nE, nE, ← hA, ← hK] at h
      have e1 : conj (conj (energyPhase M.c t ‖p + x‖) * (energyPhase (M.ħ / (2 * M.total)) t ‖P‖ * m P (p + x))) *
          (conj (energyPhase M.c t ‖p' + x‖) * (energyPhase (M.ħ / (2 * M.total)) t ‖P‖ * m P (p' + x))) =
          conj (conj (energyPhase M.c t ‖p + x‖) * m P (p + x)) * (conj (energyPhase M.c t ‖p' + x‖) * m P (p' + x)) := by
        have h3 := conj_energyPhase_mul (M.ħ / (2 * M.total)) t ‖P‖
        simp only [map_mul, Complex.conj_conj]
        linear_combination (energyPhase M.c t ‖p + x‖ * conj (m P (p + x)) * conj (energyPhase M.c t ‖p' + x‖) * m P (p' + x)) * h3
      rw [e1] at h
      have h4 := mul_le_mul_of_nonneg_right hcq (by positivity : 0 ≤ ‖m P (p + x)‖ ^ 2 + ‖m P (p' + x)‖ ^ 2)
      simp only [PulseSequence.outcome, fourState_eq]
      rw [hm] at h h4 ⊢
      refine le_trans ?_ h
      linarith) (by rw [eN]; exact h0) (by
      rw [eN', crossCount_eq M cG hG2]
      exact add_nonneg (div_nonneg (integral_nonneg fun P => selWeight_nonneg _ _ _ _) zero_le_two)
        (div_nonneg (integral_nonneg fun P => selWeight_nonneg _ _ _ _) zero_le_two)) (by
      rw [eQ]; exact integral_nonneg fun P => mul_nonneg (q0 P) (selWeight_nonneg _ _ _ _)) (by rw [eg, eN]; exact hle)
  rw [eN, eN', eQ, eg] at key
  rw [windowCHSH]
  simp only [eT]
  exact key

omit hF2 in
/-- **The bound long after the collision**, with every pair that the detectors see. One time holds for all beams
whose price is at most `q`. -/
theorem eventually_window_chsh (hF2 : Integrable fun P => ‖F P‖ ^ 2) {κ σ τ : ℝ} (hκ : 0 < κ) (hσ : 0 < σ) (hτ : 0 < τ) {q : Space3 → ℝ}
    (cq : Continuous q) (q0 : ∀ P, 0 ≤ q P) (hq2 : IntegrableOn (fun P => q P * ‖F P‖ ^ 2) W)
    {T₁ T₂ : ℝ} (χ : ℝ)
    (h0 : 0 < ∫ P in W, selWeight p p' V (scatteringOperator hR hD (F P))) {S : ℝ}
    (hS : S < 2 * Real.sqrt 2 * ((1 + (κ + σ + κ * σ)) * (2 * ‖∫ P in W, selOverlap p p' V (scatteringOperator hR hD (F P))‖ /
      ∫ P in W, selWeight p p' V (scatteringOperator hR hD (F P))) - (κ + σ + κ * σ)) -
        (∫ P in W, q P * selWeight p p' V (scatteringOperator hR hD (F P))) / (∫ P in W, selWeight p p' V (scatteringOperator hR hD (F P))) -
        (4 + 16 / τ + 2 * Real.sqrt 2) * (crossCount M W V p p' (fun P => scatteringOperator hR hD (F P)) /
          ∫ P in W, selWeight p p' V (scatteringOperator hR hD (F P)))) :
    ∃ α : ℝ, ∀ᶠ t in atTop, ∀ B : PulseSequence M, B.phase = χ → (∀ P ∈ W, ∀ x ∈ V, ∃ c, B.PriceAt P₀ p p' P x κ c ∧ (1 + τ) * c +
        turnPrice κ σ (M.flightTurn T₁ T₂ P₀ (p' - p) P x) ≤ q P) → S < windowCHSH M B W P₀ t T₁ T₂ (fun P => flight hR hD M.c_pos t (F P)) p p' V α (α + Real.pi / 2)
      (3 * Real.pi / 4) (5 * Real.pi / 4) := by
  obtain ⟨O, hO⟩ : ∃ O, O = ∫ P in W, selOverlap p p' V (scatteringOperator hR hD (F P)) := ⟨_, rfl⟩
  have lim : ∀ {G : Space3 → SquareIntegrable}, Continuous G → Integrable (fun P => ‖G P‖ ^ 2) → ∀ r r' : Space3,
      Tendsto (fun t => ∫ P in W, selOverlap r r' V (settled hR hD M.c_pos t (G P))) atTop
          (𝓝 (∫ P in W, selOverlap r r' V (scatteringOperator hR hD (G P)))) ∧
        Tendsto (fun t => ∫ P in W, selWeight r r' V (settled hR hD M.c_pos t (G P))) atTop
          (𝓝 (∫ P in W, selWeight r r' V (scatteringOperator hR hD (G P)))) := fun cG hG r r' => by
    have h := tendsto_integral_sel (ρ := volume.restrict W) hR hD M.c_pos cG (q := fun _ => 1) continuous_const (fun _ => zero_le_one)
      (by simpa only [one_mul] using hG.restrict) r r' V
    simpa only [Complex.ofReal_one, one_mul] using h
  obtain ⟨t1, t2⟩ := lim hF hF2 p p'
  have t3 := (tendsto_integral_sel (ρ := volume.restrict W) hR hD M.c_pos hF cq q0 hq2 p p' V).2
  have cS : Continuous fun P => scatteringOperator hR hD (F P) := (scatteringOperator hR hD).continuous.comp hF
  have hS2 : Integrable fun P => ‖scatteringOperator hR hD (F P)‖ ^ 2 := by simpa only [LinearIsometryEquiv.norm_map] using hF2
  have t6 : Tendsto (fun t => crossCount M W V p p' (fun P => settled hR hD M.c_pos t (F P))) atTop
      (𝓝 (crossCount M W V p p' (fun P => scatteringOperator hR hD (F P)))) := by
    rw [crossCount_eq M cS hS2]
    have e : ∀ t, crossCount M W V p p' (fun P => settled hR hD M.c_pos t (F P)) = _ := fun t =>
      crossCount_eq M ((continuous_settled hR hD M.c_pos t).comp hF) (by simpa only [Function.comp, norm_settled] using hF2) W V p p'
    simp only [e, Function.comp]
    exact ((lim (G := fun P => F (P - (p' - p))) (hF.comp (continuous_id.sub continuous_const)) (hF2.comp_sub_right (p' - p)) _ _).2.div_const 2).add
      ((lim (G := fun P => F (P + (p' - p))) (hF.comp (continuous_id.add continuous_const)) (hF2.comp_add_right (p' - p)) _ _).2.div_const 2)
  refine ⟨2 * χ - O.arg - M.flightPhase T₁ T₂ P₀ p p', ?_⟩
  have e0 : ph (2 * χ - O.arg) * (ph (-(2 * χ)) * O) = ‖O‖ := by
    have e : O = ‖O‖ * ph O.arg := by rw [ph]; exact (Complex.norm_mul_exp_arg_mul_I O).symm
    have e2 : ph (2 * χ - O.arg) * ph (-(2 * χ)) = ph (-O.arg) := by
      rw [← ph_add]; congr 1; ring
    rw [← mul_assoc, e2]
    nth_rewrite 2 [e]
    rw [mul_left_comm, ph_neg_mul, mul_one]
  have t4 := (((Complex.continuous_re.tendsto _).comp ((t1.const_mul (ph (-(2 * χ)))).const_mul
    (ph (2 * χ - O.arg)))).const_mul 2).div t2 h0.ne'
  rw [← hO, e0, Complex.ofReal_re] at t4
  rw [← hO] at hS
  have t5 := ((((t4.const_mul (1 + (κ + σ + κ * σ))).sub_const (κ + σ + κ * σ)).const_mul (2 * Real.sqrt 2)).sub (t3.div t2 h0.ne')).sub
    ((t6.div t2 h0.ne').const_mul (4 + 16 / τ + 2 * Real.sqrt 2))
  filter_upwards [t5.eventually (lt_mem_nhds hS), t2.eventually (lt_mem_nhds h0)] with t h1 h2 B hB hq
  have key := window_chsh_ge hR hD M B hF hF2 P₀ p p' hW hV hκ hσ hτ cq q0 hq2 t T₁ T₂
    (2 * χ - O.arg - M.flightPhase T₁ T₂ P₀ p p') hq h2
  rw [sub_add_cancel, hB] at key
  exact h1.trans_le key

end Time

/-! ## D. Small selections -/

omit hR hD in
lemma _root_.PhyslibColdAtoms.Scattering.IsPairWave.restrict {ρ : Measure Space3} {φ : Space3 → Space3 → ℂ} (h : IsPairWave ρ φ)
    (W : Set Space3) : IsPairWave (ρ.restrict W) φ := by
  obtain ⟨b, hb, hφ⟩ := h.bound
  exact ⟨h.cont, h.memLp, h.cont_toLp, h.sq.restrict, b, hb.restrict, hφ⟩

section Small

variable {φ : Space3 → Space3 → ℂ} (h : IsPairWave (volume : Measure Space3) φ)
include h

/-- At any relative momentum the outgoing amplitude is continuous in the total momentum. -/
lemma continuous_out_point (K : Space3) : Continuous fun P => L.outMomenta (φ P) K := by
  rcases eq_or_ne K 0 with h0 | h0
  · have e : ∀ P, L.outMomenta (φ P) K = φ P 0 := fun P => by rw [h0, outMomenta, scatteredMomenta, norm_zero]; simp
    simp only [e]
    exact h.cont.comp (continuous_id.prodMk continuous_const)
  · have hK : 0 < ‖K‖ := norm_pos_iff.2 h0
    have e : K = ‖K‖ • ((⟨‖K‖⁻¹ • K, by simp [norm_smul, hK.ne']⟩ : Direction) : Space3) := by simp [smul_smul, hK.ne']
    rw [e]
    exact continuous_out hR hD h hK _

/-- The momenta after the collision can be measured in the total and the relative momentum together. -/
lemma stronglyMeasurable_out : StronglyMeasurable (Function.uncurry fun P K => L.outMomenta (φ P) K) := by
  refine stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable (continuous_out_point hR hD h) fun P => ?_
  · refine (measurable_of_continuousOn_compl_singleton 0 fun K hK => ?_).stronglyMeasurable
    have hK' : 0 < ‖K‖ := norm_pos_iff.2 hK
    obtain ⟨k₁, k₂, χ, hχp, -, hχ⟩ := exists_packet_near (L := L) (continuous_slice h P) hK'
    have cχ := (isPacket_outMomenta hR hD hχp).continuous
    refine (cχ.continuousAt.congr ?_).continuousWithinAt
    have n1 : ∀ᶠ K' in 𝓝 K, ‖K'‖ ∈ Ioo (‖K‖ / 2) (2 * ‖K‖) :=
      continuous_norm.continuousAt.eventually (Ioo_mem_nhds (by linarith) (by linarith))
    filter_upwards [n1] with K' h1
    exact (hχ K' ⟨h1.1.le, h1.2.le⟩).2.1

lemma measurable_out_sq (s r : Space3) : Measurable fun y : Space3 × Space3 => ‖L.outMomenta (φ (y.1 + s)) (r + y.2)‖ ^ 2 := by
  obtain ⟨G, hG⟩ : ∃ G : Space3 → Space3 → ℂ, ∀ P K, G P K = L.outMomenta (φ P) K := ⟨_, fun _ _ => rfl⟩
  have sm := (stronglyMeasurable_out hR hD h).measurable
  simp only [← hG] at sm ⊢
  have a1 : Measurable fun y : Space3 × Space3 => (y.1 + s, r + y.2) := by fun_prop
  have b1 : Measurable fun y : Space3 × Space3 => G (y.1 + s) (r + y.2) := sm.comp a1
  exact b1.norm.pow_const 2

/-- **The number of crossed pairs in a small selection**, from a bound for each offset. -/
lemma crossCount_le (W : Set Space3) (p p' : Space3) {η Z : ℝ} (hZ : ∀ x : Space3, ‖x‖ < η →
      ∫ P in W, (‖L.outMomenta (φ (P - (p' - p))) (crossPoint M p p' + x)‖ ^ 2 + ‖L.outMomenta (φ (P + (p' - p))) (crossPoint M p' p + x)‖ ^ 2) ≤ Z) :
    crossCount M W (Metric.ball 0 η) p p' (fun P => L.outMomenta (φ P)) ≤ volume.real (Metric.ball (0 : Space3) η) * Z := by
  obtain ⟨F, hF⟩ : ∃ F : Space3 → SquareIntegrable, F = fun P => (h.memLp P).toLp (φ P) := ⟨_, rfl⟩
  have cF : Continuous F := by rw [hF]; exact h.cont_toLp
  have hF2 : Integrable fun P => ‖F P‖ ^ 2 := by rw [hF]; simpa only [norm_toLp_sq] using h.sq
  have cS : Continuous fun P => scatteringOperator hR hD (F P) := (scatteringOperator hR hD).continuous.comp cF
  have hS2 : Integrable fun P => ‖scatteringOperator hR hD (F P)‖ ^ 2 := by simpa only [LinearIsometryEquiv.norm_map] using hF2
  have eS : ∀ P, (scatteringOperator hR hD (F P) : Space3 → ℂ) =ᵐ[volume] L.outMomenta (φ P) := fun P => by
    rw [hF]; exact scatteringOperator_continuous hR hD (continuous_slice h P) (h.memLp P)
  have mo : ∀ P, MemLp (L.outMomenta (φ P)) 2 := fun P => (Lp.memLp (scatteringOperator hR hD (F P))).ae_eq (eS P)
  obtain ⟨V, hV⟩ : ∃ V, V = Metric.ball (0 : Space3) η := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : Space3 × Space3 → ℝ, f = fun y => ‖L.outMomenta (φ (y.1 - (p' - p))) (crossPoint M p p' + y.2)‖ ^ 2 +
    ‖L.outMomenta (φ (y.1 + (p' - p))) (crossPoint M p' p + y.2)‖ ^ 2 := ⟨_, rfl⟩
  have mf : Measurable f := by rw [hf]; simp only [sub_eq_add_neg]; exact (measurable_out_sq hR hD h _ _).add (measurable_out_sq hR hD h _ _)
  have f0 : ∀ y, 0 ≤ f y := fun y => by rw [hf]; exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  have ef : ∀ P x, f (P, x) = ‖L.outMomenta (φ (P - (p' - p))) (crossPoint M p p' + x)‖ ^ 2 +
      ‖L.outMomenta (φ (P + (p' - p))) (crossPoint M p' p + x)‖ ^ 2 := fun P x => by rw [hf]
  clear hf
  have s1 : ∀ P r : Space3, Integrable (fun x => ‖L.outMomenta (φ P) (r + x)‖ ^ 2) (volume.restrict V) := fun P r =>
    (memLp_sel V (mo P) r).integrable_norm_pow two_ne_zero
  have sl : ∀ P, Integrable (fun x => f (P, x)) (volume.restrict V) := fun P => by
    simp only [ef]
    exact (s1 (P - (p' - p)) (crossPoint M p p')).add (s1 (P + (p' - p)) (crossPoint M p' p))
  have hall : Integrable (fun P => ∫ x in V, f (P, x)) (volume.restrict W) := by
    have j1 : Integrable (fun P => selWeight (crossPoint M p p') (crossPoint M p p') V (scatteringOperator hR hD (F (P - (p' - p)))))
        (volume.restrict W) := (integrable_sel (ρ := volume.restrict W) (cS.comp (continuous_id.sub continuous_const))
      (hS2.comp_sub_right (p' - p)).restrict (crossPoint M p p') (crossPoint M p p') V).2
    have j2 : Integrable (fun P => selWeight (crossPoint M p' p) (crossPoint M p' p) V (scatteringOperator hR hD (F (P + (p' - p)))))
        (volume.restrict W) := (integrable_sel (ρ := volume.restrict W) (cS.comp (continuous_id.add continuous_const))
      (hS2.comp_add_right (p' - p)).restrict (crossPoint M p' p) (crossPoint M p' p) V).2
    refine ((j1.div_const 2).add (j2.div_const 2)).congr (ae_of_all _ fun P => ?_)
    have s : ∀ (P r : Space3), selWeight r r V (scatteringOperator hR hD (F P)) / 2 = ∫ x in V, ‖L.outMomenta (φ P) (r + x)‖ ^ 2 := fun P r => by
      rw [(sel_congr r r V (eS P)).2, selWeight, branchWeight, integral_add (s1 P r) (s1 P r)]; ring
    simp only [Pi.add_apply, ef]
    rw [s, s]
    exact (integral_add (s1 (P - (p' - p)) (crossPoint M p p')) (s1 (P + (p' - p)) (crossPoint M p' p))).symm
  have hp : Integrable f ((volume.restrict W).prod (volume.restrict V)) := by
    refine (integrable_prod_iff mf.aestronglyMeasurable).2 ⟨ae_of_all _ sl, ?_⟩
    simpa only [Real.norm_of_nonneg (f0 _)] using hall
  have e1 : crossCount M W V p p' (fun P => L.outMomenta (φ P)) = ∫ x in V, ∫ P in W, f (P, x) := by
    rw [← integral_integral_swap (f := fun P x => f (P, x)) hp, crossCount]
    simp only [ef]
  rw [← hV, e1]
  have fin : volume V ≠ ⊤ := by rw [hV]; exact measure_ball_lt_top.ne
  have h2 : ∫ x in V, ∫ P in W, f (P, x) ≤ ∫ _x in V, Z := by
    refine setIntegral_mono_on hp.integral_prod_right (integrableOn_const fin) (by rw [hV]; exact Metric.isOpen_ball.measurableSet)
      fun x hx => ?_
    rw [hV] at hx
    have := hZ x (mem_ball_zero_iff.1 hx)
    simp only [ef]; exact this
  rwa [setIntegral_const, smul_eq_mul] at h2

/-- **Small selections, real pulses and every pair that the detectors see.** `Z` bounds the number of crossed pairs with offsets near
zero, as the two branch weights count the Bell pairs. The selections do hold some Bell pairs. One time holds for all beams
whose price is at most `q` for the pairs in the window. -/
theorem window_pair_chsh {b : Space3 → ℝ} (hb2 : Integrable fun P => b P ^ 2) (hφ : ∀ P K, ‖φ P K‖ ≤ b P) (P₀ : Space3) {W : Set Space3} (hW : MeasurableSet W)
    {k κ σ τ : ℝ} (hk : 0 < k) (hκ : 0 < κ) (hσ : 0 < σ) (hτ : 0 < τ) {n n' : Direction} {q : Space3 → ℝ} (cq : Continuous q) (q0 : ∀ P, 0 ≤ q P)
    (hq2 : IntegrableOn (fun P => q P * ∫ K, ‖φ P K‖ ^ 2) W) (hqb : IntegrableOn (fun P => q P * b P ^ 2) W) {r : ℝ} (hr : 0 < r)
    {T₁ T₂ : ℝ} (χ : ℝ)
    (h0 : 0 < branchWeight (volume.restrict W) (fun P => L.outMomenta (φ P) (k • (n : Space3))) fun P => L.outMomenta (φ P) (k • (n' : Space3)))
    {Z : ℝ} (hZ : ∀ ζ > (0 : ℝ), ∃ r > (0 : ℝ), ∀ x : Space3, ‖x‖ < r →
      ∫ P in W, (‖L.outMomenta (φ (P - (k • (n' : Space3) - k • (n : Space3)))) (crossPoint M (k • (n : Space3)) (k • (n' : Space3)) + x)‖ ^ 2 +
        ‖L.outMomenta (φ (P + (k • (n' : Space3) - k • (n : Space3)))) (crossPoint M (k • (n' : Space3)) (k • (n : Space3)) + x)‖ ^ 2) ≤ Z + ζ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ η₀ > (0 : ℝ), ∀ η ∈ Ioo 0 η₀, 0 < (∫ P in W, selWeight (k • (n : Space3)) (k • (n' : Space3)) (Metric.ball 0 η) (L.outMomenta (φ P))) ∧ ∃ α : ℝ, ∀ᶠ t in atTop, ∀ B : PulseSequence M, B.phase = χ →
      (∀ P ∈ W, ∀ x : Space3, ‖x‖ < r → ∃ c, B.PriceAt P₀ (k • (n : Space3)) (k • (n' : Space3)) P x κ c ∧ (1 + τ) * c +
        turnPrice κ σ (M.flightTurn T₁ T₂ P₀ (k • (n' : Space3) - k • (n : Space3)) P x) ≤ q P) →
      2 * Real.sqrt 2 * ((1 + (κ + σ + κ * σ)) * visibility (volume.restrict W) (fun P => L.outMomenta (φ P) (k • (n : Space3)))
          (fun P => L.outMomenta (φ P) (k • (n' : Space3))) - (κ + σ + κ * σ)) -
        (∫ P in W, q P * (‖L.outMomenta (φ P) (k • (n : Space3))‖ ^ 2 + ‖L.outMomenta (φ P) (k • (n' : Space3))‖ ^ 2)) /
          branchWeight (volume.restrict W) (fun P => L.outMomenta (φ P) (k • (n : Space3))) (fun P => L.outMomenta (φ P) (k • (n' : Space3))) -
        (4 + 16 / τ + 2 * Real.sqrt 2) * (Z / branchWeight (volume.restrict W) (fun P => L.outMomenta (φ P) (k • (n : Space3)))
          (fun P => L.outMomenta (φ P) (k • (n' : Space3)))) - δ <
        windowCHSH M B W P₀ t T₁ T₂ (fun P => flight hR hD M.c_pos t ((h.memLp P).toLp (φ P))) (k • (n : Space3)) (k • (n' : Space3))
          (Metric.ball 0 η) α (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) := by
  obtain ⟨p, hp⟩ : ∃ p, p = k • (n : Space3) := ⟨_, rfl⟩
  obtain ⟨p', hp'⟩ : ∃ p, p = k • (n' : Space3) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : Space3 → SquareIntegrable, F = fun P => (h.memLp P).toLp (φ P) := ⟨_, rfl⟩
  have cF : Continuous F := by rw [hF]; exact h.cont_toLp
  have hF2 : Integrable (fun P => ‖F P‖ ^ 2) := by rw [hF]; simpa only [norm_toLp_sq] using h.sq
  have hFq : IntegrableOn (fun P => q P * ‖F P‖ ^ 2) W := by rw [hF]; simpa only [norm_toLp_sq] using hq2
  have eS : ∀ P (B : Set Space3), selOverlap p p' B (scatteringOperator hR hD (F P)) = selOverlap p p' B (L.outMomenta (φ P)) ∧
      selWeight p p' B (scatteringOperator hR hD (F P)) = selWeight p p' B (L.outMomenta (φ P)) := fun P B => by
    rw [hF]
    exact sel_congr p p' B (scatteringOperator_continuous hR hD (continuous_slice h P) (h.memLp P))
  obtain ⟨t1, t2⟩ := tendsto_sel_ball hR hD (h.restrict W) hk n n' (q := fun _ => 1) continuous_const (fun _ => zero_le_one)
    (by simpa only [one_mul] using hb2.restrict) hφ
  have t3 := (tendsto_sel_ball hR hD (h.restrict W) hk n n' cq q0 hqb hφ).2
  simp only [Complex.ofReal_one, one_mul, ← hp, ← hp'] at t1 t2 t3
  rw [← hp, ← hp'] at h0 hZ ⊢
  have h0' : 0 < ∫ P in W, (‖L.outMomenta (φ P) p‖ ^ 2 + ‖L.outMomenta (φ P) p'‖ ^ 2) := h0
  obtain ⟨w, hw⟩ : ∃ w, w = ∫ P in W, (‖L.outMomenta (φ P) p‖ ^ 2 + ‖L.outMomenta (φ P) p'‖ ^ 2) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = 4 + 16 / τ + 2 * Real.sqrt 2 := ⟨_, rfl⟩
  have C0 : 0 < C := by rw [hC]; positivity
  have hw0 : 0 < w := by rw [hw]; exact h0'
  obtain ⟨r', hr', hZr⟩ := hZ (δ * w / (2 * C)) (by positivity)
  have t4 := (((((t1.norm.const_mul 2).div t2 h0'.ne').const_mul (1 + (κ + σ + κ * σ))).sub_const (κ + σ + κ * σ)).const_mul (2 * Real.sqrt 2)).sub
    (t3.div t2 h0'.ne') |>.sub (((tendsto_const_nhds (x := Z + δ * w / (2 * C))).div t2 h0'.ne').const_mul C)
  have near : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η ∧ η < min r r' := Ioo_mem_nhdsGT (lt_min hr hr')
  have eC : C * ((Z + δ * w / (2 * C)) / w) = C * (Z / w) + δ / 2 := by field_simp
  obtain ⟨η₀, hη₀, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (((t4.eventually (lt_mem_nhds (sub_lt_self _ (half_pos hδ)))).and (t2.eventually (lt_mem_nhds h0'))).and near)
  refine ⟨η₀, hη₀, fun η hη => ?_⟩
  obtain ⟨⟨h4, h5⟩, h6⟩ := hs hη
  have hv : 0 < volume.real (Metric.ball (0 : Space3) η) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos _ _ h6.1).ne' measure_ball_lt_top.ne
  simp only [Pi.div_apply] at h4 h5
  rw [← hw, eC, norm_smul, norm_inv, Real.norm_of_nonneg hv.le, smul_eq_mul, smul_eq_mul, mul_left_comm 2,
    mul_div_mul_left _ _ (inv_ne_zero hv.ne'), mul_div_mul_left _ _ (inv_ne_zero hv.ne')] at h4
  rw [smul_eq_mul] at h5
  have h5' := pos_of_mul_pos_right h5 (inv_nonneg.2 hv.le)
  have hc := crossCount_le hR hD M h W p p' (η := η) (Z := Z + δ * w / (2 * C)) fun x hx => hZr x (hx.trans (h6.2.trans_le (min_le_right _ _)))
  have hc' : C * (crossCount M W (Metric.ball 0 η) p p' (fun P => L.outMomenta (φ P)) /
      ∫ P in W, selWeight p p' (Metric.ball 0 η) (L.outMomenta (φ P))) ≤
        C * ((Z + δ * w / (2 * C)) / ((volume.real (Metric.ball (0 : Space3) η))⁻¹ * ∫ P in W, selWeight p p' (Metric.ball 0 η) (L.outMomenta (φ P)))) := by
    refine mul_le_mul_of_nonneg_left ?_ C0.le
    rw [div_le_div_iff₀ h5' h5]
    have := mul_le_mul_of_nonneg_right hc (mul_nonneg (inv_nonneg.2 hv.le) h5'.le)
    refine this.trans (le_of_eq ?_)
    field_simp
  have eX : crossCount M W (Metric.ball 0 η) p p' (fun P => scatteringOperator hR hD (F P)) =
      crossCount M W (Metric.ball 0 η) p p' (fun P => L.outMomenta (φ P)) := crossCount_congr M (fun P => by
    rw [hF]; exact scatteringOperator_continuous hR hD (continuous_slice h P) (h.memLp P)) _ _ _ _
  have key := eventually_window_chsh hR hD M cF P₀ p p' (W := W) (V := Metric.ball 0 η) hW Metric.isOpen_ball.measurableSet hF2 hκ hσ hτ cq q0 hFq
    (T₁ := T₁) (T₂ := T₂) χ
    (by simp only [fun P => (eS P (Metric.ball 0 η)).2]; exact h5')
    (S := 2 * Real.sqrt 2 * ((1 + (κ + σ + κ * σ)) * visibility (volume.restrict W) (fun P => L.outMomenta (φ P) p) (fun P => L.outMomenta (φ P) p') - (κ + σ + κ * σ)) -
        (∫ P in W, q P * (‖L.outMomenta (φ P) p‖ ^ 2 + ‖L.outMomenta (φ P) p'‖ ^ 2)) /
          branchWeight (volume.restrict W) (fun P => L.outMomenta (φ P) p) (fun P => L.outMomenta (φ P) p') -
        C * (Z / branchWeight (volume.restrict W) (fun P => L.outMomenta (φ P) p) (fun P => L.outMomenta (φ P) p')) - δ)
    (by
      rw [eX, ← hC]
      simp only [fun P => (eS P (Metric.ball 0 η)).2, fun P => (eS P (Metric.ball 0 η)).1]
      have ew : branchWeight (volume.restrict W) (fun P => L.outMomenta (φ P) p) (fun P => L.outMomenta (φ P) p') = w := by rw [hw]; rfl
      have ev : visibility (volume.restrict W) (fun P => L.outMomenta (φ P) p) (fun P => L.outMomenta (φ P) p') =
          2 * ‖∫ P in W, conj (L.outMomenta (φ P) p) * L.outMomenta (φ P) p'‖ / w := by rw [hw]; rfl
      rw [ew, ev]
      linarith)
  rw [hF] at key
  rw [← hC]
  obtain ⟨α, hα⟩ := key
  exact ⟨h5', α, hα.mono fun t ht B hB hq => ht B hB fun P hP x hx =>
    hq P hP x ((mem_ball_zero_iff.1 hx).trans (h6.2.trans_le (min_le_left _ _)))⟩

end Small

end LongTail

end PhyslibColdAtoms.Scattering
