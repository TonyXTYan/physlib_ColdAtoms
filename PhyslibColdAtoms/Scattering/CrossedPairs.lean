/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.PulsedCollision

/-!
# Pairs in all four combinations of the selected momenta

## Overview

Each atom is found in one of two momenta: the first in `p` or `p'`, the second in `-p` or `-p'`. A Bell pair has the amplitudes `u` for
`(p, -p)` and `w` for `(p', -p')`. A real wave also has some amplitude `v` for `(p, -p')` and `v'` for `(p', -p)`. These crossed pairs
hit the detectors too, so they count.

## Key results

* `corr_fourPair` : the correlation of all four amplitudes, for any two pulses.
* `abs_corr_four_sub_le` : what the crossed pairs change in it. **Without a bias of the pulses the two kinds of pairs don't interfere.**
* `chsh_four_ge` : the same for the CHSH sum.
* `bias_atomPulses_le`, `turnPrice`, `four_point_ge` : **the CHSH sum of one momentum of the atoms with real pulses**, also with two
  delays of the splitting pulses.

## Hypotheses

Those of `PulsedCollision`, without the ones that the pair is found only in `(p, -p)` and `(p', -p')` and that the times of flight
before and after the mirror pulse are equal.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Bragg
open scoped ComplexConjugate Topology

/-! ## A. The correlation of four amplitudes -/

/-- A pair with the amplitudes `u` for `(p, -p)`, `v` for `(p, -p')`, `v'` for `(p', -p)` and `w` for `(p', -p')`. -/
def fourPair (u v v' w : ℂ) : PairState := fun ij => !![u, v; v', w] ij.1 ij.2

section Four

variable {U V : Matrix (Fin 2) (Fin 2) ℂ}

lemma outProb_fourPair (U V : Matrix (Fin 2) (Fin 2) ℂ) (u v v' w : ℂ) (i j : Fin 2) : outProb U V (fourPair u v v' w) i j =
    Complex.normSq (U i 0 * V j 0 * u + U i 0 * V j 1 * v + U i 1 * V j 0 * v' + U i 1 * V j 1 * w) := by
  rw [outProb]
  congr 1
  simp [Matrix.mulVec, dotProduct, fourPair, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply]
  ring

/-- The four outcomes add up to the weight. -/
lemma sum_outProb_four (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin 2) ℂ) (u v v' w : ℂ) :
    outProb U V (fourPair u v v' w) 0 0 + outProb U V (fourPair u v v' w) 0 1 + outProb U V (fourPair u v v' w) 1 0 +
      outProb U V (fourPair u v v' w) 1 1 = (‖u‖ ^ 2 + ‖w‖ ^ 2) + (‖v‖ ^ 2 + ‖v'‖ ^ 2) := by
  obtain ⟨a1, a2, -, a4⟩ := column_facts hU
  obtain ⟨b1, b2, -, b4⟩ := column_facts hV
  have a5 := congrArg conj a4
  have b5 := congrArg conj b4
  rw [← Complex.ofReal_inj] at a1 a2 b1 b2 ⊢
  simp only [outProb_fourPair, ← Complex.normSq_eq_norm_sq]
  push_cast at a1 a2 b1 b2 ⊢
  simp only [← Complex.mul_conj, map_add, map_mul, Complex.conj_conj, map_zero] at *
  generalize U 0 0 = A at *
  generalize U 0 1 = B at *
  generalize U 1 0 = C at *
  generalize U 1 1 = E at *
  generalize V 0 0 = A' at *
  generalize V 0 1 = B' at *
  generalize V 1 0 = C' at *
  generalize V 1 1 = E' at *
  linear_combination (u * conj u * (A' * conj A' + C' * conj C') + v * conj v * (B' * conj B' + E' * conj E') +
      u * conj v * (A' * conj B' + C' * conj E') + v * conj u * (conj A' * B' + conj C' * E')) * a1 +
    (v' * conj v' * (A' * conj A' + C' * conj C') + w * conj w * (B' * conj B' + E' * conj E') +
      v' * conj w * (A' * conj B' + C' * conj E') + w * conj v' * (conj A' * B' + conj C' * E')) * a2 +
    (conj u * v' * (A' * conj A' + C' * conj C') + conj v * w * (B' * conj B' + E' * conj E') +
      conj v * v' * (A' * conj B' + C' * conj E') + conj u * w * (conj A' * B' + conj C' * E')) * a4 +
    (u * conj v' * (A' * conj A' + C' * conj C') + v * conj w * (B' * conj B' + E' * conj E') +
      u * conj w * (A' * conj B' + C' * conj E') + v * conj v' * (conj A' * B' + conj C' * E')) * a5 +
    (u * conj u + v' * conj v') * b1 + (v * conj v + w * conj w) * b2 + (u * conj v + v' * conj w) * b5 + (v * conj u + w * conj v') * b4

/-- **The correlation of all four amplitudes.** The first term is the one without crossed pairs. -/
theorem corr_fourPair (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin 2) ℂ) (u v v' w : ℂ) :
    corr (outProb U V (fourPair u v v' w)) = pointCorr U V u w -
        (pulseBias U * pulseBias V * (‖v‖ ^ 2 + ‖v'‖ ^ 2) - 2 * (pulseTurn U * conj (pulseTurn V) * (conj v * v')).re) +
      2 * (pulseBias U * (pulseTurn V * (conj u * v) - pulseTurn V * (conj v' * w)) +
        pulseBias V * (pulseTurn U * (conj u * v') - pulseTurn U * (conj v * w))).re := by
  obtain ⟨a1, a2, a3, -⟩ := column_facts hU
  obtain ⟨b1, b2, b3, -⟩ := column_facts hV
  have hA : Complex.normSq (U 0 1) - Complex.normSq (U 1 1) = -pulseBias U := by rw [pulseBias]; linarith
  have hB : Complex.normSq (V 0 1) - Complex.normSq (V 1 1) = -pulseBias V := by rw [pulseBias]; linarith
  have hA' : (Complex.normSq (U 0 1) : ℂ) - Complex.normSq (U 1 1) = -(pulseBias U : ℂ) := by exact_mod_cast hA
  have hB' : (Complex.normSq (V 0 1) : ℂ) - Complex.normSq (V 1 1) = -(pulseBias V : ℂ) := by exact_mod_cast hB
  have kA : (pulseBias U : ℂ) = Complex.normSq (U 0 0) - Complex.normSq (U 1 0) := by rw [pulseBias]; push_cast; ring
  have kB : (pulseBias V : ℂ) = Complex.normSq (V 0 0) - Complex.normSq (V 1 0) := by rw [pulseBias]; push_cast; ring
  have tA : pulseTurn U = conj (U 0 0) * U 0 1 - conj (U 1 0) * U 1 1 := rfl
  have tB : pulseTurn V = conj (V 0 0) * V 0 1 - conj (V 1 0) * V 1 1 := rfl
  have tA' := congrArg conj tA
  have tB' := congrArg conj tB
  have e : ∀ z : ℂ, ((2 * z.re : ℝ) : ℂ) = z + conj z := fun z => by rw [Complex.add_conj]
  rw [← Complex.ofReal_inj, pointCorr, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_sub, e, e, e, corr]
  simp only [outProb_fourPair, ← Complex.normSq_eq_norm_sq]
  push_cast
  simp only [← Complex.mul_conj, map_add, map_sub, map_mul, Complex.conj_conj, Complex.conj_ofReal] at *
  generalize pulseTurn U = t at *
  generalize pulseTurn V = t' at *
  generalize (pulseBias U : ℂ) = b at *
  generalize (pulseBias V : ℂ) = b' at *
  generalize U 0 0 = A at *
  generalize U 0 1 = B at *
  generalize U 1 0 = C at *
  generalize U 1 1 = E at *
  generalize V 0 0 = A' at *
  generalize V 0 1 = B' at *
  generalize V 1 0 = C' at *
  generalize V 1 1 = E' at *
  -- the second pulse for fixed amplitudes of the first atom, then the first pulse
  have step : ∀ x y x' y' : ℂ, x * y * (A' * conj A' - C' * conj C') + x * y' * (conj B' * A' - conj E' * C') +
      x' * y * (B' * conj A' - E' * conj C') + x' * y' * (B' * conj B' - E' * conj E') =
        (x * y - x' * y') * b' + x * y' * conj t' + x' * y * t' := fun x y x' y' => by
    rw [tB']; rw [tB]; linear_combination (-(x * y)) * kB + x' * y' * hB'
  have r1 := step (A * u + B * v') (conj A * conj u + conj B * conj v') (A * v + B * w) (conj A * conj v + conj B * conj w)
  have r2 := step (C * u + E * v') (conj C * conj u + conj E * conj v') (C * v + E * w) (conj C * conj v + conj E * conj w)
  have step' : ∀ x y x' y' : ℂ, x * y * (A * conj A - C * conj C) + x * y' * (conj B * A - conj E * C) +
      x' * y * (B * conj A - E * conj C) + x' * y' * (B * conj B - E * conj E) = (x * y - x' * y') * b + x * y' * conj t + x' * y * t :=
    fun x y x' y' => by rw [tA']; rw [tA]; linear_combination (-(x * y)) * kA + x' * y' * hA'
  linear_combination r1 - r2 + b' * step' u (conj u) v' (conj v') - b' * step' v (conj v) w (conj w) +
    conj t' * step' u (conj v) v' (conj w) + t' * step' v (conj u) w (conj v')

lemma cauchy_two (a b c d : ℝ) : a * c + b * d ≤ Real.sqrt (a ^ 2 + b ^ 2) * Real.sqrt (c ^ 2 + d ^ 2) := by
  rw [← Real.sqrt_mul (by positivity)]
  exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (a * d - b * c)])

/-- **What the crossed pairs change in the correlation**: at most their number, and twice the bias of the pulses times the
two amplitudes. -/
theorem abs_corr_four_sub_le (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin 2) ℂ) (u v v' w : ℂ) :
    |corr (outProb U V (fourPair u v v' w)) - pointCorr U V u w| ≤ (‖v‖ ^ 2 + ‖v'‖ ^ 2) +
      2 * ((|pulseBias U| + |pulseBias V|) * (Real.sqrt (‖u‖ ^ 2 + ‖w‖ ^ 2) * Real.sqrt (‖v‖ ^ 2 + ‖v'‖ ^ 2))) := by
  obtain ⟨X, hX⟩ : ∃ X, X = Real.sqrt (‖u‖ ^ 2 + ‖w‖ ^ 2) * Real.sqrt (‖v‖ ^ 2 + ‖v'‖ ^ 2) := ⟨_, rfl⟩
  have tU := norm_turn_le hU
  have tV := norm_turn_le hV
  have nU := normSq_turn_add hU
  have nV := normSq_turn_add hV
  rw [Complex.normSq_eq_norm_sq] at nU nV
  have c1 : |pulseBias U * pulseBias V * (‖v‖ ^ 2 + ‖v'‖ ^ 2) - 2 * (pulseTurn U * conj (pulseTurn V) * (conj v * v')).re| ≤
      ‖v‖ ^ 2 + ‖v'‖ ^ 2 := by
    have h1 : |(pulseTurn U * conj (pulseTurn V) * (conj v * v')).re| ≤ ‖pulseTurn U‖ * ‖pulseTurn V‖ * (‖v‖ * ‖v'‖) := by
      refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
      rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj]
    have h2 : |pulseBias U * pulseBias V| + ‖pulseTurn U‖ * ‖pulseTurn V‖ ≤ 1 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|pulseBias U| - |pulseBias V|), sq_nonneg (‖pulseTurn U‖ - ‖pulseTurn V‖), sq_abs (pulseBias U),
        sq_abs (pulseBias V)]
    have h3 : 2 * (‖v‖ * ‖v'‖) ≤ ‖v‖ ^ 2 + ‖v'‖ ^ 2 := by nlinarith [sq_nonneg (‖v‖ - ‖v'‖)]
    have h4 : 0 ≤ ‖v‖ ^ 2 + ‖v'‖ ^ 2 := by positivity
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg h4, abs_mul (2 : ℝ), abs_two]
    have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ ‖pulseTurn U‖ * ‖pulseTurn V‖)
    have h6 := mul_le_mul_of_nonneg_right h2 h4
    linarith
  have half : ∀ {t : ℂ} (b : ℝ) (x y x' y' : ℂ), ‖t‖ ≤ 1 → (‖x‖ * ‖y‖ + ‖x'‖ * ‖y'‖ ≤ X) → ∀ s : ℂ, ‖s‖ ≤ 1 →
      ‖(b : ℂ) * (t * (conj x * y) - s * (conj y' * x'))‖ ≤ |b| * X := fun b x y x' y' ht hx s hs => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (le_trans ?_ hx)) (abs_nonneg _)
    rw [norm_mul, norm_mul, norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj, mul_comm ‖x'‖]
    exact add_le_add (mul_le_of_le_one_left (by positivity) ht) (mul_le_of_le_one_left (by positivity) hs)
  have c2 : |(pulseBias U * (pulseTurn V * (conj u * v) - pulseTurn V * (conj v' * w)) +
        pulseBias V * (pulseTurn U * (conj u * v') - pulseTurn U * (conj v * w))).re| ≤ (|pulseBias U| + |pulseBias V|) * X := by
    refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
    rw [add_mul]
    refine add_le_add (half _ u v w v' tV ?_ _ tV) (half _ u v' w v tU ?_ _ tU)
    · rw [hX]; exact cauchy_two _ _ _ _
    · rw [hX, add_comm (‖v‖ ^ 2)]; exact cauchy_two _ _ _ _
  rw [corr_fourPair hU hV, ← hX]
  have e : ∀ a b c : ℝ, a - b + 2 * c - a = -b + 2 * c := fun a b c => by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_mul, abs_two]
  linarith

/-- The CHSH sum with crossed pairs, for pulses with a bias of at most `b` together: any part `τ` of the square of the bias can pay for
the interference of the two kinds of pairs. -/
theorem chsh_four_ge {UA UB : ℝ → Matrix (Fin 2) (Fin 2) ℂ} (hA : ∀ φ, UA φ ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hB : ∀ φ, UB φ ∈ Matrix.unitaryGroup (Fin 2) ℂ) {b τ : ℝ} (hb : ∀ φ φ', |pulseBias (UA φ)| + |pulseBias (UB φ')| ≤ b) (hτ : 0 < τ)
    (u v v' w : ℂ) (a₀ a₁ b₀ b₁ : ℝ) :
    bellS (fun φ₁ φ₂ => pointCorr (UA φ₁) (UB φ₂) u w) a₀ a₁ b₀ b₁ - τ * b ^ 2 * (‖u‖ ^ 2 + ‖w‖ ^ 2) -
        (4 + 16 / τ) * (‖v‖ ^ 2 + ‖v'‖ ^ 2) ≤
      bellS (fun φ₁ φ₂ => corr (outProb (UA φ₁) (UB φ₂) (fourPair u v v' w))) a₀ a₁ b₀ b₁ := by
  obtain ⟨x, hx⟩ : ∃ x, x = Real.sqrt (‖u‖ ^ 2 + ‖w‖ ^ 2) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = Real.sqrt (‖v‖ ^ 2 + ‖v'‖ ^ 2) := ⟨_, rfl⟩
  have x0 : 0 ≤ x := by rw [hx]; exact Real.sqrt_nonneg _
  have y0 : 0 ≤ y := by rw [hy]; exact Real.sqrt_nonneg _
  have x2 : ‖u‖ ^ 2 + ‖w‖ ^ 2 = x ^ 2 := by rw [hx, Real.sq_sqrt (by positivity)]
  have y2 : ‖v‖ ^ 2 + ‖v'‖ ^ 2 = y ^ 2 := by rw [hy, Real.sq_sqrt (by positivity)]
  have k : ∀ φ₁ φ₂, |corr (outProb (UA φ₁) (UB φ₂) (fourPair u v v' w)) - pointCorr (UA φ₁) (UB φ₂) u w| ≤ y ^ 2 + 2 * (b * (x * y)) :=
    fun φ₁ φ₂ => by
      have h := abs_corr_four_sub_le (hA φ₁) (hB φ₂) u v v' w
      rw [← hx, ← hy, y2] at h
      have := mul_le_mul_of_nonneg_right (hb φ₁ φ₂) (mul_nonneg x0 y0)
      linarith
  have k1 := (abs_le.1 (k a₀ b₀)).1
  have k2 := (abs_le.1 (k a₀ b₁)).1
  have k3 := (abs_le.1 (k a₁ b₀)).1
  have k4 := (abs_le.1 (k a₁ b₁)).2
  have h1 : 8 * (b * (x * y)) ≤ τ * b ^ 2 * x ^ 2 + 16 / τ * y ^ 2 := by
    have : 0 ≤ (τ * (b * x) - 4 * y) ^ 2 / τ := by positivity
    have e : (τ * (b * x) - 4 * y) ^ 2 / τ = τ * b ^ 2 * x ^ 2 + 16 / τ * y ^ 2 - 8 * (b * (x * y)) := by field_simp; ring
    linarith
  simp only [bellS]
  rw [x2, y2]
  linarith

end Four

/-! ## B. Real pulses -/

/-- The bias after a mirror pulse, a flight and a splitting pulse. -/
lemma bias_atomPulses_le {Ω Ω' : ℝ} (hΩ : 0 < Ω) (hΩ' : 0 < Ω') (χ Δ : ℝ) {d₀ d₁ : ℂ} (h₀ : ‖d₀‖ = 1) (h₁ : ‖d₁‖ = 1) (φ : ℝ) :
    |pulseBias (atomPulses Ω Ω' χ Δ d₀ d₁ φ)| ≤ (Δ / Ω) ^ 2 + 2 * |Δ / Ω'| := by
  obtain ⟨ζ, hζ, hm⟩ := mirror_facts hΩ' Δ χ h₀ h₁
  have h := bias_mul_le (pulse_mem_unitaryGroup (Ω := Ω) (Δ := Δ) φ (Real.pi / (2 * Ω)) (by positivity)) hm
  have e : Ω * (Real.pi / (2 * Ω)) = Real.pi / 2 := by have := hΩ.ne'; field_simp
  rw [bias_pulse_eq hΩ, e, abs_of_nonneg (rotB_nonneg _)] at h
  rw [atomPulses]
  linarith [rotB_le (Δ / Ω)]

/-- What a turn of the phase by `θ` costs a pair, for the share `σ` of it that goes to the contrast. -/
noncomputable def turnPrice (κ σ θ : ℝ) : ℝ := Real.sqrt 2 * (1 + κ) * (1 + 1 / σ) * θ ^ 2

/-- **One momentum of the atoms**: the CHSH sum with real pulses and all four combinations of momenta. The factor `1 + τ` on the price
of the pulses pays for the interference with the crossed pairs. The splitting pulses come `T₁` and `T₂` too late, and `σ` shares the turn of
the phase between the contrast and `turnPrice`. -/
theorem four_point_ge (M : TwoMasses) (B : BraggLasers) (P₀ p p' : Space3) (t T₁ T₂ : ℝ) {κ σ τ : ℝ} (hκ : 0 < κ) (hσ : 0 < σ) (hτ : 0 < τ) (P x : Space3)
    (u v v' w : ℂ) (α : ℝ) :
    2 * Real.sqrt 2 * ((1 + (κ + σ + κ * σ)) * (2 * (ph (α + M.flightPhase T₁ T₂ P₀ p p') * (ph (-(2 * (B.phase₁ + B.phase₂))) *
        (conj (conj (energyPhase M.c t ‖p + x‖) * u) * (conj (energyPhase M.c t ‖p' + x‖) * w)))).re) -
          (κ + σ + κ * σ) * (‖u‖ ^ 2 + ‖w‖ ^ 2)) -
        ((1 + τ) * pairPrice M B κ P₀ (p' - p) P x + turnPrice κ σ (M.flightTurn T₁ T₂ P₀ (p' - p) P x)) * (‖u‖ ^ 2 + ‖w‖ ^ 2) - (4 + 16 / τ) * (‖v‖ ^ 2 + ‖v'‖ ^ 2) ≤
      bellS (fun φ₁ φ₂ => corr (outProb (pulses₁ M B P₀ p p' (t + T₁) φ₁ P x) (pulses₂ M B P₀ p p' (t + T₂) φ₂ P x) (fourPair u v v' w))) α
        (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) := by
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = M.doppler₁ P₀ (p' - p) P x := ⟨_, rfl⟩
  obtain ⟨Δ', hΔ'⟩ : ∃ Δ, Δ = M.doppler₂ P₀ (p' - p) P x := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ((Δ / B.split₁) ^ 2 + 2 * |Δ / B.mirror₁|) + ((Δ' / B.split₂) ^ 2 + 2 * |Δ' / B.mirror₂|) := ⟨_, rfl⟩
  have k1 := pulses_point_delay M B P₀ p p' t T₁ T₂ hκ P x u w α
  have k2 := chsh_four_ge (UA := fun φ => pulses₁ M B P₀ p p' (t + T₁) φ P x) (UB := fun φ => pulses₂ M B P₀ p p' (t + T₂) φ P x) (b := b)
    (fun φ => (pulses_mem M B P₀ p p' (t + T₁) φ P x).1) (fun φ => (pulses_mem M B P₀ p p' (t + T₂) φ P x).2) (fun φ φ' => by
      rw [hb, hΔ, hΔ']
      exact add_le_add (bias_atomPulses_le B.split₁_pos B.mirror₁_pos _ _ (norm_energyPhase _ _ _) (norm_energyPhase _ _ _) _)
        (bias_atomPulses_le B.split₂_pos B.mirror₂_pos _ _ (norm_energyPhase _ _ _) (norm_energyPhase _ _ _) _)) hτ u v v' w α
    (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4)
  have k3 : b ^ 2 ≤ pairPrice M B κ P₀ (p' - p) P x := by
    have s : ∀ a a' : ℝ, (a ^ 2 + 2 * |a'|) ^ 2 ≤ 2 * a ^ 4 + 8 * a' ^ 2 := fun a a' => by
      nlinarith [sq_nonneg (a ^ 2 - 2 * |a'|), sq_abs a']
    have s1 := s (Δ / B.split₁) (Δ / B.mirror₁)
    have s2 := s (Δ' / B.split₂) (Δ' / B.mirror₂)
    have s3 : b ^ 2 ≤ 2 * ((Δ / B.split₁) ^ 2 + 2 * |Δ / B.mirror₁|) ^ 2 + 2 * ((Δ' / B.split₂) ^ 2 + 2 * |Δ' / B.mirror₂|) ^ 2 := by
      rw [hb]; nlinarith [sq_nonneg (((Δ / B.split₁) ^ 2 + 2 * |Δ / B.mirror₁|) - ((Δ' / B.split₂) ^ 2 + 2 * |Δ' / B.mirror₂|))]
    have s4 : 0 ≤ Real.sqrt 2 * (1 + 1 / κ) * (Δ / B.split₁ + Δ' / B.split₂) ^ 2 := by positivity
    rw [pairPrice, pulsePrice, ← hΔ, ← hΔ']
    have : 0 ≤ (Δ / B.split₁) ^ 4 := by positivity
    have : 0 ≤ (Δ' / B.split₂) ^ 4 := by positivity
    have := sq_nonneg (Δ / B.mirror₁)
    have := sq_nonneg (Δ' / B.mirror₂)
    linarith
  have k4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k3 hτ.le) (by positivity : 0 ≤ ‖u‖ ^ 2 + ‖w‖ ^ 2)
  -- the turn of the phase
  obtain ⟨z, hz⟩ : ∃ z, z = ph (-(2 * (B.phase₁ + B.phase₂))) *
    (conj (conj (energyPhase M.c t ‖p + x‖) * u) * (conj (energyPhase M.c t ‖p' + x‖) * w)) := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = M.flightTurn T₁ T₂ P₀ (p' - p) P x := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = M.flightPhase T₁ T₂ P₀ p p' := ⟨_, rfl⟩
  have nz : 2 * ‖ph (α + A) * z‖ ≤ ‖u‖ ^ 2 + ‖w‖ ^ 2 := by
    rw [hz]
    simp only [norm_mul, RCLike.norm_conj, norm_energyPhase, norm_ph, one_mul]
    linarith [sq_nonneg (‖u‖ - ‖w‖)]
  have k5 := mul_le_mul_of_nonneg_left (turn_ge hσ θ nz) (by positivity : 0 ≤ 2 * Real.sqrt 2 * (1 + κ))
  have e1 : ph α * (ph (A + θ) * z) = ph θ * (ph (α + A) * z) := by rw [ph_add, ph_add]; ring
  rw [← hz, ← hA, ← hθ, e1] at k1
  rw [← hz, ← hA, ← hθ, turnPrice]
  clear hz hθ hA nz e1 k3 hb
  linarith

end PhyslibColdAtoms.Scattering
