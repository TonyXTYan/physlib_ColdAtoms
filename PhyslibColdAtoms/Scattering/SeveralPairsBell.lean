/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.CrossedGaussianBell
import PhyslibColdAtoms.Scattering.TrialBell

/-!
# Several colliding pairs in each trial

## Key results

* `LongTail.exists_isWaveOfPair` : the wave of a colliding pair as one function of the momenta of its two atoms.
* `LongTail.trueShare_wave_ge` : the chance to find a pair in the selected momenta.
* `LongTail.eventually_trial` : **a few pairs in each trial are nearly as good as one**, for any detectors and laser phases.
* `SixTail.trial_two_gaussian_near_max` : **`S > 2√2 - δ` from the mean counts of whole trials** for two Gaussian atoms.

## Hypotheses

Those of `TrialBell` and `CrossedGaussianBell`. How few pairs are few enough depends on the size of the selections, and the number given
here is far from the best one. `trialCHSH_ge` has the bound for a known ratio of accidental to true coincidences.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Bragg
open scoped ENNReal Topology ComplexConjugate

namespace LongTail

variable {L : LongTail} {D R : ℝ} (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6) (M : TwoMasses)
  {F : Space3 → SquareIntegrable} (hF : Continuous F)
include hF

/-- **The wave of a colliding pair in the momenta of both atoms exists**, as one function that can be measured in both together. -/
theorem exists_isWaveOfPair (t : ℝ) : ∃ Φ, IsWaveOfPair M t (fun P => flight hR hD M.c_pos t (F P)) Φ := by
  have h3 : M.μ₂ = 1 - M.μ₁ := by linarith [M.μ_add]
  obtain ⟨G, mG, hG⟩ := exists_joint_version ((continuous_settled hR hD M.c_pos t).comp hF)
  refine ⟨fun k₁ k₂ => energyPhase (M.ħ / (2 * M.total)) t ‖k₁ + k₂‖ * (energyPhase M.c t ‖M.μ₂ • k₁ - M.μ₁ • k₂‖ *
    G (k₁ + k₂) (M.μ₂ • k₁ - M.μ₁ • k₂)), ?_, fun P => ?_⟩
  · have c1 : Measurable fun y : Space3 × Space3 => energyPhase (M.ħ / (2 * M.total)) t ‖y.1 + y.2‖ :=
      ((continuous_energyPhase _ _).comp (by fun_prop)).measurable
    have c2 : Measurable fun y : Space3 × Space3 => energyPhase M.c t ‖M.μ₂ • y.1 - M.μ₁ • y.2‖ :=
      ((continuous_energyPhase _ _).comp (by fun_prop)).measurable
    exact c1.mul (c2.mul (mG.comp (by fun_prop : Measurable fun y : Space3 × Space3 => (y.1 + y.2, M.μ₂ • y.1 - M.μ₁ • y.2))))
  · filter_upwards [hG P, (memLp_settled hR hD M.c_pos t (F P)).coeFn_toLp] with K a1 a2
    have e1 : M.μ₁ • P + K + (M.μ₂ • P - K) = P := by rw [h3]; module
    have e2 : M.μ₂ • (M.μ₁ • P + K) - M.μ₁ • (M.μ₂ • P - K) = K := by rw [h3]; module
    have h4 := conj_energyPhase_mul M.c t ‖K‖
    simp only [atomWave, e1, e2]
    rw [a1, Function.comp, settled, a2]
    linear_combination (energyPhase (M.ħ / (2 * M.total)) t ‖P‖ * momenta (flight hR hD M.c_pos t (F P)) K) * h4

variable (hF2 : Integrable fun P => ‖F P‖ ^ 2)
include hF2

omit hF in
/-- Its number of pairs. -/
lemma lintegral_wave {t : ℝ} {Φ : Space3 → Space3 → ℂ} (hΦ : IsWaveOfPair M t (fun P => flight hR hD M.c_pos t (F P)) Φ) :
    ∫⁻ y : Space3 × Space3, density Φ y.1 y.2 = ENNReal.ofReal (∫ P, ‖F P‖ ^ 2) := by
  rw [hΦ.lintegral_eq, ofReal_integral_eq_lintegral_ofReal hF2 (ae_of_all _ fun _ => sq_nonneg _)]
  refine lintegral_congr fun P => ?_
  have m := memLp_settled hR hD M.c_pos t (F P)
  rw [← norm_settled hR hD M.c_pos t (F P), settled, norm_toLp_sq,
    ofReal_integral_eq_lintegral_ofReal (m.integrable_norm_pow two_ne_zero) (ae_of_all _ fun _ => sq_nonneg _)]
  refine lintegral_congr fun K => ?_
  rw [norm_mul, RCLike.norm_conj, norm_energyPhase, one_mul, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The chance to find a pair in one of the four combinations is at least the one for the Bell pairs. -/
lemma trueShare_wave_ge {t : ℝ} {Φ : Space3 → Space3 → ℂ} (hΦ : IsWaveOfPair M t (fun P => flight hR hD M.c_pos t (F P)) Φ) (p p' : Space3)
    {W V : Set Space3} (hW : MeasurableSet W) (hV : MeasurableSet V)
    (hN : 0 < ∫ P, ‖F P‖ ^ 2) : ENNReal.ofReal ((∫ P, ‖F P‖ ^ 2)⁻¹ * ∫ P in W, selWeight p p' V (settled hR hD M.c_pos t (F P))) ≤ trueShare (density Φ) p p' (M.selected W V) := by
  obtain ⟨m, hm⟩ : ∃ m : Space3 → Space3 → ℂ, m = fun P => momenta (flight hR hD M.c_pos t (F P)) := ⟨_, rfl⟩
  have mm : ∀ (r : Space3) P, Integrable (fun x => ‖m P (r + x)‖ ^ 2) (volume.restrict V) := fun r P => by
    rw [hm]; exact (memLp_sel V (memLp_momenta (Lp.memLp _)) r).integrable_norm_pow two_ne_zero
  -- one combination
  have one : ∀ i, momentumLaw (density Φ) (outcomeSet p p' (M.selected W V) i i) = (ENNReal.ofReal (∫ P, ‖F P‖ ^ 2))⁻¹ *
      ∫⁻ P in W, ENNReal.ofReal (∫ x in V, ‖m P (site p p' i + x)‖ ^ 2) := fun i => by
    have mΦ : Measurable fun κ : Space3 × Space3 => ‖Φ (site p p' i + κ.1) (-site p p' i + κ.2)‖ₑ ^ 2 :=
      (hΦ.measurable.comp (by fun_prop : Measurable fun κ : Space3 × Space3 => (site p p' i + κ.1, -site p p' i + κ.2))).eNorm.pow_const 2
    have mS : Measurable fun y : Space3 × Space3 => ‖Φ (site p p' i + (M.split y).1) (-site p p' i + (M.split y).2)‖ₑ ^ 2 :=
      mΦ.comp (measurePreserving_split M).measurable
    rw [law_set p p' (measurableSet_selected M hW hV), lintegral_wave hR hD M hF2 hΦ]
    simp only [density]
    rw [setLIntegral_selected M hW hV mΦ, Measure.volume_eq_prod,
      setLIntegral_prod _ mS.aemeasurable]
    congr 1
    refine lintegral_congr fun P => ?_
    rw [ofReal_integral_eq_lintegral_ofReal (mm _ P) (ae_of_all _ fun _ => sq_nonneg _)]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hΦ.four (site p p' i) (site p p' i) P] with x hx
    have h1 := congrFun hx (0, 0)
    rw [fourState_eq] at h1
    simp only [fourPair, Matrix.of_apply, Matrix.cons_val_zero] at h1
    rw [h1, eNorm_mul, ← ofReal_norm (energyPhase _ _ _), norm_energyPhase, ENNReal.ofReal_one, one_mul, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, hm]
  have eW : ∀ P, ENNReal.ofReal (selWeight p p' V (settled hR hD M.c_pos t (F P))) =
      ENNReal.ofReal (∫ x in V, ‖m P (p + x)‖ ^ 2) + ENNReal.ofReal (∫ x in V, ‖m P (p' + x)‖ ^ 2) := fun P => by
    rw [← ENNReal.ofReal_add (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _), ← integral_add (mm p P) (mm p' P), settled,
      (sel_congr p p' V (memLp_settled hR hD M.c_pos t (F P)).coeFn_toLp).2, selWeight, hm]
    simp only [branchWeight, norm_mul, RCLike.norm_conj, norm_energyPhase, one_mul]
  have cG : Continuous fun P => settled hR hD M.c_pos t (F P) := (continuous_settled hR hD M.c_pos t).comp hF
  have hG2 : Integrable fun P => ‖settled hR hD M.c_pos t (F P)‖ ^ 2 := by simpa only [norm_settled] using hF2
  have iW := (integrable_sel (ρ := volume.restrict W) cG hG2.restrict p p' V).2
  have m1 : Measurable fun P => ENNReal.ofReal (∫ x in V, ‖m P (p + x)‖ ^ 2) := by
    have e : ∀ P, ∫ x in V, ‖m P (p + x)‖ ^ 2 = selWeight p p V (settled hR hD M.c_pos t (F P)) / 2 := fun P => by
      rw [hm]; exact integral_momenta_sel hR hD M.c t M.c_pos (F P) p V
    simp only [e]
    exact (((continuous_sel p p V).2.comp cG).div_const 2).measurable.ennreal_ofReal
  rw [ENNReal.ofReal_mul (inv_nonneg.2 hN.le), ENNReal.ofReal_inv_of_pos hN,
    ofReal_integral_eq_lintegral_ofReal iW (ae_of_all _ fun _ => selWeight_nonneg _ _ _ _)]
  simp only [eW]
  rw [lintegral_add_left m1, mul_add]
  have o0 := one 0
  have o1 := one 1
  simp only [site, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at o0 o1
  rw [← o0, ← o1, trueShare, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  exact add_le_add le_self_add le_add_self

omit hR hD hF hF2 in
/-- Two atoms of different pairs are found in one of the four combinations with a chance of at most four. -/
lemma accidentalShare_le {Φ : Space3 → Space3 → ℂ} [IsProbabilityMeasure (momentumLaw (density Φ))] (p p' : Space3) (E : Set (Space3 × Space3)) :
    accidentalShare (density Φ) p p' E ≤ 4 := by
  have h : ∀ i j, ((momentumLaw (density Φ)).fst.prod (momentumLaw (density Φ)).snd) (outcomeSet p p' E i j) ≤ 1 := fun i j => prob_le_one
  calc accidentalShare (density Φ) p p' E ≤ ∑ _i : Fin 2, ∑ _j : Fin 2, (1 : ℝ≥0∞) := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
    _ = 4 := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num

omit hF hF2 in
/-- The numbers of `eventually_trial`. -/
lemma few_pairs {S s δ r : ℝ} (hs : s < S) (hs4 : s ≤ 4) (hδ : 0 < δ) (hr0 : 0 ≤ r) (hr : r ≤ δ / 8) : s - δ < (S - 4 * r) / (1 + r) := by
  rw [lt_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg hr0 hδ.le, mul_nonneg hr0 (sub_nonneg.2 hs4)]

/-- **A few pairs in each trial are nearly as good as one**, long after the collision, for any laser phases, any efficiencies of the
detectors and any distribution of the number of pairs. -/
theorem eventually_trial {P₀ p p' : Space3} {w η : ℝ} (hq₁ : 2 * (M.μ₁ * w + η) ≤ ‖p' - p‖) (hq₂ : 2 * (M.μ₂ * w + η) ≤ ‖p' - p‖)
    (held : 0 < ∫ P in Metric.ball P₀ w, selWeight p p' (Metric.ball 0 η) (scatteringOperator hR hD (F P))) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g₀ > (0 : ℝ), ∀ᶠ t in atTop, ∀ Φ, IsWaveOfPair M t (fun P => flight hR hD M.c_pos t (F P)) Φ → ∀ ρ : Measure ℕ, meanPairs ρ ≠ 0 →
      meanPairs ρ ≠ ⊤ → meanOthers ρ ≤ ENNReal.ofReal g₀ * meanPairs ρ → ∀ e₁ e₂ : ℝ≥0∞, e₁ ≠ 0 → e₁ ≠ ⊤ → e₂ ≠ 0 → e₂ ≠ ⊤ →
        ∀ (B : PulseSequence M) (T₁ T₂ a₀ a₁ b₀ b₁ s : ℝ), s ≤ 4 → s < windowCHSH M B (Metric.ball P₀ w) P₀ t T₁ T₂ (fun P => flight hR hD M.c_pos t (F P)) p p'
          (Metric.ball 0 η) a₀ a₁ b₀ b₁ → s - δ < trialCHSH M B ρ e₁ e₂ P₀ w η t T₁ T₂ Φ p p' a₀ a₁ b₀ b₁ := by
  obtain ⟨X, hX⟩ : ∃ X, X = ∫ P in Metric.ball P₀ w, selWeight p p' (Metric.ball 0 η) (scatteringOperator hR hD (F P)) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = ∫ P, ‖F P‖ ^ 2 := ⟨_, rfl⟩
  have mW : MeasurableSet (Metric.ball P₀ w) := Metric.isOpen_ball.measurableSet
  have mO : MeasurableSet (Metric.ball (0 : Space3) η) := Metric.isOpen_ball.measurableSet
  rw [← hX] at held
  have t2 : Tendsto (fun t => ∫ P in Metric.ball P₀ w, selWeight p p' (Metric.ball 0 η) (settled hR hD M.c_pos t (F P))) atTop (𝓝 X) := by
    have h := (tendsto_integral_sel (ρ := volume.restrict (Metric.ball P₀ w)) hR hD M.c_pos hF (q := fun _ => 1) continuous_const (fun _ => zero_le_one)
      (by simpa only [one_mul] using hF2.restrict) p p' (Metric.ball 0 η)).2
    simpa only [one_mul, ← hX] using h
  have N0 : 0 < N := by
    refine lt_of_le_of_ne (hN ▸ integral_nonneg fun _ => sq_nonneg _) fun h => held.ne' ?_
    rw [hN] at h
    have h2 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hF2).1 h.symm
    rw [hX]
    refine integral_eq_zero_of_ae (ae_restrict_of_ae ?_)
    filter_upwards [h2] with P hP
    have h3 := selWeight_le p p' (Metric.ball 0 η) (scatteringOperator hR hD (F P))
    rw [LinearIsometryEquiv.norm_map, show ‖F P‖ ^ 2 = 0 from hP, mul_zero] at h3
    exact le_antisymm h3 (selWeight_nonneg _ _ _ _)
  refine ⟨δ / 32 * (N⁻¹ * (X / 2)), by positivity, ?_⟩
  filter_upwards [t2.eventually (lt_mem_nhds (half_lt_self held))] with t ht Φ hΦ ρ hm hm1 ho e₁ e₂ h₁ h₁' h₂ h₂' B T₁ T₂ a₀ a₁ b₀ b₁ s hs4 hs
  have eZ := lintegral_wave hR hD M hF2 hΦ
  rw [← hN] at eZ
  have z0 : ∫⁻ y : Space3 × Space3, density Φ y.1 y.2 ≠ 0 := by rw [eZ]; exact (ENNReal.ofReal_pos.2 N0).ne'
  have z1 : ∫⁻ y : Space3 × Space3, density Φ y.1 y.2 ≠ ⊤ := by rw [eZ]; exact ENNReal.ofReal_ne_top
  have pr := isProbabilityMeasure_law z0 z1
  have h3 := trueShare_wave_ge hR hD M hF hF2 hΦ p p' mW mO (by rw [← hN]; exact N0)
  rw [← hN] at h3
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = N⁻¹ * (X / 2) := ⟨_, rfl⟩
  have τ0 : 0 < τ := by rw [hτ]; positivity
  have h4 : ENNReal.ofReal τ ≤ trueShare (density Φ) p p' (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) :=
    (ENNReal.ofReal_le_ofReal (by rw [hτ]; exact mul_le_mul_of_nonneg_left ht.le (inv_nonneg.2 N0.le))).trans h3
  have t0 := ((ENNReal.ofReal_pos.2 τ0).trans_le h4).ne'
  have tt : trueShare (density Φ) p p' (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun i _ => ENNReal.sum_ne_top.2 fun j _ => measure_ne_top _ _
  have h5 : τ ≤ (trueShare (density Φ) p p' (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))).toReal := (ENNReal.ofReal_le_iff_le_toReal tt).1 h4
  have h6 : (accidentalShare (density Φ) p p' (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))).toReal ≤ 4 :=
    ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using accidentalShare_le p p' _)
  rw [← hτ] at ho
  have ho' : meanOthers ρ ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm1) ho
  have k0 : 0 < (meanPairs ρ).toReal := ENNReal.toReal_pos hm hm1
  have h7 : (meanOthers ρ).toReal / (meanPairs ρ).toReal ≤ δ / 32 * τ := by
    rw [div_le_iff₀ k0]
    have h8 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm1) ho
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h8
  refine (few_pairs hs hs4 hδ (r := (meanOthers ρ).toReal / (meanPairs ρ).toReal * ((accidentalShare (density Φ) p p' (M.selected (Metric.ball P₀ w)
    (Metric.ball 0 η))).toReal / (trueShare (density Φ) p p' (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))).toReal)) (by positivity) ?_).trans_le
    (trialCHSH_ge hm hm1 ho' h₁ h₁' h₂ h₂' hq₁ hq₂ hΦ z0 z1 t0 rfl a₀ a₁ b₀ b₁)
  calc _ ≤ δ / 32 * τ * (4 / τ) := by gcongr
    _ = δ / 8 := by field_simp; ring

end LongTail

namespace SixTail

variable {L : LongTail} {D R κ₀ : ℝ} (H : SixTail L D R κ₀)
include H

/-- **Trials with several pairs of Gaussian atoms and detectors that miss some of them reach `2√2`.** In `window_two_gaussian_chsh_near_max`
each trial holds one pair. Here it holds any number of independent pairs with the distribution `ρ`, each atom is registered with the
probability `e₁` or `e₂`, and `S` comes from the mean numbers of coincidences, the accidental ones between atoms of different pairs
included. If the mean of `n(n - 1)` is below `g₀` times the mean of `n`, then `S > 2√2 - δ`. The radius of the window is at most half the
momentum of the lasers, so that no atom counts in two selections. The four laser beams may have
a profile, so that **each path of an atom sees its own strength**. For every pair in the window the pulses are short, have areas close to `π/2` and `π`, and
nearly equal splitting pulses (`PulseErrors.small`). Four Gaussian beams that are much wider than the window and the distance between the two paths are an example
(`BraggBeams.exists_wide_enough`). -/
theorem trial_two_gaussian_near_max (h0 : L.outerSin 0 ≠ 0) (ha : L.scatteringLength ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k₀ > (0 : ℝ), ∀ k ∈ Ioo 0 k₀, ∀ (M : TwoMasses) {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (q₁ q₂ x₁ x₂ : Space3) (n₀ n n' : Direction) {w : ℝ},
      0 < w → M.μ₂ • q₁ - M.μ₁ • q₂ = k • (n₀ : Space3) → n ≠ n₀ → n' ≠ n₀ → n ≠ n' → (x₁ ≠ x₂ → w < k) →
      2 * w ≤ ‖k • (n' : Space3) - k • (n : Space3)‖ →
      ∃ D₀ > (0 : ℝ), ∃ l₀ > (0 : ℝ), ∀ {l : ℝ} (hl : 0 < l), l₀ < l → ∃ V₀ ∈ Ioo (0 : ℝ) (3 / 20), ∀ (u χ : ℝ) {r₀ : ℝ}, 0 < r₀ → ∀ T₁ T₂ : ℝ, |T₁ - T₂| < D₀ → ∃ η₀ > (0 : ℝ), ∀ η ∈ Ioo 0 η₀, ∃ g₀ > (0 : ℝ), ∃ α : ℝ, ∀ᶠ t in atTop,
          ∀ Φ, IsWaveOfPair M t (fun P => LongTail.flight H.core_lt H.tail_le M.c_pos t
            (((isPairWave_twoAtomsAt (mul_pos hl h₁) (mul_pos hl h₂) M.μ_add q₁ q₂ x₁ x₂).memLp P).toLp
              (twoAtomsAt (l * s₁) (l * s₂) M.μ₁ M.μ₂ q₁ q₂ x₁ x₂ P))) Φ →
          ∀ ρ : Measure ℕ, meanPairs ρ ≠ 0 → meanPairs ρ ≠ ⊤ → meanOthers ρ ≤ ENNReal.ofReal g₀ * meanPairs ρ →
          ∀ e₁ e₂ : ℝ≥0∞, e₁ ≠ 0 → e₁ ≠ ⊤ → e₂ ≠ 0 → e₂ ≠ ⊤ → ∀ B : PulseSequence M, B.Fits (.small u V₀) χ (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) (Metric.ball (q₁ + q₂) w) r₀ →
            2 * Real.sqrt 2 - δ < trialCHSH M B ρ e₁ e₂ (q₁ + q₂) w η t T₁ T₂ Φ (k • (n : Space3)) (k • (n' : Space3)) α
              (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) := by
  obtain ⟨k₀, hk₀, hmain⟩ := H.window_two_gaussian_chsh_near_max h0 ha (half_pos hδ)
  refine ⟨k₀, hk₀, fun k hk M s₁ s₂ h₁ h₂ q₁ q₂ x₁ x₂ n₀ n n' w hw hq hn hn' hnn hwk hwq => ?_⟩
  obtain ⟨D₀, hD₀, l₀, hl₀, h3⟩ := hmain k hk M h₁ h₂ q₁ q₂ x₁ x₂ n₀ n n' hw hq hn hn' hnn hwk
  refine ⟨D₀, hD₀, l₀, hl₀, fun {l} hl hlt => ?_⟩
  obtain ⟨V₀, hV₀, h4⟩ := h3 hl hlt
  refine ⟨V₀, hV₀, fun u χ r₀ hr₀ T₁ T₂ hT => ?_⟩
  obtain ⟨η₀, hη₀, h5⟩ := h4 u χ hr₀ T₁ T₂ hT
  have hμ₁ : 0 < M.μ₁ := div_pos M.m₁_pos M.total_pos
  have hμ₂ : 0 < M.μ₂ := div_pos M.m₂_pos M.total_pos
  refine ⟨min η₀ (min (M.μ₁ * w) (M.μ₂ * w)), by positivity, fun η hη => ?_⟩
  have hη1 := hη.2.trans_le (min_le_left _ _)
  have hη2 := hη.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hη3 := hη.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨held, α, hα⟩ := h5 η ⟨hη.1, hη1⟩
  have ew : M.μ₁ * w + M.μ₂ * w = w := by rw [← add_mul, M.μ_add, one_mul]
  have pw := isPairWave_twoAtomsAt (mul_pos hl h₁) (mul_pos hl h₂) M.μ_add q₁ q₂ x₁ x₂
  have eS : ∀ P, selWeight (k • (n : Space3)) (k • (n' : Space3)) (Metric.ball 0 η) (LongTail.scatteringOperator H.core_lt H.tail_le ((pw.memLp P).toLp
      (twoAtomsAt (l * s₁) (l * s₂) M.μ₁ M.μ₂ q₁ q₂ x₁ x₂ P))) = selWeight (k • (n : Space3)) (k • (n' : Space3)) (Metric.ball 0 η)
        (L.outMomenta (twoAtomsAt (l * s₁) (l * s₂) M.μ₁ M.μ₂ q₁ q₂ x₁ x₂ P)) := fun P =>
    (sel_congr _ _ _ (LongTail.scatteringOperator_continuous H.core_lt H.tail_le (LongTail.continuous_slice pw P) (pw.memLp P))).2
  obtain ⟨g₀, hg₀, h6⟩ := LongTail.eventually_trial H.core_lt H.tail_le M (F := fun P => (pw.memLp P).toLp
      (twoAtomsAt (l * s₁) (l * s₂) M.μ₁ M.μ₂ q₁ q₂ x₁ x₂ P)) pw.cont_toLp (by simpa only [norm_toLp_sq] using pw.sq) (P₀ := q₁ + q₂)
    (p := k • (n : Space3)) (p' := k • (n' : Space3)) (w := w) (η := η) (by linarith) (by linarith) (by simp only [eS]; exact held) (half_pos hδ)
  refine ⟨g₀, hg₀, α, ?_⟩
  filter_upwards [hα, h6] with t h7 h8 Φ hΦ ρ hm hm1 ho e₁ e₂ e1 e1' e2 e2' B hB
  have hr2 : Real.sqrt 2 ≤ 1.5 := Real.sqrt_le_iff.2 (by norm_num)
  have h9 := h8 Φ hΦ ρ hm hm1 ho e₁ e₂ e1 e1' e2 e2' B T₁ T₂ _ _ _ _ _ (by linarith) (h7 B hB)
  linarith

end SixTail

end PhyslibColdAtoms.Scattering
