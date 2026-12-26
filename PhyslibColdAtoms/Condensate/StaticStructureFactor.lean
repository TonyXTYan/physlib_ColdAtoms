/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Condensate.Depletion

/-!
# Static structure factor of a uniform condensate at zero temperature

A density fluctuation can remove an atom of momentum `k` or create one of momentum `-k`.
In the ground state of the Bogoliubov pair Hamiltonian the two amplitudes interfere.
Their difference gives the static structure factor `S(k) = (u - v)² = ε(k)/E(k)`.

* `densityMode_displace` separates the two terms proportional to the condensate amplitude
  `x = √N₀` in the Fourier component `ρₖ = ∑ₚ aₚ† aₚ₊ₖ`.
* `densityPower_eq` evaluates the mean square of their coefficient in a state without
  quasiparticles. Such states exist by `PairedState.exists_noQuasi`.
* `tendsto_densityPower` proves the result for the full `⟨ρₖ†ρₖ⟩/⟨N⟩` as `x → ∞` with the
  fluctuation state, the finitely many momenta and the interaction energy `G = gn₀` fixed.

The last limit justifies keeping the linear terms in the density for this model.
It leaves open the limit with a growing set of modes and the identification of the
many-atom ground state.

See D. M. Stamper-Kurn et al., [Excitation of Phonons in a Bose-Einstein Condensate by
Light Scattering](https://doi.org/10.1103/PhysRevLett.83.2876), Phys. Rev. Lett. 83, 2876 (1999).
-/

namespace PhyslibColdAtoms.Bogoliubov

open Filter Topology Constants Finset PairHamiltonian Depletion

variable {m G q : ℝ}

/-! ## The two interfering amplitudes -/

/-- Static structure factor in the Bogoliubov approximation, for a non-zero wave number. -/
noncomputable def structureFactor (m G q : ℝ) : ℝ := (uAmp m G q - vAmp m G q) ^ 2

/-- **Feynman's relation** for the Bogoliubov mode, `S(k) = ε(k)/E(k)`. -/
theorem structureFactor_eq (hm : 0 < m) (hG : 0 ≤ G) (hq : q ≠ 0) :
    structureFactor m G q = kinetic m q / energy m G q := by
  obtain ⟨hs, hp⟩ := amp_relations hm hG hq
  rw [structureFactor, eq_div_iff (energy_pos hm hG hq).ne']
  linear_combination hs - hp

/-- Without interactions the mean square density fluctuation per atom is one. -/
theorem structureFactor_free (hm : 0 < m) (hq : q ≠ 0) :
    structureFactor m 0 q = 1 := by
  rw [structureFactor_eq hm le_rfl hq, energy_free hm, div_self (kinetic_pos hm hq).ne']

/-- Repulsion suppresses density fluctuations below the free value of one. -/
theorem structureFactor_bounds (hm : 0 < m) (hG : 0 < G) (hq : q ≠ 0) :
    0 < structureFactor m G q ∧ structureFactor m G q < 1 := by
  have he := kinetic_pos hm hq
  have hE := energy_pos hm hG.le hq
  rw [structureFactor_eq hm hG.le hq, div_lt_one hE]
  refine ⟨div_pos he hE, ?_⟩
  nlinarith [energy_sq hm hG.le q, mul_pos he hG]

/-- Long waves have `S(k) ∼ ħk/(2mc)` for a repulsive gas. -/
theorem tendsto_structureFactor_div (hm : 0 < m) (hG : 0 < G) :
    Tendsto (fun q => structureFactor m G q / q) (𝓝[>] 0)
      (𝓝 (ℏ / (2 * m * soundSpeed m G))) := by
  have hc : 0 < soundSpeed m G := Real.sqrt_pos.2 (div_pos hG hm)
  refine (tendsto_const_nhds.div ((tendsto_sound hm hG.le).const_mul (2 * m))
    (by positivity)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
  have hh := ℏ_pos
  have hE := energy_pos hm hG.le hq.ne'
  rw [Pi.div_apply, structureFactor_eq hm hG.le hq.ne', kinetic]
  field_simp

/-- Short waves recover the free-atom value `S(k) → 1`. -/
theorem tendsto_structureFactor (hm : 0 < m) (hG : 0 ≤ G) :
    Tendsto (structureFactor m G) atTop (𝓝 1) := by
  have he : Tendsto (kinetic m) atTop atTop := by
    have h := (tendsto_pow_atTop (α := ℝ) (n := 2) two_ne_zero).const_mul_atTop
      (show 0 < (ℏ : ℝ) ^ 2 / (2 * m) by have := ℏ_pos; positivity)
    exact h.congr fun q => by rw [kinetic]; ring
  have h := ((tendsto_free hm hG).div_atTop he).const_add 1
  rw [add_zero] at h
  refine (by simpa using h.inv₀ one_ne_zero :
    Tendsto (fun q => (1 + (energy m G q - kinetic m q) / kinetic m q)⁻¹) atTop (𝓝 1)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  have := kinetic_pos hm hq.ne'
  rw [structureFactor_eq hm hG hq.ne', ← div_self this.ne']
  rw [← add_div, add_sub_cancel, inv_div]

section Modes

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {d : ℕ} {M : Type*} [AddCommGroup M] {P : Momenta M d}
  {L : LadderSystem ℂ V d} {k : Fin d → ℝ} {φ : V} {i : Fin d}

/-! ## Density fluctuations in a state without quasiparticles -/

/-- Mean square of the linear density fluctuation per condensate atom. For two distinct
modes `k` and `-k` the operator `aₖ + a₋ₖ†` creates just one quasiparticle with amplitude `u - v`. -/
theorem densityPower_eq (hL : IsStar L) (hm : 0 < m) (hG : 0 ≤ G) (hk : IsWaveNumber P k)
    (hφ : NoQuasi L P m G k φ) (h0 : φ ≠ 0) (hi : i ≠ P.zero) (hi' : P.neg i ≠ i) :
    ‖(L.a i + L.ac (P.neg i)) φ‖ ^ 2 / ‖φ‖ ^ 2 = structureFactor m G (k i) := by
  have hki : k i ≠ 0 := fun h => hi ((hk.eq_zero_iff i).1 h)
  obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆⟩ := pair_comm L hi'.symm
  have hc := (diagonalise c₁ c₂ c₃ c₄ c₅ c₆ hm hG hki).2.1
  have hα := hφ i hi
  have hβ := hφ _ (neg_ne_zero hi)
  rw [quasi] at hα hβ
  rw [hk.neg, Momenta.neg_neg] at hβ
  have hu := amp_sq_sub hm hG hki
  set u := uAmp m G (k i)
  set v := vAmp m G (k i)
  have hadj : Adjoint (u • L.a (P.neg i) + v • L.ac i) (u • L.ac (P.neg i) + v • L.a i) :=
    ((hL _).smul u).add ((hL i).symm.smul v)
  have e : L.a i + L.ac (P.neg i) = (u - v) •
      ((u • L.a i + v • L.ac (P.neg i)) + (u • L.ac (P.neg i) + v • L.a i)) := by
    match_scalars <;> linear_combination -hu
  have hn := norm_ne_zero_iff.2 h0
  rw [e, LinearMap.smul_apply, LinearMap.add_apply, hα, zero_add, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, hadj.norm_sq hc, hβ, norm_zero, zero_pow two_ne_zero, add_zero,
    mul_div_cancel_right₀ _ (pow_ne_zero 2 hn)]
  rfl

variable [DecidableEq M]

/-- Fourier component of the density, summing over all pairs of retained modes separated by `kᵢ`. -/
noncomputable def densityMode (P : Momenta M d) (L : LadderSystem ℂ V d) (i : Fin d) :
    Module.End ℂ V :=
  ∑ j, ∑ l, if P.p i + P.p j = P.p l then L.ac j * L.a l else 0

/-- Exact expansion of the density for a displacement `x` of the condensate mode.
At non-zero momentum the term in `x²` vanishes. -/
theorem densityMode_displace (L : LadderSystem ℂ V d) (hi : i ≠ P.zero) (x : ℝ) :
    densityMode P (displace L P.zero x) i =
      densityMode P L i + x • (L.a i + L.ac (P.neg i)) := by
  have h₁ : (∑ j, ∑ l, if P.p i + P.p j = P.p l then
      shift P.zero x j * (L.a l + shift P.zero x l) else 0) = x • L.a i := by
    rw [sum_shift x (fun j s => ∑ l, if P.p i + P.p j = P.p l then
      s * (L.a l + shift P.zero x l) else 0) (by simp)]
    simp only [P.p_zero, add_zero, P.injective.eq_iff, sum_ite_eq, mem_univ, ite_true,
      smul_mul_assoc, one_mul, shift, ite_eq_right hi]
  have h₂ : (∑ j, ∑ l, if P.p i + P.p j = P.p l then
      L.ac j * shift P.zero x l else 0) = x • L.ac (P.neg i) := by
    rw [sum_comm, sum_shift x (fun l s => ∑ j, if P.p i + P.p j = P.p l then
      L.ac j * s else 0) (by simp)]
    simp only [P.p_zero, Momenta.add_eq_zero_iff, sum_ite_eq', mem_univ, ite_true,
      mul_smul_comm, mul_one]
  rw [smul_add, ← h₁, ← h₂]
  simp only [densityMode, displace, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  split_ifs <;> simp only [add_mul, mul_add, add_zero]
  abel

/-- **Static structure factor from the full density mode.** With fixed momenta and fixed
non-zero quasiparticle vacuum `φ`, the mean square per atom tends to `ε(k)/E(k)` as the
condensate amplitude grows. The denominator counts all atoms in the retained modes.
The common factor `1/‖φ‖²` in the two expectations cancels. -/
theorem tendsto_densityPower (hL : IsStar L) (hm : 0 < m) (hG : 0 ≤ G) (hk : IsWaveNumber P k)
    (hφ : NoQuasi L P m G k φ) (h0 : φ ≠ 0) (hi : i ≠ P.zero) (hi' : P.neg i ≠ i) :
    Tendsto (fun x : ℝ => ‖densityMode P (displace L P.zero x) i φ‖ ^ 2 /
      ∑ j, ‖(displace L P.zero x).a j φ‖ ^ 2)
      atTop (𝓝 (kinetic m (k i) / energy m G (k i))) := by
  rw [← structureFactor_eq hm hG (fun h => hi ((hk.eq_zero_iff i).1 h)),
    ← densityPower_eq hL hm hG hk hφ h0 hi hi']
  have ht (a b : V) : Tendsto (fun x : ℝ => ‖x⁻¹ • (a + x • b)‖ ^ 2) atTop (𝓝 (‖b‖ ^ 2)) := by
    have hv : Tendsto (fun x : ℝ => x⁻¹ • a) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const a
    have h := (hv.add_const b).norm.pow 2
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [smul_add, inv_smul_smul₀ hx.ne']
  have hn : Tendsto (fun x : ℝ => ∑ j, ‖x⁻¹ • (displace L P.zero x).a j φ‖ ^ 2)
      atTop (𝓝 (∑ j, if j = P.zero then ‖φ‖ ^ 2 else 0)) := by
    refine tendsto_finsetSum _ fun j _ => ?_
    by_cases hj : j = P.zero
    · simpa [displace, shift, hj] using ht (L.a j φ) φ
    · simpa [displace, shift, hj] using ht (L.a j φ) 0
  simp only [sum_ite_eq', mem_univ, ite_true] at hn
  have hρ := ht (densityMode P L i φ) ((L.a i + L.ac (P.neg i)) φ)
  refine (hρ.div hn (pow_ne_zero 2 (norm_ne_zero_iff.2 h0))).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [Pi.div_apply, densityMode_displace L hi, LinearMap.add_apply, LinearMap.smul_apply]
  simp only [norm_smul, mul_pow, ← mul_sum]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 (inv_ne_zero hx.ne')))

end Modes

end PhyslibColdAtoms.Bogoliubov
