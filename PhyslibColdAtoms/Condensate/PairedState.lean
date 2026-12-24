/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecificLimits.Normed
import PhyslibColdAtoms.Condensate.Depletion

/-!
# The ground state of the pair Hamiltonian exists

## Overview

`Depletion` counts the atoms in a state that no quasiparticle operator `u cᵢ + v c₋ᵢ†` can lower. This
file builds such a state, so those results are about something.

The states are square-summable amplitudes `f(n)`, `n` the occupation numbers of `d` modes, with
`|f(n)| ≤ C r^{n₁ + ... + n_d}` for some `r < 1`. All products of ladder operators are defined on them,
which would not be so on the whole Hilbert space. The state is

  `f(n) = ∏_{±k} (-v/u)^{n_k}` if `n_k = n₋ₖ` for all `k` and `n₀ = 0`, and zero otherwise:

atoms outside the condensate come in pairs `k`, `-k`.

## Key results

* `ladder`, `ladder_isStar` : the ladder operators, with creation the adjoint of annihilation.
* `exists_noQuasi` : **a state without quasiparticles exists**, with the condensate mode in its coherent
  state.
-/

namespace PhyslibColdAtoms.PairedState

open Finset PairHamiltonian Bogoliubov Depletion
open scoped InnerProductSpace ComplexConjugate

variable {d : ℕ}

/-! ## A. Amplitudes that fall off geometrically -/

/-- Number of atoms. -/
def total (n : Fin d → ℕ) : ℕ := ∑ i, n i

/-- `|f(n)| ≤ C r^{total n}` with `r < 1`. -/
def Decays (f : (Fin d → ℕ) → ℂ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖f n‖ ≤ C * r ^ total n

theorem summable_pow_total {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    ∀ d : ℕ, Summable fun n : Fin d → ℕ => x ^ total n
  | 0 => (hasSum_fintype _).summable
  | d + 1 => by
    have h2 := (summable_geometric_of_lt_one h0 h1).mul_of_nonneg (summable_pow_total h0 h1 d)
      (fun _ => by positivity) (fun _ => by positivity)
    rw [← (Fin.consEquiv fun _ : Fin (d + 1) => ℕ).summable_iff]
    refine h2.congr fun p => ?_
    simp [total, Fin.sum_univ_succ, pow_add, Fin.consEquiv]

theorem Decays.memℓp {f : (Fin d → ℕ) → ℂ} (h : Decays f) : Memℓp f 2 := by
  obtain ⟨r, h0, h1, C, hC, hf⟩ := h
  refine memℓp_gen ?_
  have h2 := (summable_pow_total (sq_nonneg r) (pow_lt_one₀ h0.le h1 two_ne_zero) d).mul_left (C ^ 2)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h2
  rw [show (2 : ENNReal).toReal = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  refine (pow_le_pow_left₀ (norm_nonneg _) (hf n) 2).trans_eq ?_
  ring

theorem Decays.add {f g : (Fin d → ℕ) → ℂ} (hf : Decays f) (hg : Decays g) : Decays (f + g) := by
  obtain ⟨r, h0, h1, C, hC, hf⟩ := hf
  obtain ⟨r', h0', h1', C', hC', hg⟩ := hg
  refine ⟨max r r', lt_max_of_lt_left h0, max_lt h1 h1', C + C', by positivity, fun n => ?_⟩
  refine (norm_add_le _ _).trans ((add_le_add (hf n) (hg n)).trans ?_)
  rw [add_mul]
  gcongr
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem Decays.smul {f : (Fin d → ℕ) → ℂ} (hf : Decays f) (c : ℂ) : Decays (c • f) := by
  obtain ⟨r, h0, h1, C, hC, hf⟩ := hf
  refine ⟨r, h0, h1, ‖c‖ * C, by positivity, fun n => ?_⟩
  rw [Pi.smul_apply, norm_smul, mul_assoc]
  gcongr
  exact hf n

/-- A factor `total n + 1` does no harm. -/
theorem Decays.mul_total {f g : (Fin d → ℕ) → ℂ} (hf : Decays f)
    (hg : ∀ r : ℝ, 0 < r → r < 1 → ∀ C : ℝ, (∀ n, ‖f n‖ ≤ C * r ^ total n) →
      ∀ n, ‖g n‖ ≤ (total n + 1 : ℝ) * (C * (r⁻¹ * r ^ total n))) : Decays g := by
  obtain ⟨r, h0, h1, C, hC, hf⟩ := hf
  have hs0 : 0 < √r := Real.sqrt_pos.2 h0
  have hs1 : √r < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using h1
  have hs2 : √r * √r = r := Real.mul_self_sqrt h0.le
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ j : ℕ, (j + 1 : ℝ) * √r ^ j ≤ M := by
    have h2 := ((tendsto_self_mul_const_pow_of_lt_one hs0.le hs1).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one hs0.le hs1)).bddAbove_range
    obtain ⟨M, hM⟩ := h2
    exact ⟨M, fun j => (by ring : (j + 1 : ℝ) * √r ^ j = j * √r ^ j + √r ^ j).trans_le (hM ⟨j, rfl⟩)⟩
  have hM0 : 0 ≤ M := le_trans (by positivity) (hM 0)
  refine ⟨√r, hs0, hs1, M * (C * r⁻¹), by positivity, fun n => (hg r h0 h1 C hf n).trans ?_⟩
  calc (total n + 1 : ℝ) * (C * (r⁻¹ * r ^ total n))
      = ((total n + 1 : ℝ) * √r ^ total n) * (C * r⁻¹ * √r ^ total n) := by
        conv_lhs => rw [← hs2, mul_pow, hs2]
        ring
    _ ≤ M * (C * r⁻¹ * √r ^ total n) := by
        have := hM (total n); gcongr
    _ = _ := by ring

variable (d) in
/-- States of `d` modes: square-summable amplitudes that fall off geometrically with the number of
atoms. The inner product is that of `ℓ²`. -/
def Fock : Submodule ℂ (lp (fun _ : Fin d → ℕ => ℂ) 2) where
  carrier := {f | Decays (f : (Fin d → ℕ) → ℂ)}
  add_mem' hf hg := hf.add hg
  zero_mem' := ⟨1 / 2, by norm_num, by norm_num, 0, le_rfl, fun n => by simp⟩
  smul_mem' c _ hf := hf.smul c

/-- A state from its amplitudes. -/
def mk (f : (Fin d → ℕ) → ℂ) (hf : Decays f) : Fock d := ⟨⟨f, hf.memℓp⟩, hf⟩

/-- The amplitude of the occupation numbers `n`. -/
def amp (φ : Fock d) (n : Fin d → ℕ) : ℂ := (φ : lp (fun _ : Fin d → ℕ => ℂ) 2) n

theorem amp_decays (φ : Fock d) : Decays (amp φ) := φ.2

@[simp] theorem amp_mk (f : (Fin d → ℕ) → ℂ) (hf : Decays f) (n : Fin d → ℕ) : amp (mk f hf) n = f n := rfl

theorem ext {φ ψ : Fock d} (h : ∀ n, amp φ n = amp ψ n) : φ = ψ :=
  Subtype.ext (lp.ext (funext h))

@[simp] theorem amp_add (φ ψ : Fock d) (n : Fin d → ℕ) : amp (φ + ψ) n = amp φ n + amp ψ n := rfl
@[simp] theorem amp_sub (φ ψ : Fock d) (n : Fin d → ℕ) : amp (φ - ψ) n = amp φ n - amp ψ n := rfl
@[simp] theorem amp_smul (c : ℂ) (φ : Fock d) (n : Fin d → ℕ) : amp (c • φ) n = c * amp φ n := rfl
@[simp] theorem amp_real_smul (c : ℝ) (φ : Fock d) (n : Fin d → ℕ) : amp (c • φ) n = c * amp φ n := rfl
@[simp] theorem amp_zero (n : Fin d → ℕ) : amp (0 : Fock d) n = 0 := rfl

theorem inner_eq (φ ψ : Fock d) : ⟪φ, ψ⟫_ℂ = ∑' n, conj (amp φ n) * amp ψ n := by
  rw [Submodule.coe_inner, lp.inner_eq_tsum]
  exact tsum_congr fun n => by rw [RCLike.inner_apply, mul_comm]; rfl

/-! ## B. Ladder operators -/

/-- One more atom in mode `i`. -/
def up (i : Fin d) (n : Fin d → ℕ) : Fin d → ℕ := n + Pi.single i 1

/-- One atom fewer in mode `i`. -/
def down (i : Fin d) (n : Fin d → ℕ) : Fin d → ℕ := n - Pi.single i 1

@[simp] theorem up_same (i : Fin d) (n : Fin d → ℕ) : up i n i = n i + 1 := by simp [up]

theorem up_of_ne {i j : Fin d} (h : j ≠ i) (n : Fin d → ℕ) : up i n j = n j := by simp [up, h]

@[simp] theorem down_up (i : Fin d) (n : Fin d → ℕ) : down i (up i n) = n := by
  ext j; simp [up, down]

theorem up_down {i : Fin d} {n : Fin d → ℕ} (h : n i ≠ 0) : up i (down i n) = n := by
  ext j
  rcases eq_or_ne j i with rfl | hj
  · simp [up, down]; omega
  · simp [up, down, hj]

theorem up_comm (i j : Fin d) (n : Fin d → ℕ) : up i (up j n) = up j (up i n) := by
  simp only [up, add_right_comm]

theorem up_injective (i : Fin d) : Function.Injective (up i) := fun m n h => by
  rw [← down_up i m, h, down_up]

theorem total_up (i : Fin d) (n : Fin d → ℕ) : total (up i n) = total n + 1 := by
  simp [total, up, sum_add_distrib]

theorem le_total (i : Fin d) (n : Fin d → ℕ) : n i ≤ total n :=
  single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (mem_univ i)

theorem sqrt_le_total (i : Fin d) (n : Fin d → ℕ) : √(n i + 1 : ℝ) ≤ total n + 1 := by
  have h : (n i : ℝ) ≤ total n := by exact_mod_cast le_total i n
  have h0 : (0 : ℝ) ≤ n i := Nat.cast_nonneg _
  exact Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩

/-- `(aᵢf)(n) = √(nᵢ + 1) f(n + eᵢ)`. -/
noncomputable def lowerFun (i : Fin d) (f : (Fin d → ℕ) → ℂ) (n : Fin d → ℕ) : ℂ :=
  (√(n i + 1 : ℝ) : ℂ) * f (up i n)

/-- `(aᵢ†f)(n) = √nᵢ f(n - eᵢ)`. -/
noncomputable def raiseFun (i : Fin d) (f : (Fin d → ℕ) → ℂ) (n : Fin d → ℕ) : ℂ :=
  if n i = 0 then 0 else (√(n i : ℝ) : ℂ) * f (down i n)

theorem raiseFun_up (i : Fin d) (f : (Fin d → ℕ) → ℂ) (n : Fin d → ℕ) :
    raiseFun i f (up i n) = (√(n i + 1 : ℝ) : ℂ) * f n := by
  rw [raiseFun, up_same, ite_eq_right (Nat.succ_ne_zero _), down_up]
  push_cast; rfl

theorem raiseFun_zero {i : Fin d} (f : (Fin d → ℕ) → ℂ) {n : Fin d → ℕ} (h : n i = 0) :
    raiseFun i f n = 0 := by rw [raiseFun, ite_eq_left h]

theorem lower_decays (i : Fin d) {f : (Fin d → ℕ) → ℂ} (hf : Decays f) : Decays (lowerFun i f) := by
  refine hf.mul_total fun r h0 h1 C hC n => ?_
  have hC0 : 0 ≤ C := by simpa [total] using (norm_nonneg _).trans (hC 0)
  rw [lowerFun, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have h2 := hC (up i n)
  rw [total_up, pow_succ] at h2
  refine mul_le_mul (sqrt_le_total i n) (h2.trans ?_) (norm_nonneg _) (by positivity)
  have : r ≤ r⁻¹ := h1.le.trans ((one_le_inv₀ h0).2 h1.le)
  rw [mul_comm (r ^ total n)]
  gcongr

theorem raise_decays (i : Fin d) {f : (Fin d → ℕ) → ℂ} (hf : Decays f) : Decays (raiseFun i f) := by
  refine hf.mul_total fun r h0 h1 C hC n => ?_
  have hC0 : 0 ≤ C := by simpa [total] using (norm_nonneg _).trans (hC 0)
  by_cases h : n i = 0
  · rw [raiseFun_zero f h, norm_zero]; positivity
  obtain ⟨m, rfl⟩ : ∃ m, n = up i m := ⟨down i n, (up_down h).symm⟩
  rw [raiseFun_up, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), total_up,
    pow_succ, mul_comm (r ^ total m), inv_mul_cancel_left₀ h0.ne']
  refine mul_le_mul ((sqrt_le_total i m).trans ?_) (hC m) (norm_nonneg _) (by positivity)
  push_cast; linarith

/-- The annihilation operator of mode `i`. -/
noncomputable def lower (i : Fin d) : Module.End ℂ (Fock d) where
  toFun φ := mk (lowerFun i (amp φ)) (lower_decays i (amp_decays φ))
  map_add' φ ψ := ext fun n => by simp [lowerFun, mul_add]
  map_smul' c φ := ext fun n => by simp [lowerFun]; ring

/-- The creation operator of mode `i`. -/
noncomputable def raise (i : Fin d) : Module.End ℂ (Fock d) where
  toFun φ := mk (raiseFun i (amp φ)) (raise_decays i (amp_decays φ))
  map_add' φ ψ := ext fun n => by
    simp only [raiseFun, amp_mk, amp_add]
    split_ifs <;> ring
  map_smul' c φ := ext fun n => by
    simp only [raiseFun, amp_mk, amp_smul, RingHom.id_apply]
    split_ifs <;> ring

@[simp] theorem amp_lower (i : Fin d) (φ : Fock d) (n : Fin d → ℕ) :
    amp (lower i φ) n = (√(n i + 1 : ℝ) : ℂ) * amp φ (up i n) := rfl

theorem amp_raise_up (i : Fin d) (φ : Fock d) (n : Fin d → ℕ) :
    amp (raise i φ) (up i n) = (√(n i + 1 : ℝ) : ℂ) * amp φ n := raiseFun_up i _ n

theorem amp_raise_zero {i : Fin d} (φ : Fock d) {n : Fin d → ℕ} (h : n i = 0) : amp (raise i φ) n = 0 :=
  raiseFun_zero _ h

theorem sqrt_mul_self_cast (j : ℕ) : (√(j + 1 : ℝ) : ℂ) * (√(j + 1 : ℝ) : ℂ) = j + 1 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; rfl

variable (d) in
/-- The ladder operators of `d` modes. -/
noncomputable def ladder : LadderSystem ℂ (Fock d) d where
  a := lower
  ac := raise
  comm_a_ac i j := by
    change lower i * raise j - raise j * lower i = _
    refine LinearMap.ext fun φ => ext fun n => ?_
    rw [LinearMap.sub_apply, amp_sub, mul_apply_eq_comp, mul_apply_eq_comp, amp_lower]
    split_ifs with hij
    · subst hij
      rw [amp_raise_up, one_apply_eq_self]
      by_cases h : n i = 0
      · rw [amp_raise_zero _ h, h, ← mul_assoc]
        simp
      · obtain ⟨m, rfl⟩ : ∃ m, n = up i m := ⟨down i n, (up_down h).symm⟩
        rw [amp_raise_up, amp_lower, ← mul_assoc, ← mul_assoc, sqrt_mul_self_cast, sqrt_mul_self_cast, up_same]
        push_cast; ring
    · rw [LinearMap.zero_apply, amp_zero]
      by_cases h : n j = 0
      · rw [amp_raise_zero _ h, amp_raise_zero _ ((up_of_ne (Ne.symm hij) n).trans h)]; ring
      · obtain ⟨m, rfl⟩ : ∃ m, n = up j m := ⟨down j n, (up_down h).symm⟩
        rw [up_comm, amp_raise_up, amp_raise_up, amp_lower, up_of_ne hij, up_of_ne (Ne.symm hij)]
        ring
  comm_a_a i j := by
    change lower i * lower j - lower j * lower i = 0
    refine LinearMap.ext fun φ => ext fun n => ?_
    rw [LinearMap.sub_apply, amp_sub, LinearMap.zero_apply, amp_zero, sub_eq_zero]
    rcases eq_or_ne i j with rfl | hij
    · rfl
    simp only [mul_apply_eq_comp, amp_lower, up_comm i j, up_of_ne hij, up_of_ne hij.symm]
    ring
  comm_ac_ac i j := by
    change raise i * raise j - raise j * raise i = 0
    refine LinearMap.ext fun φ => ext fun n => ?_
    rw [LinearMap.sub_apply, amp_sub, LinearMap.zero_apply, amp_zero, sub_eq_zero]
    rcases eq_or_ne i j with rfl | hij
    · rfl
    simp only [mul_apply_eq_comp]
    by_cases hi : n i = 0
    · rw [amp_raise_zero _ hi]
      by_cases hj : n j = 0
      · rw [amp_raise_zero _ hj]
      · obtain ⟨m, rfl⟩ : ∃ m, n = up j m := ⟨down j n, (up_down hj).symm⟩
        rw [amp_raise_up, amp_raise_zero _ ((up_of_ne hij m).symm.trans hi), mul_zero]
    · obtain ⟨m, rfl⟩ : ∃ m, n = up i m := ⟨down i n, (up_down hi).symm⟩
      rw [amp_raise_up]
      by_cases hj : m j = 0
      · rw [amp_raise_zero _ hj, amp_raise_zero _ ((up_of_ne hij.symm m).trans hj), mul_zero]
      · obtain ⟨l, rfl⟩ : ∃ l, m = up j l := ⟨down j m, (up_down hj).symm⟩
        rw [amp_raise_up, up_comm, amp_raise_up, amp_raise_up, up_of_ne hij, up_of_ne hij.symm]
        ring

/-- Creation is the adjoint of annihilation. -/
theorem ladder_isStar : IsStar (ladder d) := fun i φ ψ => by
  change ⟪raise i φ, ψ⟫_ℂ = ⟪φ, lower i ψ⟫_ℂ
  rw [inner_eq, inner_eq]
  have h : Function.support (fun n => conj (amp (raise i φ) n) * amp ψ n) ⊆ Set.range (up i) := fun n hn => by
    by_contra h
    refine hn ?_
    have h0 : n i = 0 := by
      by_contra h0
      exact h ⟨down i n, up_down h0⟩
    simp only [amp_raise_zero φ h0, map_zero, zero_mul]
  rw [← (up_injective i).tsum_eq h]
  refine tsum_congr fun n => ?_
  rw [amp_raise_up, amp_lower, map_mul, Complex.conj_ofReal]
  ring

/-! ## C. The paired state -/

section Paired

variable {G : Type*} [AddCommGroup G] (P : Momenta G d)

/-- `∏ᵢ cᵢ^{nᵢ}` if every mode has as many atoms as the opposite one, zero otherwise. -/
noncomputable def pairedFun (c : Fin d → ℂ) (n : Fin d → ℕ) : ℂ :=
  open Classical in if ∀ i, n (P.neg i) = n i then ∏ i, c i ^ n i else 0

theorem prod_up (c : Fin d → ℂ) (i : Fin d) (n : Fin d → ℕ) :
    ∏ j, c j ^ up i n j = c i * ∏ j, c j ^ n j := by
  simp only [up, Pi.add_apply, pow_add, prod_mul_distrib]
  rw [mul_comm]
  congr 1
  rw [prod_eq_single i (fun j _ hj => by simp [hj]) (fun h => absurd (mem_univ i) h)]
  simp

theorem paired_decays {c : Fin d → ℂ} (hc : ∀ i, ‖c i‖ < 1) : Decays (pairedFun P c) := by
  obtain ⟨r, h0, h1, hr⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ i, ‖c i‖ ≤ r := by
    have h2 : ∀ s : Finset (Fin d), ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ i ∈ s, ‖c i‖ ≤ r := fun s => by
      induction s using Finset.induction_on with
      | empty => exact ⟨1 / 2, by norm_num, by norm_num, by simp⟩
      | insert j s _ ih =>
        obtain ⟨r, h0, h1, hr⟩ := ih
        refine ⟨max r ‖c j‖, lt_max_of_lt_left h0, max_lt h1 (hc j), fun i hi => ?_⟩
        rcases mem_insert.1 hi with rfl | hi
        · exact le_max_right _ _
        · exact (hr i hi).trans (le_max_left _ _)
    obtain ⟨r, h0, h1, hr⟩ := h2 univ
    exact ⟨r, h0, h1, fun i => hr i (mem_univ i)⟩
  refine ⟨r, h0, h1, 1, zero_le_one, fun n => ?_⟩
  rw [pairedFun, one_mul]
  split_ifs
  · rw [norm_prod, total, ← prod_pow_eq_pow_sum]
    refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hr i) _
  · rw [norm_zero]; positivity

/-- Adding a pair keeps the balance, and nothing else does. -/
theorem balanced_up_up (i : Fin d) (n : Fin d → ℕ) :
    (∀ j, up i (up (P.neg i) n) (P.neg j) = up i (up (P.neg i) n) j) ↔ ∀ j, n (P.neg j) = n j := by
  refine forall_congr' fun j => ?_
  have h : ∀ j, up i (up (P.neg i) n) j = n j + ((if j = i then 1 else 0) + if j = P.neg i then 1 else 0) :=
    fun j => by simp only [up, Pi.add_apply, Pi.single_apply]; ring
  have h1 : P.neg j = i ↔ j = P.neg i :=
    ⟨fun h => by rw [← h, Momenta.neg_neg], fun h => by rw [h, Momenta.neg_neg]⟩
  have h2 : P.neg j = P.neg i ↔ j = i :=
    ⟨fun h => by rw [← Momenta.neg_neg (P := P) j, h, Momenta.neg_neg], fun h => by rw [h]⟩
  simp only [h, h1, h2]
  split_ifs <;> omega

/-- **A state without quasiparticles exists.** For every finite set of momenta there is a state, not
zero, that all `u cᵢ + v c₋ᵢ†` with `i ≠ 0` annihilate, and `c₀` too. By `pair_energy_eq_iff` it has the
lowest energy of every pair `±k`. -/
theorem exists_noQuasi {m G' : ℝ} (hm : 0 < m) (hG : 0 ≤ G') {k : Fin d → ℝ} (hk : IsWaveNumber P k)
    (hP : ∀ i, i ≠ P.zero → P.neg i ≠ i) :
    ∃ φ : Fock d, φ ≠ 0 ∧ NoQuasi (ladder d) P m G' k φ ∧ (ladder d).a P.zero φ = 0 := by
  set u : Fin d → ℝ := fun i => uAmp m G' (k i) with hu
  set v : Fin d → ℝ := fun i => vAmp m G' (k i) with hv
  have hk0 : ∀ i, i ≠ P.zero → k i ≠ 0 := fun i hi h => hi ((hk.eq_zero_iff i).1 h)
  have h1 : ∀ i, i ≠ P.zero → u i ^ 2 - v i ^ 2 = 1 := fun i hi => amp_sq_sub hm hG (hk0 i hi)
  have hv0 : ∀ i, 0 ≤ v i := fun i => Real.sqrt_nonneg _
  have hu0 : ∀ i, i ≠ P.zero → 0 < u i := fun i hi =>
    (Real.sqrt_nonneg _).lt_of_ne fun h => by
      have := h1 i hi
      rw [show u i = 0 from h.symm] at this
      nlinarith [sq_nonneg (v i)]
  set c : Fin d → ℂ := fun i => if i = P.zero then 0 else Complex.I * (√(v i / u i) : ℂ) with hc
  have hc2 : ∀ i, i ≠ P.zero → (u i : ℂ) * (c i * c i) + v i = 0 := fun i hi => by
    have hui : (u i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hu0 i hi).ne'
    have e : (√(v i / u i) : ℂ) * √(v i / u i) = v i / u i := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg (hv0 i) (hu0 i hi).le)]; push_cast; rfl
    simp only [hc, ite_eq_right hi]
    rw [show Complex.I * (√(v i / u i) : ℂ) * (Complex.I * (√(v i / u i) : ℂ)) =
      Complex.I * Complex.I * ((√(v i / u i) : ℂ) * √(v i / u i)) by ring, e, Complex.I_mul_I]
    field_simp
    ring
  have hcn : ∀ i, c (P.neg i) = c i := fun i => by
    have e : P.neg i = P.zero ↔ i = P.zero :=
      ⟨fun h => by rw [← Momenta.neg_neg (P := P) i, h, Momenta.neg_zero], fun h => by
        rw [h, Momenta.neg_zero]⟩
    simp only [hc, e, hu, hv, hk.neg]
  have hc1 : ∀ i, ‖c i‖ < 1 := fun i => by
    simp only [hc]
    split_ifs with hi
    · simp
    · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sqrt_lt' one_pos, one_pow, div_lt_one (hu0 i hi)]
      exact lt_of_pow_lt_pow_left₀ 2 (hu0 i hi).le (by linarith [h1 i hi])
  refine ⟨mk (pairedFun P c) (paired_decays P hc1), fun h => ?_, fun i hi => ext fun n => ?_,
    ext fun n => ?_⟩
  · have h2 : amp (mk (pairedFun P c) (paired_decays P hc1)) 0 = 0 := by rw [h, amp_zero]
    simp [pairedFun] at h2
  · change amp ((u i • lower i + v i • raise (P.neg i)) _) n = _
    rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, amp_add, amp_real_smul,
      amp_real_smul, amp_lower, amp_zero, amp_mk]
    by_cases h : n (P.neg i) = 0
    · rw [amp_raise_zero _ h, pairedFun, ite_eq_right]
      · ring
      · intro h2
        have h3 := h2 i
        rw [up_same, up_of_ne (hP i hi), h] at h3
        omega
    · obtain ⟨l, rfl⟩ : ∃ l, n = up (P.neg i) l := ⟨down _ n, (up_down h).symm⟩
      rw [amp_raise_up, amp_mk, up_of_ne (hP i hi).symm, pairedFun, pairedFun]
      by_cases hb : ∀ j, l (P.neg j) = l j
      · rw [ite_eq_left ((balanced_up_up P i l).2 hb), ite_eq_left hb, prod_up, prod_up, hcn, hb i]
        linear_combination ((√(l i + 1 : ℝ) : ℂ) * ∏ j, c j ^ l j) * hc2 i hi
      · rw [ite_eq_right fun h => hb ((balanced_up_up P i l).1 h), ite_eq_right hb]
        ring
  · change amp (lower P.zero _) n = _
    rw [amp_lower, amp_mk, amp_zero, pairedFun]
    split_ifs
    · rw [prod_up]
      simp [hc]
    · ring

end Paired

end PhyslibColdAtoms.PairedState
