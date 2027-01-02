/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibBellTests.CollectiveEvidence
import PhyslibQuantumOptics.Sources.OpticalTable

/-!
# Assigning every sampled spin a sign

At the calibrated Dicke angles each sampled particle independently
retains its bit with probability p, independent of settings and ideal
outcomes. A blank or ambiguous record gives +1. Every preparation counts,
including double erasures. The preparation visibility v is separate
from readout retention.
-/

namespace PhyslibBellTests.SpinReadout

open PhyslibQuantumMechanics Collective TwoQubit PhyslibQuantumOptics.Eberhard
open MeasureTheory CHSH SpinEvidence Real Matrix
open scoped Kronecker

noncomputable section

variable (v p : Set.Icc (0 : ℝ) 1)

/-- The mean sign on either arm at either setting before erasure. -/
def single : ℝ := 27 * v.val / 160

/-- The calibrated pair law including the white component. -/
theorem input_cell (x y a b : Bool) :
    Dicke.experiment v (3/10) (√91/10) x y a b =
      (1 + (sign a + sign b) * single v + sign a * sign b * v.val *
        (87/1600 - sign x * sign y * (91/960))) / 4 := by
  have hr : expect Dicke.pair 1 σX = 9/16 ∧ expect Dicke.pair 1 σZ = 0 := by
    simp only [expect, Dicke.pair, trace, diag_apply, Matrix.mul_apply, Dicke.ten_entry,
      kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num [σX, σZ, Dicke.down, Dicke.entry, Matrix.one_apply, Complex.div_re, Complex.div_im]
  obtain ⟨hx, hz, _⟩ := Dicke.moments
  rw [Dicke.probability]
  simp only [pairTable, table, born, TwoQubit.alice, dot_weighted, dot_bob, Dicke.dot,
    pauli_axis, expect_add_left, expect_add_right, expect_smul_left, expect_smul_right,
    hx, hz, hr.1, hr.2]
  cases x <;> cases y <;> simp [axis, single, show sign false = 1 from rfl,
    show sign true = -1 from rfl] <;> ring_nf <;> rw [Real.sq_sqrt (by norm_num)] <;> ring

/-- Negative-result marginals and the complete input law. -/
def input : Law where
  cell := Dicke.experiment v (3/10) (√91/10)
  nonneg := (Dicke.valid_table v Dicke.calibrated).1
  total := (Dicke.valid_table v Dicke.calibrated).2
  alice _ := (1 - single v) / 2
  bob _ := (1 - single v) / 2
  left x y := by simp [input_cell, sign]; ring
  right x y := by simp [input_cell, sign]; ring

/-- Only a retained negative bit reports −1. Both channels act locally. -/
def assigned : Law := (input v).read (.clean p.val p.property) (.clean p.val p.property)

/-- For an original mean m the assigned mean is 1 − p + p m.
Both one-erasure terms and double erasures enter the pair correlation. -/
theorem cell (x y a b : Bool) :
    (assigned v p).cell x y a b =
      (1 + (sign a + sign b) * (1 - p.val + p.val * single v) +
        sign a * sign b * ((1 - p.val)^2 + 2 * p.val * (1 - p.val) * single v +
          p.val^2 * v.val * (87/1600 - sign x * sign y * (91/960)))) / 4 := by
  change (input v).observed _ _ x y a b = _
  cases a <;> cases b <;>
    simp [Law.observed, Counter.kernel, Counter.response, Counter.gain, Counter.clean,
      input, input_cell, sign] <;> ring

/-- The setting-independent offsets cancel out of the two-body terms.
The single-particle penalty still depends on the retention. -/
theorem score_eq :
    tableScore 10 (assigned v p).cell = p.val * (20 - v.val * (54 + 273 * p.val) / 16) := by
  simp [tableScore, Collective.score, firstMean, Fine.corr, cell, sign, single]
  ring

/-- For positive retention this is the exact detection threshold
for these axes and this assignment rule. -/
theorem detects_iff (hp : 0 < p.val) :
    tableScore 10 (assigned v p).cell < 0 ↔ 320 < v.val * (54 + 273 * p.val) := by
  have hm (z : ℝ) : p.val * z < 0 ↔ z < 0 := by
    simpa using (mul_lt_mul_iff_right₀ hp : p.val * z < p.val * 0 ↔ z < 0)
  rw [score_eq, hm]
  constructor <;> intro h <;> linarith

/-- The assigned pair alone still admits a local model. -/
theorem pair_local : (assigned v p).cell ∈ Fine.localPolytope := by
  apply (Law.local_iff_polytope _).mp
  apply Law.read_local
  exact (Law.local_iff_polytope _).mpr
    (Dicke.noisy_pair_local v (axis_unit Dicke.calibrated) (axis_unit Dicke.calibrated))

def signal := assigned ⟨99/100, by norm_num⟩ ⟨9999/10000, by norm_num⟩

/-- With the same 99% visibility, 90% retention no longer gives a
negative score. This alone does not establish particle locality. -/
theorem examples :
    tableScore 10 signal.cell = -37026027027/160000000000 ∧
    tableScore 10 (assigned ⟨99/100, by norm_num⟩ ⟨9/10, by norm_num⟩).cell =
      209673/160000 := by
  norm_num [signal, score_eq]

theorem outside : ¬TableLocal 10 signal.cell := by
  intro h
  have hb := table_local_bound h
  rw [examples.1] at hb
  norm_num at hb

/-- Independent preparations with the assigned records retain the
same 95% power guarantee under fresh uniform settings. -/
theorem assigned_power :
    (Measure.infinitePi (fun _ : ℕ => signal.valid.records)).real
      {ω | ∀ i ≤ trials, (readStream (measurable_id (α := Record))).evidence
        (bet (past Record)) payoff i ω < 20} ≤ 1/20 :=
  iid_power signal.valid (by rw [examples.1]; norm_num)

end
end PhyslibBellTests.SpinReadout
