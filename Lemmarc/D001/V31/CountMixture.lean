import Mathlib.Probability.Distributions.Gamma
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Analysis.SpecificLimits.Normed

open MeasureTheory ProbabilityTheory Real
open scoped Nat NNReal ENNReal

namespace Lemmarc.D001.V31

/-- Here the success threshold is `j + 1` and `k` counts failures. -/
noncomputable def countWeight (j : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  ((k + j).choose j : ℝ) * p ^ (j + 1) * (1 - p) ^ k

theorem countWeight_pos (j k : ℕ) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    0 < countWeight j p k := by
  have hc : 0 < (k + j).choose j := Nat.choose_pos (Nat.le_add_left j k)
  unfold countWeight
  positivity

theorem countWeight_hasSum (j : ℕ) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    HasSum (countWeight j p) 1 := by
  have hz : ‖1 - p‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hp1)]; linarith
  convert (hasSum_choose_mul_geometric_of_norm_lt_one j hz).mul_left (p ^ (j + 1)) using 1
  · ext k
    unfold countWeight
    ring
  · rw [show 1 - (1 - p) = p by ring]
    field_simp [hp.ne']

noncomputable def countMeasure (j : ℕ) (p : ℝ) : Measure ℕ :=
  Measure.sum (fun k ↦ ENNReal.ofReal (countWeight j p k) • Measure.dirac k)

theorem countMeasure_probability (j : ℕ) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    IsProbabilityMeasure (countMeasure j p) :=
  (countWeight_hasSum j hp hp1).isProbabilityMeasure_sum_dirac
    (fun k ↦ (countWeight_pos j k hp hp1).le)

theorem countMeasure_singleton (j k : ℕ) (p : ℝ) :
    countMeasure j p {k} = ENNReal.ofReal (countWeight j p k) := by
  rw [countMeasure, Measure.sum_smul_dirac_singleton]

theorem gamma_poisson_atom {a t g : ℝ} (ha : 0 < a) (ht : 0 < t) (hg : 0 < g) (k : ℕ) :
    gammaPDFReal a 1 g *
      (poissonMeasure ((t * g).toNNReal)).real {k} =
    (t ^ k * Gamma (a + k) / ((k ! : ℝ) * Gamma a * (1 + t) ^ (a + k))) *
      gammaPDFReal (a + k) (1 + t) g := by
  rw [poissonMeasure_real_singleton, Real.coe_toNNReal _ (mul_nonneg ht.le hg.le)]
  simp [gammaPDFReal, hg.le, mul_pow]
  rw [show -((1 + t) * g) = -g + -(t * g) by ring, Real.exp_add,
    show a + (k : ℝ) - 1 = (a - 1) + (k : ℝ) by ring, Real.rpow_add hg,
    Real.rpow_natCast]
  have hak : 0 < a + (k : ℝ) := by positivity
  have hrate : 0 < (1 + t) ^ (a + (k : ℝ)) := by positivity
  have hfac : (k ! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  field_simp [(Gamma_pos_of_pos ha).ne', (Gamma_pos_of_pos hak).ne', hrate.ne', hfac]

#check countWeight_pos
#check countWeight_hasSum
#check gamma_poisson_atom
#print axioms countWeight_pos
#print axioms countWeight_hasSum
#print axioms gamma_poisson_atom
#check countMeasure_probability
#check countMeasure_singleton
#print axioms countMeasure_probability
#print axioms countMeasure_singleton

end Lemmarc.D001.V31
