import Mathlib.Probability.Distributions.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory ProbabilityTheory Real Set
open scoped Interval

namespace Lemmarc.D001

private theorem gamma_cdf_nat_succ_eq_intervalIntegral (n : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    cdf (gammaMeasure ((n : ℝ) + 1) 1) c =
      ∫ x in (0 : ℝ)..c, x ^ n * exp (-x) / Gamma ((n : ℝ) + 1) := by
  have hneg (x : ℝ) (hx : x ∈ Iio (0 : ℝ)) :
      gammaPDFReal ((n : ℝ) + 1) 1 x = 0 := by
    rw [gammaPDFReal, ite_eq_right (not_le.mpr hx)]
  rw [cdf_gammaMeasure_eq_integral (by positivity) zero_lt_one,
    intervalIntegral.integral_of_le hc, ← Iio_union_Icc_eq_Iic hc, union_comm,
    integral_union_eq_left_of_forall measurableSet_Iio hneg, integral_Icc_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  rw [gammaPDFReal, ite_eq_left hx.1.le, one_rpow, add_sub_cancel_right, rpow_natCast, one_mul]
  ring

/-- The difference of the unit-rate Gamma CDFs at adjacent positive integer shapes. -/
theorem gamma_cdf_sub_succ (j : ℕ) (hj : 1 ≤ j) {c : ℝ} (hc : 0 < c) :
    cdf (gammaMeasure (j : ℝ) 1) c - cdf (gammaMeasure ((j : ℝ) + 1) 1) c =
      c ^ j * Real.exp (-c) / Real.Gamma ((j : ℝ) + 1) := by
  have hjpos : 0 < j := Nat.zero_lt_one.trans_le hj
  have hjreal : 0 < (j : ℝ) := by exact_mod_cast hjpos
  have hshape : (((j - 1 : ℕ) : ℝ) + 1) = (j : ℝ) := by
    rw [Nat.cast_sub hj, Nat.cast_one, sub_add_cancel]
  have hprev := gamma_cdf_nat_succ_eq_intervalIntegral (j - 1) hc.le
  rw [hshape] at hprev
  let prev (x : ℝ) := x ^ (j - 1) * exp (-x) / Gamma (j : ℝ)
  let next (x : ℝ) := x ^ j * exp (-x) / Gamma ((j : ℝ) + 1)
  have hprevCont : Continuous prev := by unfold prev; fun_prop
  have hnextCont : Continuous next := by unfold next; fun_prop
  rw [hprev, gamma_cdf_nat_succ_eq_intervalIntegral j hc.le]
  change (∫ x in (0 : ℝ)..c, prev x) - (∫ x in (0 : ℝ)..c, next x) = next c
  rw [← intervalIntegral.integral_sub (hprevCont.intervalIntegrable 0 c)
    (hnextCont.intervalIntegrable 0 c)]
  have hderiv (x : ℝ) : HasDerivAt next (prev x - next x) x := by
    have hExp : HasDerivAt (fun y : ℝ ↦ exp (-y)) (-exp (-x)) x := by
      simpa only [Function.comp_def, mul_neg, mul_one] using
        (Real.hasDerivAt_exp (-x)).comp x ((hasDerivAt_id x).neg)
    convert ((hasDerivAt_pow j x).mul hExp).div_const (Gamma ((j : ℝ) + 1)) using 1
    dsimp [prev, next]
    rw [Gamma_add_one hjreal.ne']
    field_simp [hjreal.ne', (Gamma_pos_of_pos hjreal).ne']
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
    ((hprevCont.sub hnextCont).intervalIntegrable 0 c)]
  simp [next, hjpos.ne']

#print axioms gamma_cdf_sub_succ

end Lemmarc.D001
