import Lemmarc.D001.V33C.Plateau
import Lemmarc.D001.V32.MendoConjecture
import Mathlib.Probability.Distributions.Exponential

open MeasureTheory ProbabilityTheory Real Set

namespace Lemmarc.D001

/-- Mendo's absolute risk at the median numerator, on the original stopped paths. -/
noncomputable def mendoAbsoluteRisk (j : ℕ) (hj : 1 ≤ j) (p : ℝ) : ℝ :=
  ∫ ω, |mendoMedian j hj / (p * ((stoppedTrials j ω : ℝ) - 1)) - 1| ∂bernoulliPathMeasure p

private theorem symmetricLoss_eq_abs (x : ℝ) : asymmAbsLoss 1 1 x = |x - 1| := by
  rcases le_total x 1 with hx | hx
  · rw [abs_of_nonpos (sub_nonpos.mpr hx), asymmAbsLoss, max_eq_left (sub_nonneg.mpr hx),
      max_eq_right (sub_nonpos.mpr hx)]
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr hx), asymmAbsLoss, max_eq_right (sub_nonpos.mpr hx),
      max_eq_left (sub_nonneg.mpr hx)]
    ring

private theorem asymmetricRisk_mendo (j : ℕ) (hj : 1 ≤ j) (p : ℝ) :
    asymmetricRisk j p (mendoMedian j hj) 1 1 = mendoAbsoluteRisk j hj p := by
  unfold asymmetricRisk mendoAbsoluteRisk
  simp only [symmetricLoss_eq_abs, stoppedPayoff]

/-- With the median numerator, exact comparisons have threshold m_r/(r-1). -/
theorem mendo_absoluteRisk_comparison {j : ℕ} (hj : 1 ≤ j) {p₁ p₂ : ℝ}
    (h₁ : 0 < p₁) (h₁₂ : p₁ < p₂) (h₂ : p₂ < 1) :
    mendoAbsoluteRisk j hj p₂ ≤ mendoAbsoluteRisk j hj p₁ ∧
    (mendoAbsoluteRisk j hj p₂ < mendoAbsoluteRisk j hj p₁ ↔ p₁ < mendoMedian j hj / j) ∧
    (mendoAbsoluteRisk j hj p₂ = mendoAbsoluteRisk j hj p₁ ↔ mendoMedian j hj / j ≤ p₁) := by
  simpa only [asymmetricRisk_mendo] using
    (inverseBinomial_asymmetric_comparison hj h₁ h₁₂ h₂ (mendoMedian_spec j hj).1
      (a := 1) (b := 1) zero_lt_one zero_lt_one)

/-- The plateau value applies to each parameter in the exact half-open interval.
Its left endpoint is positive since the median is positive. -/
theorem mendo_absoluteRisk_plateau_value {j : ℕ} (hj : 1 ≤ j) {p : ℝ}
    (hp : p ∈ Ico (mendoMedian j hj / j) 1) :
    mendoAbsoluteRisk j hj p = 1 - mendoMedian j hj / j := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hm := (mendoMedian_spec j hj).1
  simpa only [asymmetricRisk_mendo, one_mul] using
    (inverseBinomial_asymmetric_plateau_value hj ((div_pos hm hj').trans_le hp.1) hp.2
      hm (a := 1) (b := 1) hp.1)

/-- For two successes, the comparison median is the median of an exponential of rate one. -/
theorem mendoMedian_one_eq_log_two : mendoMedian 1 le_rfl = log 2 := by
  have hlog : 0 < log 2 := log_pos (by norm_num)
  apply ((mendoMedian_spec 1 le_rfl).2.2 _ hlog ?_).symm
  change cdf (expMeasure 1) (log 2) = 1 / 2
  rw [cdf_expMeasure_eq zero_lt_one, ite_eq_left hlog.le, one_mul, exp_neg, exp_log (by norm_num)]
  norm_num

/-- The plateau for two successes starts at log 2, strictly inside (0,1). -/
theorem mendo_absoluteRisk_two_successes :
    log 2 ∈ Ioo (0 : ℝ) 1 ∧
    (∀ p₁ p₂ : ℝ, 0 < p₁ → p₁ < p₂ → p₂ < 1 →
      (mendoAbsoluteRisk 1 le_rfl p₂ < mendoAbsoluteRisk 1 le_rfl p₁ ↔ p₁ < log 2) ∧
      (mendoAbsoluteRisk 1 le_rfl p₂ = mendoAbsoluteRisk 1 le_rfl p₁ ↔ log 2 ≤ p₁)) ∧
    ∀ p ∈ Ico (log 2) 1, mendoAbsoluteRisk 1 le_rfl p = 1 - log 2 := by
  refine ⟨⟨log_pos (by norm_num), ?_⟩, ?_, ?_⟩
  · linarith [log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)]
  · intro p₁ p₂ h₁ h₁₂ h₂
    simpa only [mendoMedian_one_eq_log_two, Nat.cast_one, div_one] using
      (mendo_absoluteRisk_comparison (j := 1) le_rfl h₁ h₁₂ h₂).2
  · intro p hp
    have hmem : p ∈ Ico (mendoMedian 1 le_rfl / (1 : ℕ)) 1 := by
      simpa only [mendoMedian_one_eq_log_two, Nat.cast_one, div_one] using hp
    simpa only [mendoMedian_one_eq_log_two, Nat.cast_one, div_one] using
      (mendo_absoluteRisk_plateau_value (j := 1) le_rfl hmem)

end Lemmarc.D001
