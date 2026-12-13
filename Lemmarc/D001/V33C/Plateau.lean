import Lemmarc.D001.V33C.Equality
import Lemmarc.D001.V33C.Losses

open MeasureTheory ProbabilityTheory Set

namespace Lemmarc.D001

/-- Expected excess above h for the original, unclipped stopped estimator. -/
noncomputable def stoppedStopLoss (j : ℕ) (p c h : ℝ) : ℝ :=
  ∫ ω, stopLoss h (stoppedPayoff j p c ω) ∂bernoulliPathMeasure p

theorem stoppedStopLoss_eq_zero {j : ℕ} (hj : 1 ≤ j) {p c h : ℝ}
    (hp : 0 < p) (hc : 0 < c) (hh : c / (p * j) ≤ h) :
    stoppedStopLoss j p c h = 0 := by
  unfold stoppedStopLoss
  have heq (ω : ℕ → Bool) : stopLoss h (stoppedPayoff j p c ω) = 0 :=
    stopLoss_eq_zero_of_le ((stoppedPayoff_mem_Ioc hj hp hc ω).2.trans hh)
  simp only [heq, integral_zero]

/-- Both risks vanish at and above the larger maximum. Below it the comparison is strict. -/
theorem inverseBinomial_stopLoss {j : ℕ} (hj : 1 ≤ j) {p₁ p₂ c h : ℝ}
    (h₁ : 0 < p₁) (h₁₂ : p₁ < p₂) (h₂ : p₂ < 1) (hc : 0 < c) (hh : 0 < h) :
    let R₁ := stoppedStopLoss j p₁ c h
    let R₂ := stoppedStopLoss j p₂ c h
    let M := c / (p₁ * j)
    R₂ ≤ R₁ ∧ (R₂ = R₁ ↔ M ≤ h) ∧ (R₂ < R₁ ↔ h < M) ∧
      (M ≤ h → R₂ = 0 ∧ R₁ = 0) := by
  have hi := stopLoss_integrable (stoppedPayoff_moments hj h₁ (h₁₂.trans h₂) hc).2.1 h
  obtain ⟨_, _, _, _, _, _, _, _, _, hchain⟩ := inverseBinomial_parameter_chain hj h₁ h₁₂ h₂ hc
  obtain ⟨_, _, _, _, _, hfinite, _⟩ := hchain _ (stopLoss_convexOn h)
  have hle : stoppedStopLoss j p₂ c h ≤ stoppedStopLoss j p₁ c h := (hfinite hi).2
  have heq : stoppedStopLoss j p₂ c h = stoppedStopLoss j p₁ c h ↔ c / (p₁ * j) ≤ h :=
    (inverseBinomial_parameter_eq_iff_affine hj h₁ h₁₂ h₂ hc (stopLoss_convexOn h) hi).trans
      (stopLoss_affine_Ioc_iff hh)
  refine ⟨hle, heq, ?_, fun hM ↦ ?_⟩
  · rw [lt_iff_le_and_ne, and_iff_right hle, ne_eq, heq, not_le]
  · have hz := stoppedStopLoss_eq_zero hj h₁ hc hM
    exact ⟨(heq.mpr hM).trans hz, hz⟩

/-- Ordinary asymmetric absolute risk of the unclipped estimator. -/
noncomputable def asymmetricRisk (j : ℕ) (p c a b : ℝ) : ℝ :=
  ∫ ω, asymmAbsLoss a b (stoppedPayoff j p c ω) ∂bernoulliPathMeasure p

theorem asymmetricRisk_eq_stopLoss {j : ℕ} (hj : 1 ≤ j) {p c : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hc : 0 < c) (a b : ℝ) :
    asymmetricRisk j p c a b = a * (1 - c / j) + (a+b) * stoppedStopLoss j p c 1 := by
  obtain ⟨_, hi, hm⟩ := stoppedPayoff_moments hj hp hp1 hc
  simpa only [asymmetricRisk, stoppedStopLoss, hm] using asymmAbsLoss_integral hi a b

private theorem maximum_le_one_iff {j : ℕ} (hj : 1 ≤ j) {p c : ℝ} (hp : 0 < p) :
    c / (p * j) ≤ 1 ↔ c / j ≤ p := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  rw [div_le_iff₀ (mul_pos hp hj'), div_le_iff₀ hj', one_mul]

theorem inverseBinomial_asymmetric_comparison {j : ℕ} (hj : 1 ≤ j) {p₁ p₂ c a b : ℝ}
    (h₁ : 0 < p₁) (h₁₂ : p₁ < p₂) (h₂ : p₂ < 1) (hc : 0 < c) (ha : 0 < a) (hb : 0 < b) :
    let R₁ := asymmetricRisk j p₁ c a b
    let R₂ := asymmetricRisk j p₂ c a b
    R₂ ≤ R₁ ∧ (R₂ < R₁ ↔ p₁ < c / j) ∧ (R₂ = R₁ ↔ c / j ≤ p₁) := by
  obtain ⟨hle, heq, _, _⟩ := inverseBinomial_stopLoss hj h₁ h₁₂ h₂ hc (h := 1) zero_lt_one
  have hz := add_pos ha hb
  have hR : asymmetricRisk j p₂ c a b ≤ asymmetricRisk j p₁ c a b := by
    rw [asymmetricRisk_eq_stopLoss hj (h₁.trans h₁₂) h₂ hc,
      asymmetricRisk_eq_stopLoss hj h₁ (h₁₂.trans h₂) hc]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hle hz.le) _
  have he : asymmetricRisk j p₂ c a b = asymmetricRisk j p₁ c a b ↔ c / j ≤ p₁ := by
    rw [asymmetricRisk_eq_stopLoss hj (h₁.trans h₁₂) h₂ hc,
      asymmetricRisk_eq_stopLoss hj h₁ (h₁₂.trans h₂) hc, add_right_inj,
      mul_right_inj' hz.ne', heq, maximum_le_one_iff hj h₁]
  refine ⟨hR, ?_, he⟩
  rw [lt_iff_le_and_ne, and_iff_right hR, ne_eq, he, not_le]

theorem inverseBinomial_asymmetric_plateau_value {j : ℕ} (hj : 1 ≤ j) {p c a b : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hc : 0 < c) (hplateau : c / j ≤ p) :
    asymmetricRisk j p c a b = a * (1 - c / j) := by
  rw [asymmetricRisk_eq_stopLoss hj hp hp1 hc,
    stoppedStopLoss_eq_zero hj hp hc ((maximum_le_one_iff hj hp).2 hplateau), mul_zero, add_zero]

/-- The threshold is included in the constant interval. When it is at or above one,
the risk is strictly decreasing on the full open parameter domain. -/
theorem inverseBinomial_asymmetric_plateau {j : ℕ} (hj : 1 ≤ j) {c a b : ℝ}
    (hc : 0 < c) (ha : 0 < a) (hb : 0 < b) :
    (c / j < 1 → ∀ p ∈ Ico (c / j) 1, asymmetricRisk j p c a b = a * (1 - c / j)) ∧
    (1 ≤ c / j → StrictAntiOn (fun p ↦ asymmetricRisk j p c a b) (Ioo 0 1)) := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  refine ⟨fun _ p hp ↦ inverseBinomial_asymmetric_plateau_value hj
    ((div_pos hc hj').trans_le hp.1) hp.2 hc hp.1, ?_⟩
  intro hstar p₁ h₁ p₂ h₂ h₁₂
  exact (inverseBinomial_asymmetric_comparison hj h₁.1 h₁₂ h₂.2 hc ha hb).2.1.mpr
    (h₁.2.trans_le hstar)

end Lemmarc.D001
