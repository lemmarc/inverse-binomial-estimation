import Lemmarc.D001.V34A.StoppedEquality
import Lemmarc.D001.V33C.Losses

open MeasureTheory Set

namespace Lemmarc.D001.V34A

/-- Stop-loss risk of the fractional, unclipped estimator on Bernoulli paths. -/
noncomputable def stoppedStopLoss (j : ℕ) (p q c h : ℝ) : ℝ :=
  ∫ ω, stopLoss h (stoppedPayoff j p q c ω) ∂bernoulliPathMeasure p

theorem stoppedStopLoss_eq_zero {j : ℕ} {p q c h : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hqr : q < (j : ℝ) + 1) (hc : 0 < c)
    (hh : mean j q c / p ^ q ≤ h) : stoppedStopLoss j p q c h = 0 := by
  have heq (ω : ℕ → Bool) : stopLoss h (stoppedPayoff j p q c ω) = 0 := by
    rw [stoppedPayoff_eq_count]
    exact stopLoss_eq_zero_of_le ((countPayoff_mem_Ioc hp hq hqr hc _).2.trans hh)
  simp only [stoppedStopLoss, heq, integral_zero]

theorem stopped_stopLoss_comparison {j : ℕ} {p₁ p₂ q c h : ℝ}
    (h₁ : 0 < p₁) (h₁₂ : p₁ < p₂) (h₂ : p₂ < 1)
    (hq : 0 < q) (hqr : q < (j : ℝ) + 1) (hc : 0 < c) (hh : 0 < h) :
    let R₁ := stoppedStopLoss j p₁ q c h
    let R₂ := stoppedStopLoss j p₂ q c h
    let M := mean j q c / p₁ ^ q
    R₂ ≤ R₁ ∧ (R₂ = R₁ ↔ M ≤ h) ∧ (R₂ < R₁ ↔ h < M) ∧
      (M ≤ h → R₂ = 0 ∧ R₁ = 0) := by
  have hi := stopLoss_integrable (stoppedPayoff_moments h₁ (h₁₂.trans h₂) hq hqr hc).2.1 h
  obtain ⟨_, _, _, _, _, hfinite, _⟩ := stopped_parameter_chain h₁ h₁₂ h₂ hq hqr hc
    (stopLoss_convexOn h)
  have hle : stoppedStopLoss j p₂ q c h ≤ stoppedStopLoss j p₁ q c h := (hfinite hi).2
  have heq : stoppedStopLoss j p₂ q c h = stoppedStopLoss j p₁ q c h ↔ mean j q c / p₁ ^ q ≤ h :=
    (stopped_parameter_eq_iff_affine h₁ h₁₂ h₂ hq hqr hc (stopLoss_convexOn h) hi).trans
      (stopLoss_affine_Ioc_iff hh)
  refine ⟨hle, heq, ?_, fun hM ↦ ?_⟩
  · rw [lt_iff_le_and_ne, and_iff_right hle, ne_eq, heq, not_le]
  · have hz := stoppedStopLoss_eq_zero h₁ hq hqr hc hM
    exact ⟨(heq.mpr hM).trans hz, hz⟩

noncomputable def asymmetricRisk (j : ℕ) (p q c a b : ℝ) : ℝ :=
  ∫ ω, asymmAbsLoss a b (stoppedPayoff j p q c ω) ∂bernoulliPathMeasure p

noncomputable def plateauThreshold (j : ℕ) (q c : ℝ) : ℝ := mean j q c ^ (1 / q)

theorem plateauThreshold_one {j : ℕ} (hj : 1 ≤ j) (c : ℝ) : plateauThreshold j 1 c = c / j := by
  simp [plateauThreshold, mean_one hj]

theorem asymmetricRisk_eq_stopLoss {j : ℕ} {p q c : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hq : 0 < q) (hqr : q < (j : ℝ) + 1) (hc : 0 < c) (a b : ℝ) :
    asymmetricRisk j p q c a b = a * (1 - mean j q c) + (a+b) * stoppedStopLoss j p q c 1 := by
  obtain ⟨_, hi, hm⟩ := stoppedPayoff_moments hp hp1 hq hqr hc
  simpa only [asymmetricRisk, stoppedStopLoss, hm] using asymmAbsLoss_integral hi a b

theorem maximum_le_one_iff {j : ℕ} {p q c : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hqr : q < (j : ℝ) + 1) (hc : 0 < c) :
    mean j q c / p ^ q ≤ 1 ↔ plateauThreshold j q c ≤ p := by
  rw [div_le_one (Real.rpow_pos_of_pos hp q), plateauThreshold, one_div,
    Real.rpow_inv_le_iff_of_pos (mean_pos hq hqr hc).le hp.le hq]

theorem stopped_asymmetric_comparison {j : ℕ} {p₁ p₂ q c a b : ℝ}
    (h₁ : 0 < p₁) (h₁₂ : p₁ < p₂) (h₂ : p₂ < 1)
    (hq : 0 < q) (hqr : q < (j : ℝ) + 1) (hc : 0 < c) (ha : 0 < a) (hb : 0 < b) :
    let R₁ := asymmetricRisk j p₁ q c a b
    let R₂ := asymmetricRisk j p₂ q c a b
    R₂ ≤ R₁ ∧ (R₂ < R₁ ↔ p₁ < plateauThreshold j q c) ∧
      (R₂ = R₁ ↔ plateauThreshold j q c ≤ p₁) := by
  obtain ⟨hle, heq, _, _⟩ := stopped_stopLoss_comparison h₁ h₁₂ h₂ hq hqr hc (h := 1) zero_lt_one
  have hz := add_pos ha hb
  have hR : asymmetricRisk j p₂ q c a b ≤ asymmetricRisk j p₁ q c a b := by
    rw [asymmetricRisk_eq_stopLoss (h₁.trans h₁₂) h₂ hq hqr hc,
      asymmetricRisk_eq_stopLoss h₁ (h₁₂.trans h₂) hq hqr hc]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hle hz.le) _
  have he : asymmetricRisk j p₂ q c a b = asymmetricRisk j p₁ q c a b ↔
      plateauThreshold j q c ≤ p₁ := by
    rw [asymmetricRisk_eq_stopLoss (h₁.trans h₁₂) h₂ hq hqr hc,
      asymmetricRisk_eq_stopLoss h₁ (h₁₂.trans h₂) hq hqr hc, add_right_inj,
      mul_right_inj' hz.ne', heq, maximum_le_one_iff h₁ hq hqr hc]
  refine ⟨hR, ?_, he⟩
  rw [lt_iff_le_and_ne, and_iff_right hR, ne_eq, he, not_le]

theorem stopped_asymmetric_plateau_value {j : ℕ} {p q c a b : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hq : 0 < q) (hqr : q < (j : ℝ) + 1) (hc : 0 < c)
    (hplateau : plateauThreshold j q c ≤ p) :
    asymmetricRisk j p q c a b = a * (1 - mean j q c) := by
  rw [asymmetricRisk_eq_stopLoss hp hp1 hq hqr hc,
    stoppedStopLoss_eq_zero hp hq hqr hc ((maximum_le_one_iff hp hq hqr hc).2 hplateau),
    mul_zero, add_zero]

/-- The threshold belongs to the plateau when below one.
At or above one the risk is strictly decreasing on the entire probability domain. -/
theorem stopped_asymmetric_plateau {j : ℕ} {q c a b : ℝ}
    (hq : 0 < q) (hqr : q < (j : ℝ) + 1) (hc : 0 < c) (ha : 0 < a) (hb : 0 < b) :
    (plateauThreshold j q c < 1 → ∀ p ∈ Ico (plateauThreshold j q c) 1,
      asymmetricRisk j p q c a b = a * (1 - mean j q c)) ∧
    (1 ≤ plateauThreshold j q c → StrictAntiOn (fun p ↦ asymmetricRisk j p q c a b) (Ioo 0 1)) := by
  have hpos : 0 < plateauThreshold j q c := Real.rpow_pos_of_pos (mean_pos hq hqr hc) _
  refine ⟨fun _ p hp ↦ stopped_asymmetric_plateau_value (hpos.trans_le hp.1) hp.2 hq hqr hc hp.1, ?_⟩
  intro hstar p₁ h₁ p₂ h₂ h₁₂
  exact (stopped_asymmetric_comparison h₁.1 h₁₂ h₂.2 hq hqr hc ha hb).2.1.mpr
    (h₁.2.trans_le hstar)

end Lemmarc.D001.V34A
