import Lemmarc.D001.V34B.Bounds
import Lemmarc.D001.V34B.Risk
import Lemmarc.D001.V34B.Quantile

open MeasureTheory ProbabilityTheory Set Real

namespace Lemmarc.D001.V34B

open V34A

private theorem stopLoss_support (u v : ℝ) (S : Prop) [Decidable S]
    (hs : S ↔ 1 ≤ u) :
    stopLoss 1 u + (if S then v-u else 0) ≤ stopLoss 1 v := by
  unfold stopLoss
  by_cases h : S
  · rw [ite_eq_left h, max_eq_left (sub_nonneg.mpr (hs.mp h))]
    linarith [le_max_left (v-1) 0]
  · rw [ite_eq_right h, max_eq_right (sub_nonpos.mpr (le_of_not_ge (fun hh ↦ h (hs.mpr hh))))]
    simp

/-- The integral of the pointwise hinge minorant gives a supporting line in the numerator. -/
theorem gammaRisk_support {j : ℕ} {q t a b : ℝ} (hq : 0 < q) (hqr : q < (j : ℝ)+1)
    (ht : 0 < t) (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    gammaRisk j q (t^q) a b + (c-t^q) * gammaRatio ((j:ℝ)+1) q *
      ((a+b) * cdf (gammaMeasure ((j:ℝ)+1-q) 1) t - a) ≤ gammaRisk j q c a b := by
  let μ := gammaMeasure ((j:ℝ)+1) 1
  let : IsProbabilityMeasure μ := isProbabilityMeasure_gammaMeasure (by positivity) zero_lt_one
  let := isProbabilityMeasure_gammaMeasure (sub_pos.mpr hqr) zero_lt_one
  have hi (d : ℝ) : Integrable (gammaPayoff q d) μ := (gammaPayoff_mean hq hqr d).1
  have hh (d : ℝ) : Integrable (fun x ↦ stopLoss 1 (gammaPayoff q d x)) μ :=
    stopLoss_integrable (hi d) 1
  have hdiff := (hi (c-t^q)).indicator (measurableSet_Iic (a := t))
  have hle : (∫ x, stopLoss 1 (gammaPayoff q (t^q) x) ∂μ) +
      (∫ x in Iic t, gammaPayoff q (c-t^q) x ∂μ) ≤ ∫ x, stopLoss 1 (gammaPayoff q c x) ∂μ := by
    rw [← integral_indicator measurableSet_Iic, ← integral_add (hh _) hdiff]
    apply integral_mono_ae ((hh _).add hdiff) (hh _)
    filter_upwards [V31.gamma_ae_pos ((j:ℝ)+1) 1] with x hx
    have hden := Real.rpow_pos_of_pos hx q
    have hth : x ≤ t ↔ 1 ≤ gammaPayoff q (t^q) x := by
      rw [gammaPayoff, le_div_iff₀ hden, one_mul, Real.rpow_le_rpow_iff hx.le ht.le hq]
    simpa only [Pi.add_apply, indicator_apply, mem_Iic, gammaPayoff, sub_div] using
      stopLoss_support (gammaPayoff q (t^q) x) (gammaPayoff q c x) (x ≤ t) hth
  change _ + (∫ x in Iic t, gammaPayoff q (c-t^q) x ∂gammaMeasure ((j:ℝ)+1) 1) ≤ _ at hle
  rw [gammaPayoff_setIntegral hq hqr _ measurableSet_Iic, ← cdf_eq_real] at hle
  have hrepr (d : ℝ) : gammaRisk j q d a b = a*(1 - d * gammaRatio ((j:ℝ)+1) q) +
      (a+b)*(∫ x, stopLoss 1 (gammaPayoff q d x) ∂μ) := by
    have h := asymmAbsLoss_integral (hi d) a b
    rw [show (∫ x, gammaPayoff q d x ∂μ) = mean j q d from (gammaPayoff_mean hq hqr d).2] at h
    exact h
  rw [hrepr, hrepr]
  linarith only [mul_le_mul_of_nonneg_left hle (add_pos ha hb).le]

/-- The positive Gamma-risk optimizer is strict against every other positive numerator. -/
theorem gammaRisk_strict_min {j : ℕ} {q m a b c : ℝ} (hq : 0 < q) (hqr : q < (j : ℝ)+1)
    (hm : 0 < m) (ha : 0 < a) (hb : 0 < b)
    (hF : cdf (gammaMeasure ((j:ℝ)+1-q) 1) m = a/(a+b))
    (hc : 0 < c) (hne : c ≠ m^q) :
    gammaRisk j q (m^q) a b < gammaRisk j q c a b := by
  let F := cdf (gammaMeasure ((j:ℝ)+1-q) 1)
  have hab := add_pos ha hb
  have hzero : (a+b)*F m = a := by
    change (a+b)*cdf _ m = a
    rw [hF]
    field_simp [hab.ne']
  have hmin (d : ℝ) : gammaRisk j q (m^q) a b ≤ gammaRisk j q d a b := by
    have h := gammaRisk_support hq hqr hm ha hb d
    change _ + _ * ((a+b)*F m - a) ≤ _ at h
    simpa [hzero] using h
  let z := c ^ q⁻¹
  have hz : 0 < z := Real.rpow_pos_of_pos hc _
  have hzc : z^q = c := Real.rpow_inv_rpow hc.le hq.ne'
  have hzm : z ≠ m := fun he ↦ hne (he ▸ hzc.symm)
  have hmono : StrictMonoOn F (Ioi 0) := gammaCDF_strictMonoOn (sub_pos.mpr hqr)
  have hratio := gammaRatio_pos hq hqr
  rcases lt_or_gt_of_ne hzm with h | h
  · obtain ⟨t, hzt, htm⟩ := exists_between h
    have ht := hz.trans hzt
    have hnum : c < t^q := hzc ▸ Real.rpow_lt_rpow hz.le hzt hq
    have hsign : (a+b)*F t - a < 0 := by
      linarith only [mul_lt_mul_of_pos_left (hmono ht hm htm) hab, hzero]
    have hprod := mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (sub_neg.mpr hnum) hratio) hsign
    exact (hmin (t^q)).trans_lt ((lt_add_of_pos_right _ hprod).trans_le
      (gammaRisk_support hq hqr ht ha hb c))
  · obtain ⟨t, hmt, htz⟩ := exists_between h
    have ht := hm.trans hmt
    have hnum : t^q < c := hzc ▸ Real.rpow_lt_rpow ht.le htz hq
    have hsign : 0 < (a+b)*F t - a := by
      linarith only [mul_lt_mul_of_pos_left (hmono hm ht hmt) hab, hzero]
    have hprod := mul_pos (mul_pos (sub_pos.mpr hnum) hratio) hsign
    exact (hmin (t^q)).trans_lt ((lt_add_of_pos_right _ hprod).trans_le
      (gammaRisk_support hq hqr ht ha hb c))

end Lemmarc.D001.V34B
