import Lemmarc.D001.V34A.Moments
import Lemmarc.D001.V33C.Losses
import Lemmarc.D001.V32.MendoConjecture
import Lemmarc.D001.V33A.GammaSupport

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

namespace Lemmarc.D001.V34B

/-- Tilting the unit-rate Gamma density by an inverse real power lowers the shape by that power. -/
theorem gamma_withDensity_inversePower {r q : ℝ} (hq : 0 < q) (hqr : q < r) :
    (gammaMeasure r 1).withDensity (fun x : ℝ ↦ ENNReal.ofReal (x ^ (-q))) =
      ENNReal.ofReal (V34A.gammaRatio r q) • gammaMeasure (r - q) 1 := by
  have hr := hq.trans hqr
  have hs := sub_pos.mpr hqr
  have hpdf (s : ℝ) : Measurable (gammaPDF s 1) :=
    (measurable_gammaPDFReal s 1).ennreal_ofReal
  have hi : Measurable (fun x : ℝ ↦ ENNReal.ofReal (x ^ (-q))) := by fun_prop
  rw [gammaMeasure, ← withDensity_mul volume (hpdf _) hi]
  change volume.withDensity _ =
    ENNReal.ofReal (V34A.gammaRatio r q) • volume.withDensity (gammaPDF (r - q) 1)
  rw [← withDensity_smul _ (hpdf _)]
  apply withDensity_congr_ae
  filter_upwards [volume.ae_ne (0 : ℝ)] with x hx
  rcases lt_or_gt_of_ne hx with hx | hx
  · simp [gammaPDF_of_neg hx]
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, gammaPDF_of_nonneg hx.le,
    Real.one_rpow, one_mul]
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / Gamma r * x ^ (r - 1) * exp (-x)),
    ← ENNReal.ofReal_mul (V34A.gammaRatio_pos hq hqr).le]
  congr 1
  rw [show r - 1 = (r - q - 1) + q by ring, Real.rpow_add hx, Real.rpow_neg hx.le]
  unfold V34A.gammaRatio
  field_simp [(Gamma_pos_of_pos hr).ne', (Gamma_pos_of_pos hs).ne',
    (Real.rpow_pos_of_pos hx q).ne']

/-- The first moment restricted to any measurable event is its probability under the tilted law
times the unrestricted first moment. -/
theorem gammaPayoff_setIntegral {r q : ℝ} (hq : 0 < q) (hqr : q < r) (c : ℝ)
    {s : Set ℝ} (hs : MeasurableSet s) :
    (∫ x in s, V34A.gammaPayoff q c x ∂gammaMeasure r 1) =
      c * V34A.gammaRatio r q * (gammaMeasure (r - q) 1).real s := by
  have hpos : ∀ᵐ x ∂(gammaMeasure r 1).restrict s, 0 < x :=
    ae_mono Measure.restrict_le_self (V31.gamma_ae_pos r 1)
  have hi : Measurable (fun x : ℝ ↦ x ^ (-q)) := by fun_prop
  have hn : 0 ≤ᵐ[(gammaMeasure r 1).restrict s] (fun x : ℝ ↦ x ^ (-q)) :=
    hpos.mono fun x hx ↦ Real.rpow_nonneg hx.le _
  have he := hpos.mono fun x hx ↦ show V34A.gammaPayoff q c x = c * x ^ (-q) by
    rw [V34A.gammaPayoff, Real.rpow_neg hx.le, div_eq_mul_inv]
  rw [integral_congr_ae he, integral_const_mul,
    integral_eq_lintegral_of_nonneg_ae hn hi.aestronglyMeasurable, ← withDensity_apply _ hs,
    gamma_withDensity_inversePower hq hqr, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (V34A.gammaRatio_pos hq hqr).le, measureReal_def, mul_assoc]

/-- Split the asymmetric risk at the positive crossing point. Every positive numerator is
represented by a unique crossing point when the exponent is positive. -/
theorem gammaRisk_split {r q m : ℝ} (hq : 0 < q) (hqr : q < r) (hm : 0 < m) (a b : ℝ) :
    (∫ x, asymmAbsLoss a b (V34A.gammaPayoff q (m ^ q) x) ∂gammaMeasure r 1) =
      a - (a+b) * cdf (gammaMeasure r 1) m +
        (m ^ q) * V34A.gammaRatio r q * ((a+b) * cdf (gammaMeasure (r-q) 1) m - a) := by
  let μ := gammaMeasure r 1
  let Y := V34A.gammaPayoff q (m ^ q)
  let : IsProbabilityMeasure μ := isProbabilityMeasure_gammaMeasure (hq.trans hqr) zero_lt_one
  let := isProbabilityMeasure_gammaMeasure (sub_pos.mpr hqr) zero_lt_one
  obtain ⟨hi, hmean⟩ := V34A.gammaPayoff_moment hq hqr zero_lt_one (m ^ q)
  have hinge : (fun x ↦ stopLoss 1 (Y x)) =ᵐ[μ]
      (Iic m).indicator (fun x ↦ Y x - 1) := by
    filter_upwards [V31.gamma_ae_pos r 1] with x hx
    have hp := Real.rpow_pos_of_pos hx q
    by_cases hxm : x ∈ Iic m
    · have hy : 1 ≤ Y x := (le_div_iff₀ hp).mpr (by
        simpa using Real.rpow_le_rpow hx.le hxm hq.le)
      rw [indicator_of_mem hxm, stopLoss, max_eq_left (sub_nonneg.mpr hy)]
    · have hmx : m ≤ x := (lt_of_not_ge hxm).le
      have hy : Y x ≤ 1 := (div_le_iff₀ hp).mpr (by
        simpa using Real.rpow_le_rpow hm.le hmx hq.le)
      rw [indicator_of_notMem hxm, stopLoss_eq_zero_of_le hy]
  change (∫ x, asymmAbsLoss a b (Y x) ∂μ) = _
  rw [asymmAbsLoss_integral (show Integrable Y μ from hi), integral_congr_ae hinge,
    integral_indicator measurableSet_Iic, integral_sub hi.restrict (integrable_const 1),
    setIntegral_const, smul_eq_mul, mul_one, ← cdf_eq_real μ m]
  change a * (1 - ∫ x, V34A.gammaPayoff q (m ^ q) x ∂gammaMeasure r 1) +
    (a+b) * ((∫ x in Iic m, V34A.gammaPayoff q (m ^ q) x ∂gammaMeasure r 1) -
      cdf (gammaMeasure r 1) m) = _
  rw [hmean, gammaPayoff_setIntegral hq hqr _ measurableSet_Iic, ← cdf_eq_real, Real.one_rpow]
  ring

/-- The exact risk formula in the original positive numerator parameter. -/
theorem gammaRisk_of_numerator {r q c : ℝ} (hq : 0 < q) (hqr : q < r)
    (hc : 0 < c) (a b : ℝ) :
    (∫ x, asymmAbsLoss a b (V34A.gammaPayoff q c x) ∂gammaMeasure r 1) =
      a - (a+b) * cdf (gammaMeasure r 1) (c ^ (1/q)) +
        c * V34A.gammaRatio r q * ((a+b) * cdf (gammaMeasure (r-q) 1) (c ^ (1/q)) - a) := by
  simpa only [one_div, Real.rpow_inv_rpow hc.le hq.ne'] using
    gammaRisk_split hq hqr (Real.rpow_pos_of_pos hc (1/q)) a b

/-- Multiplication by the inverse-power density converts the loss to weighted absolute deviation. -/
theorem gammaRisk_reweight {r q : ℝ} (hq : 0 < q) (hqr : q < r) (a b c : ℝ) :
    (∫ x, asymmAbsLoss a b (V34A.gammaPayoff q c x) ∂gammaMeasure r 1) =
      V34A.gammaRatio r q * ∫ x, a * max (x ^ q - c) 0 + b * max (c - x ^ q) 0
        ∂gammaMeasure (r-q) 1 := by
  let f := fun x : ℝ ↦ a * max (x ^ q - c) 0 + b * max (c - x ^ q) 0
  let w := fun x : ℝ ↦ ENNReal.ofReal (x ^ (-q))
  have hw : Measurable w := by dsimp [w]; fun_prop
  have heq : (fun x ↦ asymmAbsLoss a b (V34A.gammaPayoff q c x)) =ᵐ[gammaMeasure r 1]
      fun x ↦ (w x).toReal • f x := by
    filter_upwards [V31.gamma_ae_pos r 1] with x hx
    have hp := Real.rpow_pos_of_pos hx q
    simp only [w, f, ENNReal.toReal_ofReal (inv_nonneg.mpr hp.le),
      Real.rpow_neg hx.le, smul_eq_mul, asymmAbsLoss, V34A.gammaPayoff]
    rcases le_total c (x ^ q) with h | h
    · have h' : c / x ^ q ≤ 1 := (div_le_one hp).mpr h
      rw [max_eq_left (sub_nonneg.mpr h'), max_eq_right (sub_nonpos.mpr h'),
        max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
      field_simp
      ring
    · have h' : 1 ≤ c / x ^ q := (one_le_div hp).mpr h
      rw [max_eq_right (sub_nonpos.mpr h'), max_eq_left (sub_nonneg.mpr h'),
        max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
      field_simp
      ring
  rw [integral_congr_ae heq, ← integral_withDensity_eq_integral_toReal_smul hw
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top) f, gamma_withDensity_inversePower hq hqr,
    integral_smul_measure, ENNReal.toReal_ofReal (V34A.gammaRatio_pos hq hqr).le]
  rfl

/-- The comparison loss has a finite first moment and a strictly positive mean. -/
theorem gammaRisk_integrable_pos {r q m a b : ℝ} (hq : 0 < q) (hqr : q < r)
    (hm : 0 < m) (ha : 0 < a) (hb : 0 < b) :
    Integrable (asymmAbsLoss a b ∘ V34A.gammaPayoff q (m ^ q)) (gammaMeasure r 1) ∧
    0 < ∫ x, asymmAbsLoss a b (V34A.gammaPayoff q (m ^ q) x) ∂gammaMeasure r 1 := by
  let := isProbabilityMeasure_gammaMeasure (hq.trans hqr) zero_lt_one
  have hi := asymmAbsLoss_integrable (V34A.gammaPayoff_moment hq hqr zero_lt_one (m ^ q)).1 a b
  refine ⟨hi, (integral_pos_iff_support_of_nonneg (fun x ↦ ?_) hi).mpr ?_⟩
  · unfold Function.comp asymmAbsLoss
    exact add_nonneg (mul_nonneg ha.le (le_max_right _ _)) (mul_nonneg hb.le (le_max_right _ _))
  · have hmass := gammaMeasure_open_pos (hq.trans hqr) zero_lt_one (isOpen_Ioi (a := m))
      nonempty_Ioi (Ioi_subset_Ioi hm.le)
    refine hmass.trans_le (measure_mono fun x (hx : m < x) ↦ ?_)
    have hxpos := hm.trans hx
    have hpay : V34A.gammaPayoff q (m^q) x < 1 :=
      (div_lt_one (Real.rpow_pos_of_pos hxpos q)).mpr (Real.rpow_lt_rpow hm.le hx hq)
    change a * max (1 - V34A.gammaPayoff q (m^q) x) 0 +
      b * max (V34A.gammaPayoff q (m^q) x - 1) 0 ≠ 0
    exact (add_pos_of_pos_of_nonneg (mul_pos ha ((sub_pos.mpr hpay).trans_le (le_max_left _ _)))
      (mul_nonneg hb.le (le_max_right _ _))).ne'

/-- At the weighted quantile the coefficient of the tilted first moment vanishes. -/
theorem gammaRisk_at_quantile {r q m a b : ℝ} (hq : 0 < q) (hqr : q < r)
    (hm : 0 < m) (ha : 0 < a) (hb : 0 < b)
    (hF : cdf (gammaMeasure (r-q) 1) m = a / (a+b)) :
    (∫ x, asymmAbsLoss a b (V34A.gammaPayoff q (m ^ q) x) ∂gammaMeasure r 1) =
      a - (a+b) * cdf (gammaMeasure r 1) m := by
  rw [gammaRisk_split hq hqr hm, hF, show (a+b) * (a/(a+b)) = a by field_simp]
  ring

theorem gammaRisk_at_quantile_sub {r q m a b : ℝ} (hq : 0 < q) (hqr : q < r)
    (hm : 0 < m) (ha : 0 < a) (hb : 0 < b)
    (hF : cdf (gammaMeasure (r-q) 1) m = a / (a+b)) :
    (∫ x, asymmAbsLoss a b (V34A.gammaPayoff q (m ^ q) x) ∂gammaMeasure r 1) =
      (a+b) * (cdf (gammaMeasure (r-q) 1) m - cdf (gammaMeasure r 1) m) := by
  rw [gammaRisk_at_quantile hq hqr hm ha hb hF, mul_sub, hF,
    show (a+b) * (a/(a+b)) = a by field_simp]

/-- For one inverse power the CDF difference is the Gamma boundary term. -/
theorem gammaRisk_one_at_quantile {j : ℕ} (hj : 1 ≤ j) {m a b : ℝ}
    (hm : 0 < m) (ha : 0 < a) (hb : 0 < b)
    (hF : cdf (gammaMeasure (j : ℝ) 1) m = a / (a+b)) :
    (∫ x, asymmAbsLoss a b (m / x) ∂gammaMeasure ((j : ℝ) + 1) 1) =
      (a+b) * (m ^ j * exp (-m) / Gamma ((j : ℝ) + 1)) := by
  have hj' : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have h := gammaRisk_at_quantile_sub (r := (j : ℝ) + 1) zero_lt_one (by linarith)
    hm ha hb (by simpa using hF)
  simpa only [Real.rpow_one, V34A.gammaPayoff_one, add_sub_cancel_right,
    gamma_cdf_sub_succ j hj hm] using h

/-- The symmetric unit weights and one inverse power give Mendo's median constant. -/
theorem gammaRisk_mendoMedian {j : ℕ} (hj : 1 ≤ j) :
    let m := mendoMedian j hj
    (∫ x, asymmAbsLoss 1 1 (m / x) ∂gammaMeasure ((j : ℝ) + 1) 1) =
      2 * m ^ j * exp (-m) / Gamma ((j : ℝ) + 1) := by
  dsimp only
  obtain ⟨hm, hF, _⟩ := mendoMedian_spec j hj
  rw [gammaRisk_one_at_quantile hj hm zero_lt_one zero_lt_one (by norm_num; exact hF)]
  ring

end Lemmarc.D001.V34B
