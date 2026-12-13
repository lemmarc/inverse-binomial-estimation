import Lemmarc.D001.V32.ReciprocalMean
import Mathlib.Probability.CDF

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

namespace Lemmarc.D001

private theorem gamma_withDensity_inv {a : ℝ} (ha : 0 < a) :
    (gammaMeasure (a + 1) 1).withDensity (fun g : ℝ ↦ ENNReal.ofReal g⁻¹) =
      ENNReal.ofReal (1 / a) • gammaMeasure a 1 := by
  have hpdf (s : ℝ) : Measurable (gammaPDF s 1) :=
    (measurable_gammaPDFReal s 1).ennreal_ofReal
  have hinv : Measurable (fun g : ℝ ↦ ENNReal.ofReal g⁻¹) := by fun_prop
  rw [gammaMeasure, ← withDensity_mul volume (hpdf _) hinv]
  change (volume.withDensity _) = ENNReal.ofReal (1 / a) • volume.withDensity (gammaPDF a 1)
  rw [← withDensity_smul _ (hpdf _)]
  apply withDensity_congr_ae
  filter_upwards [volume.ae_ne (0 : ℝ)] with g hg
  rcases lt_or_gt_of_ne hg with hneg | hpos
  · simp [gammaPDF_of_neg hneg]
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, gammaPDF_of_nonneg hpos.le,
    Real.one_rpow, add_sub_cancel_right, one_mul]
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / Gamma (a + 1) * g ^ a * exp (-g)),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / a)]
  congr 1
  rw [Gamma_add_one ha.ne']
  have hpow : g ^ a = g ^ (a - 1) * g := by
    rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
  rw [hpow]
  field_simp [ha.ne', hpos.ne', (Gamma_pos_of_pos ha).ne']

/-- The reciprocal integral up to a cutoff under Gamma(shape j+1, rate 1)
is the Gamma(shape j, rate 1) CDF at that cutoff, scaled by 1/j. -/
theorem gamma_reciprocal_integral_Iic (j : ℕ) (hj : 1 ≤ j) (c : ℝ) :
    (∫ g : ℝ in Iic c, g⁻¹ ∂gammaMeasure ((j : ℝ) + 1) 1) =
      (1 / (j : ℝ)) * cdf (gammaMeasure (j : ℝ) 1) c := by
  have hj' : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  let := isProbabilityMeasure_gammaMeasure hj' zero_lt_one
  let invF := fun g : ℝ ↦ g⁻¹
  have hm : Measurable invF := by dsimp [invF]; fun_prop
  have hpos : ∀ᵐ g ∂(gammaMeasure ((j : ℝ) + 1) 1).restrict (Iic c), 0 < g :=
    ae_mono Measure.restrict_le_self (_root_.Lemmarc.D001.V31.gamma_ae_pos ((j : ℝ) + 1) 1)
  have hn : 0 ≤ᵐ[(gammaMeasure ((j : ℝ) + 1) 1).restrict (Iic c)] invF :=
    hpos.mono fun _ h ↦ inv_nonneg.mpr h.le
  rw [integral_eq_lintegral_of_nonneg_ae hn hm.aestronglyMeasurable,
    ← withDensity_apply _ measurableSet_Iic, gamma_withDensity_inv hj',
    smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), cdf_eq_real, measureReal_def]

/-- Exact normalized absolute risk for the reciprocal of a rate-one Gamma variable. -/
theorem gamma_absoluteRisk (j : ℕ) (hj : 1 ≤ j) (c : ℝ) :
    (∫ g : ℝ, |c / g - 1| ∂gammaMeasure ((j : ℝ) + 1) 1) =
      (c / (j : ℝ)) * (2 * cdf (gammaMeasure (j : ℝ) 1) c - 1) +
        1 - 2 * cdf (gammaMeasure ((j : ℝ) + 1) 1) c := by
  have hj' : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have ha : 1 < (j : ℝ) + 1 := by linarith
  let μ := gammaMeasure ((j : ℝ) + 1) 1
  let δ (g : ℝ) := c / g - 1
  let : IsProbabilityMeasure μ :=
    isProbabilityMeasure_gammaMeasure (zero_lt_one.trans ha) zero_lt_one
  obtain ⟨hYi, hYm⟩ := gamma_scaled_reciprocal_mean ha zero_lt_one c
  simp only [mul_one, add_sub_cancel_right] at hYm
  have hδi : Integrable δ μ := hYi.sub (integrable_const 1)
  have hδm : (∫ g, δ g ∂μ) = c / (j : ℝ) - 1 := by
    change (∫ g, c / g - 1 ∂μ) = _
    rw [integral_sub hYi (integrable_const 1), show (∫ g, c / g ∂μ) = _ from hYm]
    simp
  have hδlower : (∫ g in Iic c, δ g ∂μ) =
      (c / (j : ℝ)) * cdf (gammaMeasure (j : ℝ) 1) c - cdf μ c := by
    change (∫ g in Iic c, c / g - 1 ∂μ) = _
    rw [integral_sub hYi.restrict (integrable_const 1), setIntegral_const,
      ← cdf_eq_real μ c]
    simp only [smul_eq_mul, mul_one, div_eq_mul_inv c, integral_const_mul]
    rw [show (∫ g : ℝ in Iic c, g⁻¹ ∂μ) = _ from
      gamma_reciprocal_integral_Iic j hj c]
    ring
  have hsplit : (fun g ↦ |δ g|) =ᵐ[μ] fun g ↦ 2 * (Iic c).indicator δ g - δ g := by
    filter_upwards [_root_.Lemmarc.D001.V31.gamma_ae_pos ((j : ℝ) + 1) 1] with g hg
    by_cases hgc : g ∈ Iic c
    · have hδg : 0 ≤ δ g := sub_nonneg.mpr ((le_div_iff₀ hg).mpr (by simpa using hgc))
      rw [indicator_of_mem hgc, abs_of_nonneg hδg]
      ring
    · have hg' : c < g := lt_of_not_ge hgc
      have hδg : δ g ≤ 0 := sub_nonpos.mpr ((div_le_iff₀ hg).mpr (by simpa using hg'.le))
      simp [indicator_of_notMem hgc, abs_of_nonpos hδg]
  change (∫ g, |δ g| ∂μ) = _
  rw [integral_congr_ae hsplit, integral_sub ((hδi.indicator measurableSet_Iic).const_mul 2)
    hδi, integral_const_mul, integral_indicator measurableSet_Iic, hδlower, hδm]
  change 2 * ((c / (j : ℝ)) * cdf (gammaMeasure (j : ℝ) 1) c - cdf μ c) -
      (c / (j : ℝ) - 1) = (c / (j : ℝ)) * (2 * cdf (gammaMeasure (j : ℝ) 1) c - 1) +
        1 - 2 * cdf μ c
  ring

end Lemmarc.D001
