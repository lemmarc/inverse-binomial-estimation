import Mathlib.Probability.Distributions.Gamma

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

namespace Lemmarc.D001.V31

theorem reciprocal_gamma_ratio {a : ℝ} (ha : 1 < a) :
    Gamma (a - 1) / Gamma a = 1 / (a - 1) := by
  have hpos : 0 < a - 1 := sub_pos.mpr ha
  have hrec := Gamma_add_one hpos.ne'
  rw [sub_add_cancel] at hrec
  rw [hrec]
  field_simp [(Gamma_pos_of_pos hpos).ne']

theorem gamma_exponential_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ x : ℝ in Ioi 0, x ^ (a - 1) * exp (-(b * x))) = (1 / b) ^ a * Gamma a :=
  integral_rpow_mul_exp_neg_mul_Ioi ha hb

theorem gamma_inverse_moment {a b q : ℝ} (hq : 0 < q) (hqa : q < a) (hb : 0 < b) :
    (∫⁻ x : ℝ, ENNReal.ofReal (x ^ (-q)) ∂gammaMeasure a b) =
      ENNReal.ofReal (b ^ q * Gamma (a - q) / Gamma a) := by
  have ha := hq.trans hqa
  have haq := sub_pos.mpr hqa
  have hc : 0 ≤ b ^ q * Gamma (a - q) / Gamma a := by positivity
  have hpdf : Measurable (gammaPDF a b) := (measurable_gammaPDFReal a b).ennreal_ofReal
  have hinv : Measurable (fun x : ℝ ↦ ENNReal.ofReal (x ^ (-q))) := by fun_prop
  rw [gammaMeasure, lintegral_withDensity_eq_lintegral_mul volume hpdf hinv]
  calc
    _ = ∫⁻ x : ℝ, ENNReal.ofReal (b ^ q * Gamma (a - q) / Gamma a) *
        gammaPDF (a - q) b x := by
      apply lintegral_congr_ae
      filter_upwards [volume.ae_ne (0 : ℝ)] with x hx
      rcases lt_or_gt_of_ne hx with hneg | hpos
      · simp [gammaPDF_of_neg hneg]
      · simp only [Pi.mul_apply, gammaPDF_of_nonneg hpos.le]
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ b ^ a / Gamma a *
          x ^ (a - 1) * exp (-(b * x))), ← ENNReal.ofReal_mul hc]
        congr 1
        have hpow : b ^ a = b ^ q * b ^ (a - q) := by
          rw [← Real.rpow_add hb, show q + (a - q) = a by ring]
        rw [hpow, show a - 1 = (a - q - 1) + q by ring, Real.rpow_add hpos,
          Real.rpow_neg hpos.le]
        field_simp [(Gamma_pos_of_pos ha).ne', (Gamma_pos_of_pos haq).ne',
          (Real.rpow_pos_of_pos hpos q).ne']
    _ = _ := by
      have hpdfShift : Measurable (gammaPDF (a - q) b) :=
        (measurable_gammaPDFReal (a - q) b).ennreal_ofReal
      rw [lintegral_const_mul _ hpdfShift,
        lintegral_gammaPDF_eq_one haq hb, mul_one]

theorem gamma_ae_pos (a b : ℝ) : ∀ᵐ x ∂gammaMeasure a b, 0 < x := by
  change ∀ᵐ x ∂(volume.withDensity (gammaPDF a b)), 0 < x
  have hpdf : Measurable (gammaPDF a b) := (measurable_gammaPDFReal a b).ennreal_ofReal
  rw [ae_withDensity_iff hpdf]
  filter_upwards [volume.ae_ne (0 : ℝ)] with x hx hn
  exact (lt_or_gt_of_ne hx).resolve_left (fun h ↦ hn (gammaPDF_of_neg h))

theorem gamma_inverse_moment_real {a b q : ℝ} (hq : 0 < q) (hqa : q < a) (hb : 0 < b) :
    Integrable (fun x : ℝ ↦ x ^ (-q)) (gammaMeasure a b) ∧
      (∫ x : ℝ, x ^ (-q) ∂gammaMeasure a b) = b ^ q * Gamma (a - q) / Gamma a := by
  have ha := hq.trans hqa
  have haq := sub_pos.mpr hqa
  have hmeas : Measurable (fun x : ℝ ↦ x ^ (-q)) := by fun_prop
  have hnonneg : 0 ≤ᵐ[gammaMeasure a b] (fun x : ℝ ↦ x ^ (-q)) :=
    (gamma_ae_pos a b).mono fun _ hx ↦ Real.rpow_nonneg hx.le _
  have hm := gamma_inverse_moment hq hqa hb
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable hnonneg).mp
    (hm ▸ ENNReal.ofReal_ne_top), ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg hmeas.aestronglyMeasurable, hm,
    ENNReal.toReal_ofReal (by positivity)]

#check reciprocal_gamma_ratio
#check gamma_exponential_integral
#check gamma_inverse_moment
#print axioms reciprocal_gamma_ratio
#print axioms gamma_exponential_integral
#print axioms gamma_inverse_moment
#check gamma_ae_pos
#check gamma_inverse_moment_real
#print axioms gamma_ae_pos
#print axioms gamma_inverse_moment_real

end Lemmarc.D001.V31
