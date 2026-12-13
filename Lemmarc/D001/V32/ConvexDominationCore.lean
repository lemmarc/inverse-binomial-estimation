import Lemmarc.D001.V32.GammaMixture
import Lemmarc.D001.V32.ReciprocalMean
import Lemmarc.D001.V32.RayRisk
import Lemmarc.D001.V31.FirstTarget

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Lemmarc.D001

theorem inverseGammaPayoff_ae_pos (a b : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᵐ g ∂gammaMeasure a b, 0 < c / g :=
  (_root_.Lemmarc.D001.V31.gamma_ae_pos a b).mono fun _ hg ↦ div_pos hc hg

theorem inverseCountPayoff_mean {j : ℕ} (hj : 1 ≤ j) {p c : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hc : 0 < c) :
    Integrable (inverseCountPayoff j p c) (_root_.Lemmarc.D001.V31.countMeasure j p) ∧
    (∫ k, inverseCountPayoff j p c k ∂_root_.Lemmarc.D001.V31.countMeasure j p) = c / j := by
  have hj' : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hshape : 1 < (j : ℝ) + 1 := by linarith
  obtain ⟨hGi, hGm⟩ := gamma_scaled_reciprocal_mean hshape zero_lt_one c
  simp only [mul_one, add_sub_cancel_right] at hGm
  have hGpos := inverseGammaPayoff_ae_pos ((j : ℝ) + 1) 1 hc
  have hlin :
      (∫⁻ k, ENNReal.ofReal (inverseCountPayoff j p c k) ∂_root_.Lemmarc.D001.V31.countMeasure j p) =
        ENNReal.ofReal (c / j) := by
    rw [lintegral_countMeasure, ← hGm, ← lintegral_ofReal_eq_of_integrable_nonneg hGi
      (hGpos.mono fun _ hg ↦ hg.le), lintegral_gamma_mixture j hp hp1]
    refine tsum_congr fun k ↦ congrArg (_ * ·) ?_
    obtain ⟨hki, hkm⟩ := gamma_component_reciprocal_mean hj k hp c
    have hkpos := inverseGammaPayoff_ae_pos ((j : ℝ) + (k : ℝ) + 1) (1 / p) hc
    unfold gammaComponent
    rw [lintegral_ofReal_eq_of_integrable_nonneg hki (hkpos.mono fun _ hg ↦ hg.le), hkm]
  have hXp : 0 ≤ᵐ[_root_.Lemmarc.D001.V31.countMeasure j p] (inverseCountPayoff j p c) :=
    ae_of_all _ fun _ ↦ (inverseCountPayoff_pos hj hp hc).le
  have hXm := (measurable_of_countable (inverseCountPayoff j p c)).aestronglyMeasurable
    (μ := _root_.Lemmarc.D001.V31.countMeasure j p)
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hXm hXp).1 (hlin ▸ ENNReal.ofReal_ne_top), ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hXp hXm, hlin, ENNReal.toReal_ofReal (by positivity)]

/-- The count-law inequality for the nonnegative gap above any affine minorant. -/
theorem inverseCountPayoff_gap_le {j : ℕ} (hj : 1 ≤ j) {p c : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hc : 0 < c)
    {L : ℝ → ℝ} (hL : ConvexOn ℝ (Ioi 0) L)
    (a b : ℝ) (hminor : ∀ x ∈ Ioi (0 : ℝ), a * x + b ≤ L x) :
    (∫⁻ k, ENNReal.ofReal (L (inverseCountPayoff j p c k) -
        (a * inverseCountPayoff j p c k + b)) ∂_root_.Lemmarc.D001.V31.countMeasure j p) ≤
      ∫⁻ g, ENNReal.ofReal (L (c / g) - (a * (c / g) + b)) ∂gammaMeasure ((j : ℝ) + 1) 1 := by
  rw [lintegral_countMeasure, lintegral_gamma_mixture j hp hp1]
  refine tsum_le_tsum fun k ↦ ?_
  gcongr
  let := gammaComponent_probability j k hp
  obtain ⟨hi, hm⟩ := gamma_component_reciprocal_mean hj k hp c
  have hpos := inverseGammaPayoff_ae_pos ((j : ℝ) + (k : ℝ) + 1) (1 / p) hc
  have hmean : (∫ g : ℝ, c / g ∂gammaComponent j p k) ∈ Ioi (0 : ℝ) := by
    rw [show (∫ g : ℝ, c / g ∂gammaComponent j p k) = inverseCountPayoff j p c k from hm]
    exact inverseCountPayoff_pos hj hp hc
  have hJ := _root_.Lemmarc.D001.V31.ray_jensen_extended (μ := gammaComponent j p k)
    (f := fun g : ℝ ↦ c / g) hL hpos hi hmean
    (rayLoss_aestronglyMeasurable hL hpos hi.aestronglyMeasurable) a b hminor
  change (∫ g : ℝ, c / g ∂gammaComponent j p k) = _ at hm
  rwa [hm] at hJ

/-- Exact proof of the frozen V3.1 count-law contract. -/
theorem firstTheoremCountLaw : _root_.Lemmarc.D001.V31.firstTheoremCountLawSpec := by
  intro j hj p c hp hp1 hc
  dsimp only
  let := _root_.Lemmarc.D001.V31.countMeasure_probability j hp hp1
  let := isProbabilityMeasure_gammaMeasure (a := (j : ℝ) + 1) (r := 1) (by positivity) zero_lt_one
  have hshape : 1 < (j : ℝ) + 1 := by
    have hj' : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
    linarith
  obtain ⟨hYi, hYm⟩ := gamma_scaled_reciprocal_mean hshape zero_lt_one c
  simp only [mul_one, add_sub_cancel_right] at hYm
  obtain ⟨hXi, hXm⟩ := inverseCountPayoff_mean hj hp hp1 hc
  have hXp : ∀ k, 0 < inverseCountPayoff j p c k := fun _ ↦ inverseCountPayoff_pos hj hp hc
  have hYp := inverseGammaPayoff_ae_pos ((j : ℝ) + 1) 1 hc
  refine ⟨inferInstance, inferInstance, hXp, hYp, hXi, hYi, hXm, hYm, ?_⟩
  intro L hL
  have hgap := inverseCountPayoff_gap_le hj hp hp1 hc hL
  obtain ⟨hs, hnegX, hnegY, hfinite⟩ := rayLoss_comparison hL (ae_of_all _ hXp) hYp
    hXi hYi (hXm.trans hYm.symm) hgap
  exact ⟨hs, hnegX, hnegY, hgap, hfinite⟩

end Lemmarc.D001
