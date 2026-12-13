import Lemmarc.D001.V31.GammaMoments
import Lemmarc.D001.V31.CountMixture
import Lemmarc.D001.V31.Jensen

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Lemmarc.D001

/-- The payoff at (k) failures before success (j+1). -/
noncomputable def inverseCountPayoff (j : ℕ) (p c : ℝ) (k : ℕ) : ℝ :=
  c / (p * ((j : ℝ) + (k : ℝ)))

theorem inverseCountPayoff_pos {j k : ℕ} (hj : 1 ≤ j) {p c : ℝ}
    (hp : 0 < p) (hc : 0 < c) : 0 < inverseCountPayoff j p c k := by
  have hj' : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  unfold inverseCountPayoff
  positivity

theorem gamma_scaled_reciprocal_mean {a b : ℝ} (ha : 1 < a) (hb : 0 < b) (c : ℝ) :
    Integrable (fun g : ℝ ↦ c / g) (gammaMeasure a b) ∧
    (∫ g : ℝ, c / g ∂gammaMeasure a b) = c * b / (a - 1) := by
  obtain ⟨hi, hm⟩ := _root_.Lemmarc.D001.V31.gamma_inverse_moment_real zero_lt_one ha hb
  simp only [Real.rpow_neg_one, Real.rpow_one] at hi hm
  refine ⟨by simpa only [div_eq_mul_inv] using hi.const_mul c, ?_⟩
  simp only [div_eq_mul_inv c, integral_const_mul, hm]
  rw [mul_div_assoc, _root_.Lemmarc.D001.V31.reciprocal_gamma_ratio ha]
  ring

/-- The reciprocal expectation within the component at (k) failures. -/
theorem gamma_component_reciprocal_mean {j : ℕ} (hj : 1 ≤ j) (k : ℕ) {p : ℝ}
    (hp : 0 < p) (c : ℝ) :
    Integrable (fun g : ℝ ↦ c / g) (gammaMeasure ((j : ℝ) + (k : ℝ) + 1) (1 / p)) ∧
    (∫ g : ℝ, c / g ∂gammaMeasure ((j : ℝ) + (k : ℝ) + 1) (1 / p)) =
      inverseCountPayoff j p c k := by
  have hj' : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have ha : 1 < (j : ℝ) + (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨hi, hm⟩ := gamma_scaled_reciprocal_mean ha (one_div_pos.mpr hp) c
  refine ⟨hi, ?_⟩
  rw [hm, add_sub_cancel_right]
  simp [inverseCountPayoff, div_eq_mul_inv, mul_assoc, mul_comm]

theorem lintegral_countMeasure (j : ℕ) (p : ℝ) (f : ℕ → ℝ≥0∞) :
    (∫⁻ k, f k ∂_root_.Lemmarc.D001.V31.countMeasure j p) =
      ∑' k, ENNReal.ofReal (_root_.Lemmarc.D001.V31.countWeight j p k) * f k := by
  rw [_root_.Lemmarc.D001.V31.countMeasure, _root_.Lemmarc.D001.V31.lintegral_countable_mixture]
  simp only [lintegral_dirac]

theorem lintegral_ofReal_eq_of_integrable_nonneg {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : Integrable f μ) (h₀ : 0 ≤ᵐ[μ] f) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂μ) = ENNReal.ofReal (∫ x, f x ∂μ) := by
  have hfin := (lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable h₀).2 hf
  rw [integral_eq_lintegral_of_nonneg_ae h₀ hf.aestronglyMeasurable, ENNReal.ofReal_toReal hfin]

end Lemmarc.D001
