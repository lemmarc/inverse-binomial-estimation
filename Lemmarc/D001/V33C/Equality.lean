import Lemmarc.D001.V33B.ParameterChain
import Lemmarc.D001.V33C.Contact
import Lemmarc.D001.V33C.Support

open MeasureTheory Set
open Lemmarc.D001.V31
namespace Lemmarc.D001

/-- Every path payoff is positive and at most its value at zero failures. -/
theorem stoppedPayoff_mem_Ioc {j : ℕ} (hj : 1 ≤ j) {p c : ℝ}
    (hp : 0 < p) (hc : 0 < c) (ω : ℕ → Bool) :
    stoppedPayoff j p c ω ∈ Ioc (0 : ℝ) (c / (p * (j : ℝ))) := by
  rw [stoppedPayoff_eq_count]
  exact inverseCountPayoff_mem_Ioc hj hp hc _

/-- The stopped risk at p₂ equals that at p₁ exactly for losses affine on
the full attainable interval at p₁, including its upper endpoint. -/
theorem inverseBinomial_parameter_eq_iff_affine {j : ℕ} (hj : 1 ≤ j) {p₁ p₂ c : ℝ}
    (h₁ : 0 < p₁) (h₁₂ : p₁ < p₂) (h₂ : p₂ < 1) (hc : 0 < c)
    {L : ℝ → ℝ} (hL : ConvexOn ℝ (Ioi 0) L)
    (hfin : Integrable (L ∘ stoppedPayoff j p₁ c) (bernoulliPathMeasure p₁)) :
    ((∫ ω, L (stoppedPayoff j p₂ c ω) ∂bernoulliPathMeasure p₂) =
      ∫ ω, L (stoppedPayoff j p₁ c ω) ∂bernoulliPathMeasure p₁) ↔
    ∃ a b : ℝ, ∀ x ∈ Ioc (0 : ℝ) (c / (p₁ * (j : ℝ))), L x = a * x + b := by
  have hp₂ := h₁.trans h₁₂
  have hp₁ := h₁₂.trans h₂
  constructor
  · intro heq
    rw [stoppedRisk_integral j hp₂ h₂, stoppedRisk_integral j h₁ hp₁] at heq
    obtain ⟨a, b, hminor, hcontact⟩ := countParameter_contact_of_eq hj h₁ h₁₂ h₂ hc hL
      ((stoppedRisk_integrable_iff j h₁ hp₁ c L).mp hfin) heq
    exact ⟨a, b, affine_on_Ioc_of_inverseCountPayoff_contact hj h₁ hc hL hminor hcontact⟩
  · rintro ⟨a, b, ha⟩
    have hj' : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
    have hM : c / (p₂ * (j : ℝ)) ≤ c / (p₁ * (j : ℝ)) :=
      div_le_div_of_nonneg_left hc.le (mul_pos h₁ hj') (mul_le_mul_of_nonneg_right h₁₂.le hj'.le)
    have hformula {p : ℝ} (hp : 0 < p) (hp' : p < 1)
        (hbound : c / (p * (j : ℝ)) ≤ c / (p₁ * (j : ℝ))) :
        (∫ ω, L (stoppedPayoff j p c ω) ∂bernoulliPathMeasure p) = a * (c / j) + b := by
      obtain ⟨_, hi, hm⟩ := stoppedPayoff_moments hj hp hp' hc
      have hline (ω : ℕ → Bool) : L (stoppedPayoff j p c ω) = a * stoppedPayoff j p c ω + b := by
        obtain ⟨hx, hx'⟩ := stoppedPayoff_mem_Ioc hj hp hc ω
        exact ha _ ⟨hx, hx'.trans hbound⟩
      simp_rw [hline]
      rw [integral_affine hi, hm]
    exact (hformula hp₂ h₂ hM).trans (hformula h₁ hp₁ le_rfl).symm

/-- Strict comparison occurs exactly when the affine-interval criterion fails. -/
theorem inverseBinomial_parameter_lt_iff_not_affine {j : ℕ} (hj : 1 ≤ j) {p₁ p₂ c : ℝ}
    (h₁ : 0 < p₁) (h₁₂ : p₁ < p₂) (h₂ : p₂ < 1) (hc : 0 < c)
    {L : ℝ → ℝ} (hL : ConvexOn ℝ (Ioi 0) L)
    (hfin : Integrable (L ∘ stoppedPayoff j p₁ c) (bernoulliPathMeasure p₁)) :
    ((∫ ω, L (stoppedPayoff j p₂ c ω) ∂bernoulliPathMeasure p₂) <
      ∫ ω, L (stoppedPayoff j p₁ c ω) ∂bernoulliPathMeasure p₁) ↔
    ¬ ∃ a b : ℝ, ∀ x ∈ Ioc (0 : ℝ) (c / (p₁ * (j : ℝ))), L x = a * x + b := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hrisks⟩ := inverseBinomial_parameter_chain hj h₁ h₁₂ h₂ hc
  obtain ⟨_, _, _, _, _, hfinite, _⟩ := hrisks L hL
  have hle := (hfinite hfin).2
  rw [← inverseBinomial_parameter_eq_iff_affine hj h₁ h₁₂ h₂ hc hL hfin]
  exact ⟨LT.lt.ne, lt_of_le_of_ne hle⟩

end Lemmarc.D001
