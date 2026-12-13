import Lemmarc.D001.V34A.Chain
import Lemmarc.D001.V34A.Equality
import Lemmarc.D001.V34A.GammaEquality

open MeasureTheory ProbabilityTheory Set

namespace Lemmarc.D001.V34A

/-- Under finite upper risk, equality is exactly affinity through the attained maximum. -/
theorem stopped_parameter_eq_iff_affine {j : ℕ} {p₁ p₂ q c : ℝ}
    (h₁ : 0 < p₁) (h₁₂ : p₁ < p₂) (h₂ : p₂ < 1)
    (hq : 0 < q) (hqr : q < (j : ℝ) + 1) (hc : 0 < c)
    {L : ℝ → ℝ} (hL : ConvexOn ℝ (Ioi 0) L)
    (hi : Integrable (L ∘ stoppedPayoff j p₁ q c) (bernoulliPathMeasure p₁)) :
    ((∫ ω, L (stoppedPayoff j p₂ q c ω) ∂bernoulliPathMeasure p₂) =
      ∫ ω, L (stoppedPayoff j p₁ q c ω) ∂bernoulliPathMeasure p₁) ↔
    ∃ a b : ℝ, ∀ x ∈ Ioc (0 : ℝ) (mean j q c / p₁ ^ q), L x = a * x + b := by
  rw [stoppedRisk_integral j (h₁.trans h₁₂) h₂, stoppedRisk_integral j h₁ (h₁₂.trans h₂)]
  exact countParameter_eq_iff_affine h₁ h₁₂ h₂ hq hqr hc hL
    ((stoppedRisk_integrable_iff j h₁ (h₁₂.trans h₂) q c L).1 hi)

theorem stopped_parameter_lt_iff_not_affine {j : ℕ} {p₁ p₂ q c : ℝ}
    (h₁ : 0 < p₁) (h₁₂ : p₁ < p₂) (h₂ : p₂ < 1)
    (hq : 0 < q) (hqr : q < (j : ℝ) + 1) (hc : 0 < c)
    {L : ℝ → ℝ} (hL : ConvexOn ℝ (Ioi 0) L)
    (hi : Integrable (L ∘ stoppedPayoff j p₁ q c) (bernoulliPathMeasure p₁)) :
    ((∫ ω, L (stoppedPayoff j p₂ q c ω) ∂bernoulliPathMeasure p₂) <
      ∫ ω, L (stoppedPayoff j p₁ q c ω) ∂bernoulliPathMeasure p₁) ↔
    ¬ ∃ a b : ℝ, ∀ x ∈ Ioc (0 : ℝ) (mean j q c / p₁ ^ q), L x = a * x + b := by
  rw [stoppedRisk_integral j (h₁.trans h₁₂) h₂, stoppedRisk_integral j h₁ (h₁₂.trans h₂)]
  exact countParameter_lt_iff_not_affine h₁ h₁₂ h₂ hq hqr hc hL
    ((stoppedRisk_integrable_iff j h₁ (h₁₂.trans h₂) q c L).1 hi)

theorem stoppedGamma_eq_iff_affine {j : ℕ} {p q c : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hq : 0 < q) (hqr : q < (j : ℝ) + 1) (hc : 0 < c)
    {L : ℝ → ℝ} (hL : ConvexOn ℝ (Ioi 0) L)
    (hi : Integrable (L ∘ gammaPayoff q c) (gammaMeasure ((j : ℝ) + 1) 1)) :
    ((∫ ω, L (stoppedPayoff j p q c ω) ∂bernoulliPathMeasure p) =
      ∫ g, L (gammaPayoff q c g) ∂gammaMeasure ((j : ℝ) + 1) 1) ↔
    ∃ a b : ℝ, ∀ x ∈ Ioi (0 : ℝ), L x = a * x + b := by
  rw [stoppedRisk_integral j hp hp1]
  exact countGamma_eq_iff_affine hp hp1 hq hqr hc hL hi

theorem stoppedGamma_lt_iff_not_affine {j : ℕ} {p q c : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hq : 0 < q) (hqr : q < (j : ℝ) + 1) (hc : 0 < c)
    {L : ℝ → ℝ} (hL : ConvexOn ℝ (Ioi 0) L)
    (hi : Integrable (L ∘ gammaPayoff q c) (gammaMeasure ((j : ℝ) + 1) 1)) :
    ((∫ ω, L (stoppedPayoff j p q c ω) ∂bernoulliPathMeasure p) <
      ∫ g, L (gammaPayoff q c g) ∂gammaMeasure ((j : ℝ) + 1) 1) ↔
    ¬ ∃ a b : ℝ, ∀ x ∈ Ioi (0 : ℝ), L x = a * x + b := by
  rw [← stoppedGamma_eq_iff_affine hp hp1 hq hqr hc hL hi]
  exact ⟨LT.lt.ne, lt_of_le_of_ne ((stoppedGamma_comparison hp hp1 hq hqr hc hL).2.2.2 hi).2⟩

end Lemmarc.D001.V34A
