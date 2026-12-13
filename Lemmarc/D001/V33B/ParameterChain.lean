import Lemmarc.D001.V33B.CountComparison
import Lemmarc.D001.V33B.StoppedRisk

open MeasureTheory ProbabilityTheory Set
open Lemmarc.D001.V31

namespace Lemmarc.D001

/-- The pair law has exactly the failure-count marginals of the two stopped experiments. -/
theorem countPair_stopped_marginals (j : ℕ) {p₁ p₂ : ℝ}
    (h₁ : 0 < p₁) (h₁₂ : p₁ < p₂) (h₂ : p₂ < 1) :
    IsProbabilityMeasure (countPair j p₁ p₂) ∧
    (countPair j p₁ p₂).map Prod.fst = (bernoulliPathMeasure p₂).map (stoppedFailures j) ∧
    (countPair j p₁ p₂).map (fun a ↦ a.1 + a.2) =
      (bernoulliPathMeasure p₁).map (stoppedFailures j) := by
  exact ⟨countPair_probability j h₁ h₁₂ h₂,
    (countPair_fst j h₁ h₁₂).trans (stoppedFailures_map j (h₁.trans h₁₂) h₂).symm,
    (countPair_total j h₁ h₁₂ h₂).trans (stoppedFailures_map j h₁ (h₁₂.trans h₂)).symm⟩

/-- Convex order for the two actual experiments and their Gamma comparison, at q = 1.
The real-risk conclusions apply separately to each link when its upper risk is finite. -/
theorem inverseBinomial_parameter_chain {j : ℕ} (hj : 1 ≤ j) {p₁ p₂ c : ℝ}
    (h₁ : 0 < p₁) (h₁₂ : p₁ < p₂) (h₂ : p₂ < 1) (hc : 0 < c) :
    let X₁ := stoppedPayoff j p₁ c
    let X₂ := stoppedPayoff j p₂ c
    let Y (g : ℝ) := c / g
    let μ₁ := bernoulliPathMeasure p₁
    let μ₂ := bernoulliPathMeasure p₂
    let ν := gammaMeasure ((j : ℝ) + 1) 1
    (∀ ω, 0 < X₂ ω) ∧ (∀ ω, 0 < X₁ ω) ∧ (∀ᵐ g ∂ν, 0 < Y g) ∧
    Integrable X₂ μ₂ ∧ Integrable X₁ μ₁ ∧ Integrable Y ν ∧
    (∫ ω, X₂ ω ∂μ₂) = c / j ∧ (∫ ω, X₁ ω ∂μ₁) = c / j ∧ (∫ g, Y g ∂ν) = c / j ∧
    ∀ L : ℝ → ℝ, ConvexOn ℝ (Ioi 0) L →
      Integrable (fun ω ↦ max (-(L (X₂ ω))) 0) μ₂ ∧
      Integrable (fun ω ↦ max (-(L (X₁ ω))) 0) μ₁ ∧
      Integrable (fun g ↦ max (-(L (Y g))) 0) ν ∧
      extendedRisk μ₂ (L ∘ X₂) ≤ extendedRisk μ₁ (L ∘ X₁) ∧
      extendedRisk μ₁ (L ∘ X₁) ≤ extendedRisk ν (L ∘ Y) ∧
      (Integrable (L ∘ X₁) μ₁ →
        Integrable (L ∘ X₂) μ₂ ∧ (∫ ω, L (X₂ ω) ∂μ₂) ≤ ∫ ω, L (X₁ ω) ∂μ₁) ∧
      (Integrable (L ∘ Y) ν →
        Integrable (L ∘ X₁) μ₁ ∧ (∫ ω, L (X₁ ω) ∂μ₁) ≤ ∫ g, L (Y g) ∂ν) := by
  have hp₂ := h₁.trans h₁₂
  have hp₁ := h₁₂.trans h₂
  obtain ⟨hx₂, hi₂, hm₂⟩ := stoppedPayoff_moments hj hp₂ h₂ hc
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hx₁, hy, hi₁, hiy, hm₁, hmy, hgamma⟩ :=
    inverseBinomial_convexDomination_qOne j hj p₁ c h₁ hp₁ hc
  refine ⟨hx₂, hx₁, hy, hi₂, hi₁, hiy, hm₂, hm₁, hmy, ?_⟩
  intro L hL
  obtain ⟨_, hn₁, hny, _, hey, hfy⟩ := hgamma L hL
  obtain ⟨hn₂, _, he, hf⟩ := countParameter_comparison hj h₁ h₁₂ h₂ hc hL
  refine ⟨(stoppedRisk_integrable_iff j hp₂ h₂ c (fun x ↦ max (-(L x)) 0)).2 hn₂,
    hn₁, hny, ?_, hey, ?_, hfy⟩
  · rw [stoppedRisk_extended j hp₂ h₂, stoppedRisk_extended j h₁ hp₁]
    exact he
  · intro hi
    obtain ⟨hi', hle⟩ := hf ((stoppedRisk_integrable_iff j h₁ hp₁ c L).1 hi)
    refine ⟨(stoppedRisk_integrable_iff j hp₂ h₂ c L).2 hi', ?_⟩
    rw [stoppedRisk_integral j hp₂ h₂, stoppedRisk_integral j h₁ hp₁]
    exact hle

end Lemmarc.D001
