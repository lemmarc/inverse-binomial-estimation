import Lemmarc.D001.V34A.Stopped
import Lemmarc.D001.V34A.Comparison

open MeasureTheory ProbabilityTheory Set
open Lemmarc.D001.V31

namespace Lemmarc.D001.V34A

/-- Convex domination of the normalized stopped estimator by the Gamma comparison. -/
theorem stoppedGamma_comparison {j : ℕ} {p q c : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hq : 0 < q) (hqr : q < (j : ℝ) + 1) (hc : 0 < c)
    {L : ℝ → ℝ} (hL : ConvexOn ℝ (Ioi 0) L) :
    let X := stoppedPayoff j p q c
    let Y := gammaPayoff q c
    let μ := bernoulliPathMeasure p
    let ν := gammaMeasure ((j : ℝ) + 1) 1
    Integrable (fun ω ↦ max (-(L (X ω))) 0) μ ∧
    Integrable (fun g ↦ max (-(L (Y g))) 0) ν ∧
    extendedRisk μ (L ∘ X) ≤ extendedRisk ν (L ∘ Y) ∧
    (Integrable (L ∘ Y) ν → Integrable (L ∘ X) μ ∧
      (∫ ω, L (X ω) ∂μ) ≤ ∫ g, L (Y g) ∂ν) := by
  obtain ⟨hn, hny, he, hf⟩ := countGamma_comparison hp hp1 hq hqr hc hL
  refine ⟨(stoppedRisk_integrable_iff j hp hp1 q c (fun x ↦ max (-(L x)) 0)).2 hn,
    hny, (stoppedRisk_extended j hp hp1 q c L) ▸ he, fun hi ↦ ?_⟩
  exact ⟨(stoppedRisk_integrable_iff j hp hp1 q c L).2 (hf hi).1,
    (stoppedRisk_integral j hp hp1 q c L).trans_le (hf hi).2⟩

/-- Both links in convex order, including finite negative parts and ordinary finite-risk bounds. -/
theorem stopped_parameter_chain {j : ℕ} {p₁ p₂ q c : ℝ}
    (h₁ : 0 < p₁) (h₁₂ : p₁ < p₂) (h₂ : p₂ < 1)
    (hq : 0 < q) (hqr : q < (j : ℝ) + 1) (hc : 0 < c)
    {L : ℝ → ℝ} (hL : ConvexOn ℝ (Ioi 0) L) :
    let X₁ := stoppedPayoff j p₁ q c
    let X₂ := stoppedPayoff j p₂ q c
    let Y := gammaPayoff q c
    let μ₁ := bernoulliPathMeasure p₁
    let μ₂ := bernoulliPathMeasure p₂
    let ν := gammaMeasure ((j : ℝ) + 1) 1
    Integrable (fun ω ↦ max (-(L (X₂ ω))) 0) μ₂ ∧
    Integrable (fun ω ↦ max (-(L (X₁ ω))) 0) μ₁ ∧
    Integrable (fun g ↦ max (-(L (Y g))) 0) ν ∧
    extendedRisk μ₂ (L ∘ X₂) ≤ extendedRisk μ₁ (L ∘ X₁) ∧
    extendedRisk μ₁ (L ∘ X₁) ≤ extendedRisk ν (L ∘ Y) ∧
    (Integrable (L ∘ X₁) μ₁ → Integrable (L ∘ X₂) μ₂ ∧
      (∫ ω, L (X₂ ω) ∂μ₂) ≤ ∫ ω, L (X₁ ω) ∂μ₁) ∧
    (Integrable (L ∘ Y) ν → Integrable (L ∘ X₁) μ₁ ∧
      (∫ ω, L (X₁ ω) ∂μ₁) ≤ ∫ g, L (Y g) ∂ν) := by
  have hp₂ := h₁.trans h₁₂
  have hp₁ := h₁₂.trans h₂
  obtain ⟨hn₁, hny, hey, hfy⟩ := stoppedGamma_comparison h₁ hp₁ hq hqr hc hL
  obtain ⟨hn₂, _, he, hf⟩ := countParameter_comparison h₁ h₁₂ h₂ hq hqr hc hL
  refine ⟨(stoppedRisk_integrable_iff j hp₂ h₂ q c (fun x ↦ max (-(L x)) 0)).2 hn₂,
    hn₁, hny, ?_, hey, ?_, hfy⟩
  · rw [stoppedRisk_extended j hp₂ h₂, stoppedRisk_extended j h₁ hp₁]
    exact he
  · intro hi
    obtain ⟨hi', hle⟩ := hf ((stoppedRisk_integrable_iff j h₁ hp₁ q c L).1 hi)
    refine ⟨(stoppedRisk_integrable_iff j hp₂ h₂ q c L).2 hi', ?_⟩
    rw [stoppedRisk_integral j hp₂ h₂, stoppedRisk_integral j h₁ hp₁]
    exact hle

end Lemmarc.D001.V34A
