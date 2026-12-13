import Lemmarc.D001.V31.CountMixture

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Lemmarc.D001.V31

/-- Proposed one-time theorem contract in count-law form. Here `j = r - 1` and `N = j + 1 + k`.
The stopped-trial law equivalence is a separate obligation of the end-to-end milestone. -/
def firstTheoremCountLawSpec : Prop :=
  ∀ (j : ℕ), 1 ≤ j → ∀ (p c : ℝ), 0 < p → p < 1 → 0 < c →
    let μ := countMeasure j p
    let ν := gammaMeasure ((j : ℝ) + 1) 1
    let X (k : ℕ) := c / (p * ((j : ℝ) + (k : ℝ)))
    let Y (g : ℝ) := c / g
    IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
    (∀ k, 0 < X k) ∧ (∀ᵐ g ∂ν, 0 < Y g) ∧
    Integrable X μ ∧ Integrable Y ν ∧
    (∫ k, X k ∂μ) = c / j ∧ (∫ g, Y g ∂ν) = c / j ∧
    ∀ L : ℝ → ℝ, ConvexOn ℝ (Ioi 0) L →
      (∃ a b : ℝ, ∀ x ∈ Ioi (0 : ℝ), a * x + b ≤ L x) ∧
      Integrable (fun k ↦ max (-(L (X k))) 0) μ ∧
      Integrable (fun g ↦ max (-(L (Y g))) 0) ν ∧
      (∀ a b : ℝ, (∀ x ∈ Ioi (0 : ℝ), a * x + b ≤ L x) →
        (∫⁻ k, ENNReal.ofReal (L (X k) - (a * X k + b)) ∂μ) ≤
          ∫⁻ g, ENNReal.ofReal (L (Y g) - (a * Y g + b)) ∂ν) ∧
      (Integrable (L ∘ Y) ν →
        Integrable (L ∘ X) μ ∧ (∫ k, L (X k) ∂μ) ≤ ∫ g, L (Y g) ∂ν)

#print firstTheoremCountLawSpec

end Lemmarc.D001.V31
