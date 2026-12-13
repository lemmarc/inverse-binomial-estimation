import Lemmarc.D001.V33B.Coupling
import Lemmarc.D001.V32.ConvexDominationCore

open MeasureTheory Set
open scoped ENNReal

namespace Lemmarc.D001

open V31

/-- Jensen within one row, after subtracting a common affine minorant. -/
theorem countRow_gap_le {j : ℕ} (hj : 1 ≤ j) {p₁ p₂ c : ℝ}
    (h₁ : 0 < p₁) (h₁₂ : p₁ < p₂) (hc : 0 < c)
    {L : ℝ → ℝ} (hL : ConvexOn ℝ (Ioi 0) L)
    (a b : ℝ) (hab : ∀ x ∈ Ioi (0 : ℝ), a * x + b ≤ L x) (k : ℕ) :
    ENNReal.ofReal (L (inverseCountPayoff j p₂ c k) - (a * inverseCountPayoff j p₂ c k + b)) ≤
      ∫⁻ n, ENNReal.ofReal (L (inverseCountPayoff j p₁ c (k + n)) -
        (a * inverseCountPayoff j p₁ c (k + n) + b)) ∂countRow j p₁ p₂ k := by
  let := countRow_probability j k h₁ h₁₂
  let f (n : ℕ) := inverseCountPayoff j p₁ c (k + n)
  obtain ⟨hi, hm⟩ := countRow_projection hj h₁ h₁₂ hc k
  change (∫ n, f n ∂countRow j p₁ p₂ k) = _ at hm
  have hpos : ∀ᵐ n ∂countRow j p₁ p₂ k, f n ∈ Ioi (0 : ℝ) :=
    ae_of_all _ fun _ ↦ inverseCountPayoff_pos hj h₁ hc
  have hmpos : (∫ n, f n ∂countRow j p₁ p₂ k) ∈ Ioi (0 : ℝ) :=
    hm.symm ▸ inverseCountPayoff_pos hj (h₁.trans h₁₂) hc
  have hJ := ray_jensen_extended hL hpos hi hmpos
    (measurable_of_countable (L ∘ f)).aestronglyMeasurable a b hab
  rwa [hm] at hJ

/-- Signed extended and ordinary convex risk comparison between the two count laws.
The ordinary conclusion requires integrability only at the smaller parameter. -/
theorem countParameter_comparison {j : ℕ} (hj : 1 ≤ j) {p₁ p₂ c : ℝ}
    (h₁ : 0 < p₁) (h₁₂ : p₁ < p₂) (h₂ : p₂ < 1) (hc : 0 < c)
    {L : ℝ → ℝ} (hL : ConvexOn ℝ (Ioi 0) L) :
    let X₁ := inverseCountPayoff j p₁ c
    let X₂ := inverseCountPayoff j p₂ c
    let μ₁ := countMeasure j p₁
    let μ₂ := countMeasure j p₂
    Integrable (fun k ↦ max (-(L (X₂ k))) 0) μ₂ ∧
      Integrable (fun k ↦ max (-(L (X₁ k))) 0) μ₁ ∧
      extendedRisk μ₂ (L ∘ X₂) ≤ extendedRisk μ₁ (L ∘ X₁) ∧
      (Integrable (L ∘ X₁) μ₁ → Integrable (L ∘ X₂) μ₂ ∧
        (∫ k, L (X₂ k) ∂μ₂) ≤ ∫ k, L (X₁ k) ∂μ₁) := by
  let := countMeasure_probability j h₁ (h₁₂.trans h₂)
  let := countMeasure_probability j (h₁.trans h₁₂) h₂
  let X₁ := inverseCountPayoff j p₁ c
  let X₂ := inverseCountPayoff j p₂ c
  obtain ⟨hI₁, hm₁⟩ := inverseCountPayoff_mean hj h₁ (h₁₂.trans h₂) hc
  obtain ⟨hI₂, hm₂⟩ := inverseCountPayoff_mean hj (h₁.trans h₁₂) h₂ hc
  have hpos₁ : ∀ᵐ k ∂countMeasure j p₁, X₁ k ∈ Ioi (0 : ℝ) :=
    ae_of_all _ fun _ ↦ inverseCountPayoff_pos hj h₁ hc
  have hpos₂ : ∀ᵐ k ∂countMeasure j p₂, X₂ k ∈ Ioi (0 : ℝ) :=
    ae_of_all _ fun _ ↦ inverseCountPayoff_pos hj (h₁.trans h₁₂) hc
  have hg (a b : ℝ) (hab : ∀ x ∈ Ioi (0 : ℝ), a * x + b ≤ L x) :
      (∫⁻ k, ENNReal.ofReal (L (X₂ k) - (a * X₂ k + b)) ∂countMeasure j p₂) ≤
        ∫⁻ k, ENNReal.ofReal (L (X₁ k) - (a * X₁ k + b)) ∂countMeasure j p₁ := by
    rw [lintegral_countMeasure, lintegral_countRow_mixture j h₁ h₁₂ h₂]
    exact tsum_le_tsum fun k ↦ mul_le_mul_right (countRow_gap_le hj h₁ h₁₂ hc hL a b hab k) _
  obtain ⟨⟨a, b, hab⟩, hneg₂, hneg₁, hfinite⟩ :=
    rayLoss_comparison hL hpos₂ hpos₁ hI₂ hI₁ (hm₂.trans hm₁.symm) hg
  exact ⟨hneg₂, hneg₁, (affineGap_le_iff_extendedRisk_le hL hpos₂ hpos₁ hI₂ hI₁
    (hm₂.trans hm₁.symm) a b hab).mp (hg a b hab), hfinite⟩

end Lemmarc.D001
