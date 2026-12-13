import Lemmarc.D001.V34A.Rows

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Lemmarc.D001.V34A

open V31

/-- Jensen on each Gamma component, summed with the stopped count weights. -/
theorem countGamma_gap_le {j : ℕ} {p q c : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hq : 0 < q) (hqj : q < (j : ℝ) + 1) (hc : 0 < c)
    {L : ℝ → ℝ} (hL : ConvexOn ℝ (Ioi 0) L)
    (a b : ℝ) (hab : ∀ x ∈ Ioi (0 : ℝ), a * x + b ≤ L x) :
    let X := countPayoff j p q c
    let Y := gammaPayoff q c
    (∫⁻ k, ENNReal.ofReal (L (X k) - (a * X k + b)) ∂countMeasure j p) ≤
      ∫⁻ g, ENNReal.ofReal (L (Y g) - (a * Y g + b)) ∂gammaMeasure ((j : ℝ) + 1) 1 := by
  dsimp only
  rw [lintegral_countMeasure, lintegral_gamma_mixture j hp hp1]
  refine tsum_le_tsum fun k ↦ ?_
  gcongr
  let := gammaComponent_probability j k hp
  obtain ⟨hi, hm⟩ := gammaComponent_mean k hp hq hqj c
  have hpos : ∀ᵐ g ∂gammaComponent j p k, gammaPayoff q c g ∈ Ioi (0 : ℝ) :=
    gammaPayoff_ae_pos _ _ q hc
  have hmpos : (∫ g, gammaPayoff q c g ∂gammaComponent j p k) ∈ Ioi (0 : ℝ) :=
    hm.symm ▸ countPayoff_pos hp hq hqj hc
  have hJ := ray_jensen_extended hL hpos hi hmpos
    (rayLoss_aestronglyMeasurable hL hpos hi.aestronglyMeasurable) a b hab
  rwa [hm] at hJ

/-- Fixed-parameter signed extended convex domination and its finite-risk form. -/
theorem countGamma_comparison {j : ℕ} {p q c : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hq : 0 < q) (hqj : q < (j : ℝ) + 1) (hc : 0 < c)
    {L : ℝ → ℝ} (hL : ConvexOn ℝ (Ioi 0) L) :
    let X := countPayoff j p q c
    let Y := gammaPayoff q c
    let μ := countMeasure j p
    let ν := gammaMeasure ((j : ℝ) + 1) 1
    Integrable (fun k ↦ max (-(L (X k))) 0) μ ∧
      Integrable (fun g ↦ max (-(L (Y g))) 0) ν ∧
      extendedRisk μ (L ∘ X) ≤ extendedRisk ν (L ∘ Y) ∧
      (Integrable (L ∘ Y) ν → Integrable (L ∘ X) μ ∧
        (∫ k, L (X k) ∂μ) ≤ ∫ g, L (Y g) ∂ν) := by
  let := countMeasure_probability j hp hp1
  let := isProbabilityMeasure_gammaMeasure (a := (j : ℝ) + 1) (r := 1) (by positivity) zero_lt_one
  have hXpos : ∀ᵐ k ∂countMeasure j p, countPayoff j p q c k ∈ Ioi (0 : ℝ) :=
    ae_of_all _ fun _ ↦ countPayoff_pos hp hq hqj hc
  have hYpos := gammaPayoff_ae_pos ((j : ℝ) + 1) 1 q hc
  obtain ⟨hX, hXm⟩ := countPayoff_mean hp hp1 hq hqj hc
  obtain ⟨hY, hYm⟩ := gammaPayoff_mean hq hqj c
  have hgap := countGamma_gap_le hp hp1 hq hqj hc hL
  obtain ⟨⟨a, b, hab⟩, hnegX, hnegY, hfinite⟩ :=
    rayLoss_comparison hL hXpos hYpos hX hY (hXm.trans hYm.symm) hgap
  exact ⟨hnegX, hnegY, (affineGap_le_iff_extendedRisk_le hL hXpos hYpos hX hY
    (hXm.trans hYm.symm) a b hab).mp (hgap a b hab), hfinite⟩

/-- Jensen within one row, after subtracting a common affine minorant. -/
theorem countRow_gap_le {j : ℕ} {p₁ p₂ q c : ℝ}
    (h₁ : 0 < p₁) (h₁₂ : p₁ < p₂) (hq : 0 < q) (hqj : q < (j : ℝ) + 1) (hc : 0 < c)
    {L : ℝ → ℝ} (hL : ConvexOn ℝ (Ioi 0) L)
    (a b : ℝ) (hab : ∀ x ∈ Ioi (0 : ℝ), a * x + b ≤ L x) (k : ℕ) :
    ENNReal.ofReal (L (countPayoff j p₂ q c k) - (a * countPayoff j p₂ q c k + b)) ≤
      ∫⁻ n, ENNReal.ofReal (L (countPayoff j p₁ q c (k + n)) -
        (a * countPayoff j p₁ q c (k + n) + b)) ∂countRow j p₁ p₂ k := by
  let := countRow_probability j k h₁ h₁₂
  let f (n : ℕ) := countPayoff j p₁ q c (k + n)
  obtain ⟨hi, hm⟩ := V34A.countRow_projection h₁ h₁₂ hq hqj hc k
  change (∫ n, f n ∂countRow j p₁ p₂ k) = _ at hm
  have hpos : ∀ᵐ n ∂countRow j p₁ p₂ k, f n ∈ Ioi (0 : ℝ) :=
    ae_of_all _ fun _ ↦ countPayoff_pos h₁ hq hqj hc
  have hmpos : (∫ n, f n ∂countRow j p₁ p₂ k) ∈ Ioi (0 : ℝ) :=
    hm.symm ▸ countPayoff_pos (h₁.trans h₁₂) hq hqj hc
  have hJ := ray_jensen_extended hL hpos hi hmpos
    (measurable_of_countable (L ∘ f)).aestronglyMeasurable a b hab
  rwa [hm] at hJ

/-- Signed extended and ordinary convex risk comparison between the two count laws.
The ordinary conclusion requires integrability only at the smaller parameter. -/
theorem countParameter_comparison {j : ℕ} {p₁ p₂ q c : ℝ}
    (h₁ : 0 < p₁) (h₁₂ : p₁ < p₂) (h₂ : p₂ < 1) (hq : 0 < q) (hqj : q < (j : ℝ) + 1) (hc : 0 < c)
    {L : ℝ → ℝ} (hL : ConvexOn ℝ (Ioi 0) L) :
    let X₁ := countPayoff j p₁ q c
    let X₂ := countPayoff j p₂ q c
    let μ₁ := countMeasure j p₁
    let μ₂ := countMeasure j p₂
    Integrable (fun k ↦ max (-(L (X₂ k))) 0) μ₂ ∧
      Integrable (fun k ↦ max (-(L (X₁ k))) 0) μ₁ ∧
      extendedRisk μ₂ (L ∘ X₂) ≤ extendedRisk μ₁ (L ∘ X₁) ∧
      (Integrable (L ∘ X₁) μ₁ → Integrable (L ∘ X₂) μ₂ ∧
        (∫ k, L (X₂ k) ∂μ₂) ≤ ∫ k, L (X₁ k) ∂μ₁) := by
  let := countMeasure_probability j h₁ (h₁₂.trans h₂)
  let := countMeasure_probability j (h₁.trans h₁₂) h₂
  let X₁ := countPayoff j p₁ q c
  let X₂ := countPayoff j p₂ q c
  obtain ⟨hI₁, hm₁⟩ := countPayoff_mean h₁ (h₁₂.trans h₂) hq hqj hc
  obtain ⟨hI₂, hm₂⟩ := countPayoff_mean (h₁.trans h₁₂) h₂ hq hqj hc
  have hpos₁ : ∀ᵐ k ∂countMeasure j p₁, X₁ k ∈ Ioi (0 : ℝ) :=
    ae_of_all _ fun _ ↦ countPayoff_pos h₁ hq hqj hc
  have hpos₂ : ∀ᵐ k ∂countMeasure j p₂, X₂ k ∈ Ioi (0 : ℝ) :=
    ae_of_all _ fun _ ↦ countPayoff_pos (h₁.trans h₁₂) hq hqj hc
  have hg (a b : ℝ) (hab : ∀ x ∈ Ioi (0 : ℝ), a * x + b ≤ L x) :
      (∫⁻ k, ENNReal.ofReal (L (X₂ k) - (a * X₂ k + b)) ∂countMeasure j p₂) ≤
        ∫⁻ k, ENNReal.ofReal (L (X₁ k) - (a * X₁ k + b)) ∂countMeasure j p₁ := by
    rw [lintegral_countMeasure, lintegral_countRow_mixture j h₁ h₁₂ h₂]
    exact tsum_le_tsum fun k ↦ mul_le_mul_right (V34A.countRow_gap_le h₁ h₁₂ hq hqj hc hL a b hab k) _
  obtain ⟨⟨a, b, hab⟩, hneg₂, hneg₁, hfinite⟩ :=
    rayLoss_comparison hL hpos₂ hpos₁ hI₂ hI₁ (hm₂.trans hm₁.symm) hg
  exact ⟨hneg₂, hneg₁, (affineGap_le_iff_extendedRisk_le hL hpos₂ hpos₁ hI₂ hI₁
    (hm₂.trans hm₁.symm) a b hab).mp (hg a b hab), hfinite⟩

end Lemmarc.D001.V34A
