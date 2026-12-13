import Lemmarc.D001.V34A.Contact
import Lemmarc.D001.V34A.Support

open MeasureTheory Set
open Lemmarc.D001.V31

namespace Lemmarc.D001.V34A

/-- Two finite-parameter convex risks coincide exactly for losses affine on the smaller
parameter's support interval. The sole moment assumption is finite loss at that parameter. -/
theorem countParameter_eq_iff_affine {j : ℕ} {p₁ p₂ q c : ℝ}
    (h₁ : 0 < p₁) (h₁₂ : p₁ < p₂) (h₂ : p₂ < 1) (hq : 0 < q)
    (hqj : q < (j : ℝ) + 1) (hc : 0 < c)
    {L : ℝ → ℝ} (hL : ConvexOn ℝ (Ioi 0) L)
    (hfin : Integrable (L ∘ countPayoff j p₁ q c) (countMeasure j p₁)) :
    ((∫ k, L (countPayoff j p₂ q c k) ∂countMeasure j p₂) =
      ∫ k, L (countPayoff j p₁ q c k) ∂countMeasure j p₁) ↔
    ∃ a b : ℝ, ∀ x ∈ Ioc (0 : ℝ) (mean j q c / p₁ ^ q), L x = a * x + b := by
  constructor
  · intro heq
    obtain ⟨a, b, hminor, hcontact⟩ := countParameter_contact_of_eq h₁ h₁₂ h₂ hq hqj hc hL hfin heq
    exact ⟨a, b, affine_on_Ioc_of_countPayoff_contact h₁ hq hqj hc hL hminor hcontact⟩
  · rintro ⟨a, b, ha⟩
    have hM : mean j q c / p₂ ^ q ≤ mean j q c / p₁ ^ q :=
      div_le_div_of_nonneg_left (mean_pos hq hqj hc).le (Real.rpow_pos_of_pos h₁ q)
        (Real.rpow_le_rpow h₁.le h₁₂.le hq.le)
    have hformula {p : ℝ} (hp : 0 < p) (hp' : p < 1)
        (hbound : mean j q c / p ^ q ≤ mean j q c / p₁ ^ q) :
        (∫ k, L (countPayoff j p q c k) ∂countMeasure j p) = a * mean j q c + b := by
      let := countMeasure_probability j hp hp'
      obtain ⟨hi, hm⟩ := countPayoff_mean hp hp' hq hqj hc
      have hline (k : ℕ) : L (countPayoff j p q c k) = a * countPayoff j p q c k + b := by
        obtain ⟨hx, hx'⟩ := countPayoff_mem_Ioc hp hq hqj hc k
        exact ha _ ⟨hx, hx'.trans hbound⟩
      simp_rw [hline]
      rw [integral_affine hi, hm]
    exact (hformula (h₁.trans h₁₂) h₂ hM).trans (hformula h₁ (h₁₂.trans h₂) le_rfl).symm

/-- Strictness between finite parameters is equivalent to failure of interval affinity. -/
theorem countParameter_lt_iff_not_affine {j : ℕ} {p₁ p₂ q c : ℝ}
    (h₁ : 0 < p₁) (h₁₂ : p₁ < p₂) (h₂ : p₂ < 1) (hq : 0 < q)
    (hqj : q < (j : ℝ) + 1) (hc : 0 < c)
    {L : ℝ → ℝ} (hL : ConvexOn ℝ (Ioi 0) L)
    (hfin : Integrable (L ∘ countPayoff j p₁ q c) (countMeasure j p₁)) :
    ((∫ k, L (countPayoff j p₂ q c k) ∂countMeasure j p₂) <
      ∫ k, L (countPayoff j p₁ q c k) ∂countMeasure j p₁) ↔
    ¬ ∃ a b : ℝ, ∀ x ∈ Ioc (0 : ℝ) (mean j q c / p₁ ^ q), L x = a * x + b := by
  have hle := ((countParameter_comparison h₁ h₁₂ h₂ hq hqj hc hL).2.2.2 hfin).2
  rw [← countParameter_eq_iff_affine h₁ h₁₂ h₂ hq hqj hc hL hfin]
  exact ⟨LT.lt.ne, lt_of_le_of_ne hle⟩

end Lemmarc.D001.V34A
