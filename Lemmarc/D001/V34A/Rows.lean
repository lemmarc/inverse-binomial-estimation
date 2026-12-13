import Lemmarc.D001.V34A.Moments
import Lemmarc.D001.V33B.Coupling

open MeasureTheory

namespace Lemmarc.D001.V34A

/-- The fractional-power projection on every row of the verified count-pair law. -/
theorem countRow_projection {j : ℕ} {p₁ p₂ q c : ℝ}
    (h₁ : 0 < p₁) (h₁₂ : p₁ < p₂) (hq : 0 < q) (hqj : q < (j : ℝ) + 1)
    (hc : 0 < c) (k : ℕ) :
    Integrable (fun n ↦ countPayoff j p₁ q c (k + n)) (countRow j p₁ p₂ k) ∧
      (∫ n, countPayoff j p₁ q c (k + n) ∂countRow j p₁ p₂ k) = countPayoff j p₂ q c k := by
  have h₂ := h₁.trans h₁₂
  have h₂q := Real.rpow_pos_of_pos h₂ q
  have heq : (fun n ↦ countPayoff j p₁ q c (k + n)) =
      countPayoff (j + k) (p₁ / p₂) q (c / p₂ ^ q) := by
    funext n
    simp only [countPayoff, Nat.cast_add, ← add_assoc, Real.div_rpow h₁.le h₂.le]
    field_simp
  have hqjk : q < ((j + k : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_add]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [heq]
  obtain ⟨hi, hm⟩ := countPayoff_mean (div_pos h₁ h₂) ((div_lt_one h₂).2 h₁₂)
    hq hqjk (div_pos hc h₂q)
  refine ⟨hi, hm.trans ?_⟩
  simp [countPayoff, mean, Nat.cast_add, div_eq_mul_inv, mul_right_comm]

end Lemmarc.D001.V34A
