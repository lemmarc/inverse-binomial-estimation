import Lemmarc.D001.V32.ConvexDominationCore

open MeasureTheory Set
open scoped ENNReal

namespace Lemmarc.D001

open V31

/-- Increment law given the earlier failure count in the two-parameter experiment. -/
noncomputable def countRow (j : ℕ) (p₁ p₂ : ℝ) (k : ℕ) : Measure ℕ :=
  countMeasure (j + k) (p₁ / p₂)

theorem countRow_probability (j k : ℕ) {p₁ p₂ : ℝ} (h₁ : 0 < p₁) (h₁₂ : p₁ < p₂) :
    IsProbabilityMeasure (countRow j p₁ p₂ k) :=
  countMeasure_probability _ (div_pos h₁ (h₁.trans h₁₂)) ((div_lt_one (h₁.trans h₁₂)).2 h₁₂)

theorem countRow_singleton_pos (j k n : ℕ) {p₁ p₂ : ℝ} (h₁ : 0 < p₁) (h₁₂ : p₁ < p₂) :
    0 < countRow j p₁ p₂ k {n} := by
  rw [countRow, countMeasure_singleton]
  exact ENNReal.ofReal_pos.mpr (countWeight_pos _ _ (div_pos h₁ (h₁.trans h₁₂))
    ((div_lt_one (h₁.trans h₁₂)).2 h₁₂))

/-- The conditional later payoff has the earlier payoff as its mean. -/
theorem countRow_projection {j : ℕ} (hj : 1 ≤ j) {p₁ p₂ c : ℝ}
    (h₁ : 0 < p₁) (h₁₂ : p₁ < p₂) (hc : 0 < c) (k : ℕ) :
    Integrable (fun n ↦ inverseCountPayoff j p₁ c (k + n)) (countRow j p₁ p₂ k) ∧
      (∫ n, inverseCountPayoff j p₁ c (k + n) ∂countRow j p₁ p₂ k) =
        inverseCountPayoff j p₂ c k := by
  have h₂ := h₁.trans h₁₂
  have heq : (fun n ↦ inverseCountPayoff j p₁ c (k + n)) =
      inverseCountPayoff (j+k) (p₁/p₂) (c/p₂) := by
    funext n
    simp only [inverseCountPayoff, Nat.cast_add, ← add_assoc]
    have hden : (0 : ℝ) < (j : ℝ) + k + n := by
      have hj' : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
      positivity
    field_simp
  rw [heq]
  obtain ⟨hi, hm⟩ := inverseCountPayoff_mean (j := j+k) (by omega)
    (div_pos h₁ h₂) ((div_lt_one h₂).2 h₁₂) (div_pos hc h₂)
  refine ⟨hi, hm.trans ?_⟩
  simp [inverseCountPayoff, Nat.cast_add, div_eq_mul_inv, mul_assoc, mul_comm]

/-- Joint law of the earlier failures and the additional failures. -/
noncomputable def countPair (j : ℕ) (p₁ p₂ : ℝ) : Measure (ℕ × ℕ) :=
  Measure.sum (fun k ↦ ENNReal.ofReal (countWeight j p₂ k) •
    (countRow j p₁ p₂ k).map (Prod.mk k))

theorem countPair_fst (j : ℕ) {p₁ p₂ : ℝ} (h₁ : 0 < p₁) (h₁₂ : p₁ < p₂) :
    (countPair j p₁ p₂).map Prod.fst = countMeasure j p₂ := by
  rw [countPair, Measure.map_sum measurable_fst.aemeasurable, countMeasure]
  congr 1
  funext k
  let := countRow_probability j k h₁ h₁₂
  rw [Measure.map_smul _ measurable_fst.aemeasurable,
    Measure.map_map measurable_fst measurable_prodMk_left]
  change _ • (countRow j p₁ p₂ k).map (fun _ ↦ k) = _
  rw [Measure.map_const, measure_univ, one_smul]

theorem countPair_probability (j : ℕ) {p₁ p₂ : ℝ}
    (h₁ : 0 < p₁) (h₁₂ : p₁ < p₂) (h₂ : p₂ < 1) : IsProbabilityMeasure (countPair j p₁ p₂) := by
  let := countMeasure_probability j (h₁.trans h₁₂) h₂
  refine ⟨?_⟩
  rw [← preimage_univ (f := Prod.fst), ← Measure.map_apply measurable_fst MeasurableSet.univ,
    countPair_fst j h₁ h₁₂, measure_univ]

theorem countPair_fiber (j k : ℕ) (p₁ p₂ : ℝ) (s : Set ℕ) :
    countPair j p₁ p₂ ({k} ×ˢ s) =
      ENNReal.ofReal (countWeight j p₂ k) * countRow j p₁ p₂ k s := by
  have hrect := (measurableSet_singleton k).prod (MeasurableSet.of_discrete : MeasurableSet s)
  rw [countPair, Measure.sum_apply _ hrect, tsum_eq_single k]
  · simp [Measure.map_apply measurable_prodMk_left hrect]
  · intro n hn
    simp [Measure.map_apply measurable_prodMk_left hrect, hn]

theorem countPair_singleton_pos (j k n : ℕ) {p₁ p₂ : ℝ}
    (h₁ : 0 < p₁) (h₁₂ : p₁ < p₂) (h₂ : p₂ < 1) :
    0 < countPair j p₁ p₂ {(k,n)} := by
  rw [← singleton_prod_singleton, countPair_fiber]
  exact pos_iff_ne_zero.mpr (mul_ne_zero
    (ENNReal.ofReal_pos.mpr (countWeight_pos j k (h₁.trans h₁₂) h₂)).ne'
    (countRow_singleton_pos j k n h₁ h₁₂).ne')

private theorem split_weight (j k n : ℕ) {p₁ p₂ : ℝ} (h₂ : 0 < p₂) :
    countWeight j p₂ k * countWeight (j+k) (p₁/p₂) n =
      (((k+n+j).choose j : ℝ) * p₁^(j+1)) *
      ((k+n).choose k • (((1-p₂)*(p₁/p₂))^k * (1-p₁/p₂)^n)) := by
  have hcoef : ((n+(j+k)).choose (j+k) : ℝ) * ((k+j).choose j : ℝ) =
      ((k+n+j).choose j : ℝ) * ((k+n).choose k : ℝ) := by
    exact_mod_cast (by
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
        (Nat.choose_mul (n := k+n+j) (k := k+j) (s := j) (by omega)) :
      (n+(j+k)).choose (j+k) * (k+j).choose j = (k+n+j).choose j * (k+n).choose k)
  have hpower : p₂ ^ (j+1) * (p₁/p₂) ^ (j+1) = p₁ ^ (j+1) := by
    rw [← mul_pow, mul_div_cancel₀ _ h₂.ne']
  unfold countWeight
  rw [show j+k+1 = (j+1)+k by omega, pow_add, mul_pow, nsmul_eq_mul, ← hpower, ← mul_assoc]
  linear_combination (p₂^(j+1) * (p₁/p₂)^(j+1) * (1-p₂)^k * (p₁/p₂)^k * (1-p₁/p₂)^n) * hcoef

/-- Summing the joint atoms with total `m` recovers the later stopping-count law. -/
theorem countWeight_antidiagonal (j m : ℕ) {p₁ p₂ : ℝ} (h₂ : 0 < p₂) :
    (∑ a ∈ Finset.antidiagonal m,
      countWeight j p₂ a.1 * countWeight (j+a.1) (p₁/p₂) a.2) = countWeight j p₁ m := by
  have hsplit : (1-p₂)*(p₁/p₂) + (1-p₁/p₂) = 1-p₁ := by field_simp; ring
  calc
    _ = ∑ a ∈ Finset.antidiagonal m, (((m+j).choose j : ℝ) * p₁^(j+1)) *
        (m.choose a.1 • (((1-p₂)*(p₁/p₂))^a.1 * (1-p₁/p₂)^a.2)) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [split_weight _ _ _ h₂, Finset.mem_antidiagonal.mp ha]
    _ = _ := by
      rw [← Finset.mul_sum, ← (Commute.all _ _).add_pow', hsplit]
      rfl

private theorem tsum_antidiagonal (F : ℕ × ℕ → ℝ≥0∞) :
    (∑' m, ∑ a ∈ Finset.antidiagonal m, F a) = ∑' k, ∑' n, F (k,n) := by
  rw [← tsum_prod', ← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq F, tsum_sigma']
  apply tsum_congr
  intro m
  rw [tsum_fintype, ← Finset.sum_finset_coe]
  rfl

theorem lintegral_countRow_mixture (j : ℕ) {p₁ p₂ : ℝ} (h₁ : 0 < p₁)
    (h₁₂ : p₁ < p₂) (h₂ : p₂ < 1) (f : ℕ → ℝ≥0∞) :
    (∫⁻ m, f m ∂countMeasure j p₁) = ∑' k, ENNReal.ofReal (countWeight j p₂ k) *
      ∫⁻ n, f (k+n) ∂countRow j p₁ p₂ k := by
  have hp := h₁.trans h₁₂
  let F (a : ℕ × ℕ) := ENNReal.ofReal (countWeight j p₂ a.1 *
    countWeight (j+a.1) (p₁/p₂) a.2) * f (a.1+a.2)
  rw [lintegral_countMeasure]
  calc
    _ = ∑' m, ∑ a ∈ Finset.antidiagonal m, F a := by
      refine tsum_congr fun m ↦ ?_
      rw [← countWeight_antidiagonal j m (p₁ := p₁) hp,
        ENNReal.ofReal_sum_of_nonneg, Finset.sum_mul]
      · apply Finset.sum_congr rfl
        intro a ha
        simp only [F, Finset.mem_antidiagonal.mp ha]
      · exact fun a _ ↦ mul_nonneg (countWeight_pos _ _ hp h₂).le
          (countWeight_pos _ _ (div_pos h₁ hp) ((div_lt_one hp).2 h₁₂)).le
    _ = _ := by
      rw [tsum_antidiagonal]
      apply tsum_congr
      intro k
      rw [countRow, lintegral_countMeasure, ← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro n
      simp [F, ENNReal.ofReal_mul (countWeight_pos j k hp h₂).le, mul_assoc]

theorem countPair_total (j : ℕ) {p₁ p₂ : ℝ} (h₁ : 0 < p₁) (h₁₂ : p₁ < p₂) (h₂ : p₂ < 1) :
    (countPair j p₁ p₂).map (fun a ↦ a.1 + a.2) = countMeasure j p₁ := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf (measurable_of_countable _), lintegral_countRow_mixture j h₁ h₁₂ h₂ f,
    countPair, lintegral_countable_mixture]
  apply tsum_congr
  intro k
  rw [lintegral_map (measurable_of_countable _) measurable_prodMk_left]

end Lemmarc.D001
