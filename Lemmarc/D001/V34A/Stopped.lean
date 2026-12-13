import Lemmarc.D001.V34A.Moments
import Lemmarc.D001.V33B.StoppedRisk

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
open Lemmarc.D001.V31

namespace Lemmarc.D001.V34A

/-- Normalized, unclipped estimator on the original Bernoulli path space, with r = j+1. -/
noncomputable def stoppedPayoff (j : ℕ) (p q c : ℝ) (ω : ℕ → Bool) : ℝ :=
  c * (Real.Gamma ((stoppedTrials j ω : ℝ) - q) / Real.Gamma (stoppedTrials j ω : ℝ)) / p ^ q

theorem stoppedPayoff_eq_count (j : ℕ) (p q c : ℝ) (ω : ℕ → Bool) :
    stoppedPayoff j p q c ω = countPayoff j p q c (stoppedFailures j ω) := by
  simp only [stoppedPayoff, stoppedTrials, countPayoff, gammaRatio, Nat.cast_add, Nat.cast_one]
  ring_nf

theorem measurable_stoppedPayoff (j : ℕ) (p q c : ℝ) : Measurable (stoppedPayoff j p q c) := by
  simp_rw [show stoppedPayoff j p q c = countPayoff j p q c ∘ stoppedFailures j from
    funext (stoppedPayoff_eq_count j p q c)]
  exact (measurable_of_countable _).comp (measurable_stoppedFailures j)

theorem stoppedRisk_integrable_iff (j : ℕ) {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (q c : ℝ) (L : ℝ → ℝ) :
    Integrable (L ∘ stoppedPayoff j p q c) (bernoulliPathMeasure p) ↔
    Integrable (L ∘ countPayoff j p q c) (countMeasure j p) := by
  rw [← stoppedFailures_map j hp hp1, integrable_map_measure
    (measurable_of_countable _).aestronglyMeasurable (measurable_stoppedFailures j).aemeasurable]
  simp only [Function.comp_def, stoppedPayoff_eq_count]

theorem stoppedRisk_integral (j : ℕ) {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (q c : ℝ) (L : ℝ → ℝ) :
    (∫ ω, L (stoppedPayoff j p q c ω) ∂bernoulliPathMeasure p) =
      ∫ k, L (countPayoff j p q c k) ∂countMeasure j p := by
  rw [← stoppedFailures_map j hp hp1, integral_map (measurable_stoppedFailures j).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  simp only [stoppedPayoff_eq_count]

theorem stoppedRisk_extended (j : ℕ) {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (q c : ℝ) (L : ℝ → ℝ) :
    extendedRisk (bernoulliPathMeasure p) (L ∘ stoppedPayoff j p q c) =
      extendedRisk (countMeasure j p) (L ∘ countPayoff j p q c) := by
  rw [← stoppedFailures_map j hp hp1]
  simp only [extendedRisk, lintegral_map (measurable_of_countable _) (measurable_stoppedFailures j),
    Function.comp_apply, stoppedPayoff_eq_count]

/-- First moments on the law of the actual stopped Bernoulli experiment. -/
theorem stoppedPayoff_moments {j : ℕ} {p q c : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hq : 0 < q) (hqr : q < (j : ℝ) + 1) (hc : 0 < c) :
    (∀ ω, 0 < stoppedPayoff j p q c ω) ∧
    Integrable (stoppedPayoff j p q c) (bernoulliPathMeasure p) ∧
    (∫ ω, stoppedPayoff j p q c ω ∂bernoulliPathMeasure p) = mean j q c := by
  obtain ⟨hi, hm⟩ := countPayoff_mean hp hp1 hq hqr hc
  exact ⟨fun ω ↦ stoppedPayoff_eq_count j p q c ω ▸ countPayoff_pos hp hq hqr hc,
    (stoppedRisk_integrable_iff j hp hp1 q c id).2 hi,
    (stoppedRisk_integral j hp hp1 q c id).trans hm⟩

/-- The raw estimator has expectation p^q times its normalized mean. -/
theorem estimator_expectation {j : ℕ} {p q c : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hq : 0 < q) (hqr : q < (j : ℝ) + 1) (hc : 0 < c) :
    let δ (ω : ℕ → Bool) := c * (Real.Gamma ((stoppedTrials j ω : ℝ) - q) /
      Real.Gamma (stoppedTrials j ω : ℝ))
    Integrable δ (bernoulliPathMeasure p) ∧ (∫ ω, δ ω ∂bernoulliPathMeasure p) =
      p ^ q * mean j q c := by
  intro δ
  have he (ω) : δ ω = p ^ q * stoppedPayoff j p q c ω := by
    dsimp [δ, stoppedPayoff]
    field_simp [(Real.rpow_pos_of_pos hp q).ne']
  obtain ⟨_, hi, hm⟩ := stoppedPayoff_moments hp hp1 hq hqr hc
  have he' : δ = fun ω ↦ p ^ q * stoppedPayoff j p q c ω := funext he
  rw [he', integral_const_mul, hm]
  exact ⟨hi.const_mul _, rfl⟩

/-- DeGroot's unbiased rule, on the actual Bernoulli path law. -/
theorem unbiased_estimator {j : ℕ} {p q : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hq : 0 < q) (hqr : q < (j : ℝ) + 1) :
    let r := (j : ℝ) + 1
    let c := Real.Gamma r / Real.Gamma (r - q)
    let δ (ω : ℕ → Bool) := c * (Real.Gamma ((stoppedTrials j ω : ℝ) - q) /
      Real.Gamma (stoppedTrials j ω : ℝ))
    Integrable δ (bernoulliPathMeasure p) ∧ (∫ ω, δ ω ∂bernoulliPathMeasure p) = p ^ q := by
  have hr := Real.Gamma_pos_of_pos (hq.trans hqr)
  have hd := Real.Gamma_pos_of_pos (sub_pos.mpr hqr)
  obtain ⟨hi, hm⟩ := estimator_expectation hp hp1 hq hqr (div_pos hr hd)
  refine ⟨hi, hm.trans ?_⟩
  dsimp [mean, gammaRatio]
  field_simp [hr.ne', hd.ne']

/-- Agreement with the previously verified q=1 estimator, including its path-space convention. -/
theorem stoppedPayoff_one {j : ℕ} (hj : 1 ≤ j) (p c : ℝ) (ω : ℕ → Bool) :
    stoppedPayoff j p 1 c ω = Lemmarc.D001.stoppedPayoff j p c ω := by
  rw [stoppedPayoff_eq_count, countPayoff_one hj, Lemmarc.D001.stoppedPayoff_eq_count]

theorem maximum_one {j : ℕ} (hj : 1 ≤ j) (p c : ℝ) :
    mean j 1 c / p ^ (1 : ℝ) = c / (p * j) := by
  rw [mean_one hj, Real.rpow_one, div_div, mul_comm]

end Lemmarc.D001.V34A
