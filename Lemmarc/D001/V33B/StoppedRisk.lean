import Lemmarc.D001.V32.ConvexDomination

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
open Lemmarc.D001.V31

namespace Lemmarc.D001

/-- Normalized, unclipped estimator on the original Bernoulli path space, with r = j+1. -/
noncomputable def stoppedPayoff (j : ℕ) (p c : ℝ) (ω : ℕ → Bool) : ℝ :=
  c / (p * ((stoppedTrials j ω : ℝ) - 1))

theorem stoppedPayoff_eq_count (j : ℕ) (p c : ℝ) (ω : ℕ → Bool) :
    stoppedPayoff j p c ω = inverseCountPayoff j p c (stoppedFailures j ω) := by
  dsimp [stoppedPayoff, stoppedTrials, inverseCountPayoff]
  push_cast
  ring_nf

theorem stoppedRisk_integrable_iff (j : ℕ) {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (c : ℝ) (L : ℝ → ℝ) :
    Integrable (L ∘ stoppedPayoff j p c) (bernoulliPathMeasure p) ↔
    Integrable (L ∘ inverseCountPayoff j p c) (countMeasure j p) := by
  rw [← stoppedFailures_map j hp hp1, integrable_map_measure
    (measurable_of_countable _).aestronglyMeasurable (measurable_stoppedFailures j).aemeasurable]
  simp only [Function.comp_def, stoppedPayoff_eq_count]

theorem stoppedRisk_integral (j : ℕ) {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (c : ℝ) (L : ℝ → ℝ) :
    (∫ ω, L (stoppedPayoff j p c ω) ∂bernoulliPathMeasure p) =
      ∫ k, L (inverseCountPayoff j p c k) ∂countMeasure j p := by
  rw [← stoppedFailures_map j hp hp1, integral_map (measurable_stoppedFailures j).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  simp only [stoppedPayoff_eq_count]

theorem stoppedRisk_extended (j : ℕ) {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (c : ℝ) (L : ℝ → ℝ) :
    extendedRisk (bernoulliPathMeasure p) (L ∘ stoppedPayoff j p c) =
      extendedRisk (countMeasure j p) (L ∘ inverseCountPayoff j p c) := by
  rw [← stoppedFailures_map j hp hp1]
  simp only [extendedRisk, lintegral_map (measurable_of_countable _) (measurable_stoppedFailures j),
    Function.comp_apply, stoppedPayoff_eq_count]

/-- First-moment facts used by the finite-parameter equality and risk formulas. -/
theorem stoppedPayoff_moments {j : ℕ} (hj : 1 ≤ j) {p c : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hc : 0 < c) :
    (∀ ω, 0 < stoppedPayoff j p c ω) ∧
    Integrable (stoppedPayoff j p c) (bernoulliPathMeasure p) ∧
    (∫ ω, stoppedPayoff j p c ω ∂bernoulliPathMeasure p) = c / j := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hx, _, hi, _, hm, _, _⟩ :=
    inverseBinomial_convexDomination_qOne j hj p c hp hp1 hc
  exact ⟨hx, hi, hm⟩

end Lemmarc.D001
