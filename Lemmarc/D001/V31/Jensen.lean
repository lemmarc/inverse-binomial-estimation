import Mathlib.Probability.Distributions.Gamma
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory

namespace Lemmarc.D001.V31

theorem lintegral_countable_mixture {Ω : Type*} [MeasurableSpace Ω] (ν : ℕ → Measure Ω)
    (w : ℕ → ℝ≥0∞) (f : Ω → ℝ≥0∞) :
    (∫⁻ x, f x ∂Measure.sum (fun k ↦ w k • ν k)) =
      ∑' k, w k * ∫⁻ x, f x ∂ν k := by
  rw [lintegral_sum_measure]
  simp [lintegral_smul_measure]
theorem gamma_jensen {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {f L : ℝ → ℝ}
    (hL : ConvexOn ℝ univ L) (hLc : Continuous L)
    (hf : Integrable f (gammaMeasure a b))
    (hLf : Integrable (L ∘ f) (gammaMeasure a b)) :
    L (∫ x, f x ∂gammaMeasure a b) ≤ ∫ x, L (f x) ∂gammaMeasure a b := by
  let gammaProb : IsProbabilityMeasure (gammaMeasure a b) :=
    isProbabilityMeasure_gammaMeasure ha hb
  exact hL.map_integral_le hLc.continuousOn isClosed_univ (by simp) hf hLf

theorem conditional_jensen_probe {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ mΩ) {f : Ω → ℝ} {L : ℝ → ℝ}
    (hL : ConvexOn ℝ univ L) (hLc : Continuous L)
    (hf : Integrable f μ) (hLf : Integrable (L ∘ f) μ) :
    L ∘ μ[f | m] ≤ᵐ[μ] μ[L ∘ f | m] :=
  ConvexOn.map_condExp_le_univ hm hL hLc.lowerSemicontinuous hf hLf

theorem integrated_conditional_jensen {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ mΩ) {f : Ω → ℝ} {L : ℝ → ℝ}
    (hL : ConvexOn ℝ univ L) (hLc : Continuous L) (hf : Integrable f μ)
    (hLf : Integrable (L ∘ f) μ) (hLmean : Integrable (L ∘ μ[f | m]) μ) :
    (∫ x, L (μ[f | m] x) ∂μ) ≤ ∫ x, L (f x) ∂μ := by
  calc
    _ ≤ ∫ x, μ[L ∘ f | m] x ∂μ :=
      integral_mono_ae hLmean integrable_condExp (conditional_jensen_probe hm hL hLc hf hLf)
    _ = _ := integral_condExp hm

#check integrated_conditional_jensen
#print axioms integrated_conditional_jensen
#check ae_eq_condExp_of_forall_setIntegral_eq
#check integral_condExp
#check gamma_jensen
#print axioms gamma_jensen
#check lintegral_countable_mixture
#check conditional_jensen_probe
#print axioms lintegral_countable_mixture
#print axioms conditional_jensen_probe

end Lemmarc.D001.V31
