import Lemmarc.D001.V34A.Fatou
import Lemmarc.D001.V34A.Stopped
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology BoundedContinuousFunction

namespace Lemmarc.D001.V34A

private theorem lintegral_shifted_test {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X) (f : ℝ →ᵇ ℝ)
    {C : ℝ} (hC : ‖f‖ ≤ C) :
    (∫⁻ x, ENNReal.ofReal (f (X x) + C) ∂μ) = ENNReal.ofReal ((∫ x, f (X x) ∂μ) + C) := by
  have hi : Integrable (fun x ↦ f (X x)) μ :=
    (integrable_const ‖f‖).mono' (f.continuous.measurable.comp hX).aestronglyMeasurable
      (ae_of_all _ fun x ↦ f.norm_coe_le_norm (X x))
  have hnonneg (x : Ω) : 0 ≤ f (X x) + C := by
    have hl := (abs_le.mp (f.norm_coe_le_norm (X x))).1
    linarith
  have hshift : Integrable (fun x ↦ f (X x) + C) μ := hi.add (integrable_const C)
  rw [lintegral_ofReal_eq_of_integrable_nonneg hshift (ae_of_all _ hnonneg)]
  simp [integral_add hi (integrable_const C)]

private theorem eventually_lt_stopped_test {j : ℕ} {q c : ℝ} (hq : 0 < q)
    (hqr : q < (j : ℝ) + 1) (hc : 0 < c) (f : ℝ →ᵇ ℝ) {t : ℝ}
    (ht : t < ∫ g, f (gammaPayoff q c g) ∂gammaMeasure ((j : ℝ) + 1) 1) :
    ∀ᶠ p in 𝓝[>] (0 : ℝ), t < ∫ ω, f (stoppedPayoff j p q c ω) ∂bernoulliPathMeasure p := by
  let C := ‖f‖ + |t| + 1
  have hC : ‖f‖ ≤ C := by dsimp [C]; linarith [abs_nonneg t]
  have htp : 0 < t + C := by dsimp [C]; linarith [neg_abs_le t, norm_nonneg f]
  let H (x : ℝ) := ENNReal.ofReal (f x + C)
  have hh : Continuous H := ENNReal.continuous_ofReal.comp (f.continuous.add continuous_const)
  let := isProbabilityMeasure_gammaMeasure (a := (j : ℝ) + 1) (r := 1) (by positivity) zero_lt_one
  have hf := gamma_lintegral_le_liminf hq hqr hc hh.continuousOn
  change (∫⁻ x, ENNReal.ofReal (f (gammaPayoff q c x) + C) ∂_) ≤ _ at hf
  rw [lintegral_shifted_test (measurable_gammaPayoff q c) f hC] at hf
  have he := eventually_lt_of_lt_liminf
    (((ENNReal.ofReal_lt_ofReal_iff_of_nonneg htp.le).2 (add_lt_add_left ht C)).trans_le hf)
  have hz : Tendsto (fun p : ℝ ↦ p) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [he, self_mem_nhdsWithin, hz.eventually_lt_const zero_lt_one] with p h hp hp1
  have hp' : 0 < p := hp
  let := V31.countMeasure_probability j hp' hp1
  change ENNReal.ofReal (t + C) < ∫⁻ k, ENNReal.ofReal (f (countPayoff j p q c k) + C) ∂_ at h
  rw [lintegral_shifted_test (measurable_countPayoff j p q c) f hC] at h
  rw [stoppedRisk_integral j hp' hp1 q c f]
  exact lt_of_add_lt_add_right (ENNReal.ofReal_lt_ofReal_iff'.mp h).1

/-- Weak convergence on the actual stopped Bernoulli experiment in its bounded
continuous test-function characterization. -/
theorem stopped_distribution_tests {j : ℕ} {q c : ℝ} (hq : 0 < q)
    (hqr : q < (j : ℝ) + 1) (hc : 0 < c) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun p ↦ ∫ ω, f (stoppedPayoff j p q c ω) ∂bernoulliPathMeasure p)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ g, f (gammaPayoff q c g) ∂gammaMeasure ((j : ℝ) + 1) 1)) := by
  apply tendsto_order.mpr
  refine ⟨fun _ ht ↦ eventually_lt_stopped_test hq hqr hc f ht, fun t ht ↦ ?_⟩
  have hn := eventually_lt_stopped_test hq hqr hc (-f) (t := -t) (by simpa [integral_neg] using neg_lt_neg ht)
  simpa [integral_neg] using hn

/-- The law of the unclipped estimator under the Bernoulli product experiment. -/
noncomputable def stoppedLaw (j : ℕ) (p q c : ℝ) : ProbabilityMeasure ℝ :=
  ProbabilityMeasure.map (⟨bernoulliPathMeasure p, inferInstance⟩ : ProbabilityMeasure (ℕ → Bool))
    (stoppedPayoff j p q c)

/-- The comparison law in the topology of weak convergence. -/
noncomputable def gammaPayoffLaw (j : ℕ) (q c : ℝ) : ProbabilityMeasure ℝ :=
  ProbabilityMeasure.map (⟨gammaMeasure ((j : ℝ) + 1) 1,
    isProbabilityMeasure_gammaMeasure (by positivity) zero_lt_one⟩ : ProbabilityMeasure ℝ) (gammaPayoff q c)

/-- As the success probability decreases to zero, the stopped payoff laws converge
weakly to the inverse-power image of the unit-rate Gamma law. -/
theorem stopped_distribution_tendsto {j : ℕ} {q c : ℝ} (hq : 0 < q)
    (hqr : q < (j : ℝ) + 1) (hc : 0 < c) :
    Tendsto (fun p ↦ stoppedLaw j p q c) (𝓝[>] (0 : ℝ)) (𝓝 (gammaPayoffLaw j q c)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  change Tendsto (fun p ↦ ∫ x, f x ∂(bernoulliPathMeasure p).map (stoppedPayoff j p q c))
    (𝓝[>] 0) (𝓝 (∫ x, f x ∂(gammaMeasure ((j : ℝ) + 1) 1).map (gammaPayoff q c)))
  simp_rw [integral_map (measurable_stoppedPayoff j _ q c).aemeasurable
    f.continuous.measurable.aestronglyMeasurable, integral_map (measurable_gammaPayoff q c).aemeasurable
    f.continuous.measurable.aestronglyMeasurable]
  exact stopped_distribution_tests hq hqr hc f

end Lemmarc.D001.V34A
