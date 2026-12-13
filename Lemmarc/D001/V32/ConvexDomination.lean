import Lemmarc.D001.V32.ConvexDominationCore
import Lemmarc.D001.V32.StoppedBernoulli

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Lemmarc.D001

/-- The one-parameter, q = 1 part of Theorem I for the Bernoulli
experiment, with success threshold r = j + 1. -/
theorem inverseBinomial_convexDomination_qOne (j : ℕ) (hj : 1 ≤ j)
    (p c : ℝ) (hp : 0 < p) (hp1 : p < 1) (hc : 0 < c) :
    let μ := bernoulliPathMeasure p
    let ν := gammaMeasure ((j : ℝ) + 1) 1
    let N := stoppedTrials j
    let X (ω : ℕ → Bool) := c / (p * ((N ω : ℝ) - 1))
    let Y (g : ℝ) := c / g
    IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
    iIndepFun (fun (i : ℕ) (ω : ℕ → Bool) ↦ ω i) μ ∧
    (∀ i : ℕ, μ {ω | ω i = true} = ENNReal.ofReal p) ∧
    Measurable N ∧ (∀ ω, j + 1 ≤ N ω) ∧
    (∀ᵐ ω ∂μ, (∀ m < N ω, (prefixSuccesses ω m).card < j + 1) ∧
      j + 1 ≤ (prefixSuccesses ω (N ω)).card) ∧
    (∀ n, μ {ω | N ω = n} =
      if j + 1 ≤ n then
        ENNReal.ofReal (((n - 1).choose j : ℝ) * p ^ (j + 1) * (1 - p) ^ (n - (j + 1)))
      else 0) ∧
    IsProbabilityMeasure (countGammaJoint j p) ∧
    (countGammaJoint j p).map Prod.fst = μ.map (stoppedFailures j) ∧
    (countGammaJoint j p).map Prod.snd = ν ∧
    (∀ ω, 0 < X ω) ∧ (∀ᵐ g ∂ν, 0 < Y g) ∧
    Integrable X μ ∧ Integrable Y ν ∧
    (∫ ω, X ω ∂μ) = c / j ∧ (∫ g, Y g ∂ν) = c / j ∧
    ∀ L : ℝ → ℝ, ConvexOn ℝ (Ioi 0) L →
      (∃ a b : ℝ, ∀ x ∈ Ioi (0 : ℝ), a * x + b ≤ L x) ∧
      Integrable (fun ω ↦ max (-(L (X ω))) 0) μ ∧
      Integrable (fun g ↦ max (-(L (Y g))) 0) ν ∧
      (∀ a b : ℝ, (∀ x ∈ Ioi (0 : ℝ), a * x + b ≤ L x) →
        (∫⁻ ω, ENNReal.ofReal (L (X ω) - (a * X ω + b)) ∂μ) ≤
          ∫⁻ g, ENNReal.ofReal (L (Y g) - (a * Y g + b)) ∂ν) ∧
      extendedRisk μ (L ∘ X) ≤ extendedRisk ν (L ∘ Y) ∧
      (Integrable (L ∘ Y) ν →
        Integrable (L ∘ X) μ ∧ (∫ ω, L (X ω) ∂μ) ≤ ∫ g, L (Y g) ∂ν) := by
  let μ := bernoulliPathMeasure p
  let ν := gammaMeasure ((j : ℝ) + 1) 1
  let X (ω : ℕ → Bool) := c / (p * ((stoppedTrials j ω : ℝ) - 1))
  let Y (g : ℝ) := c / g
  have hXeq : X = inverseCountPayoff j p c ∘ stoppedFailures j := by
    funext ω
    dsimp [X, stoppedTrials, inverseCountPayoff]
    push_cast
    ring_nf
  have hs := measurable_stoppedFailures j
  have hmap := stoppedFailures_map j hp hp1
  have hcoin (i : ℕ) : μ {ω | ω i = true} = ENNReal.ofReal p := by
    change μ ((fun ω ↦ ω i) ⁻¹' {true}) = _
    rw [← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton true),
      bernoulliPath_coordinate, bernoulliTrial_singleton hp.le hp1.le]
    rfl
  have hshape : 1 < (j : ℝ) + 1 := by
    have hj' : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
    linarith
  let hν : IsProbabilityMeasure ν :=
    isProbabilityMeasure_gammaMeasure (by exact zero_lt_one.trans hshape) zero_lt_one
  obtain ⟨hYi, hYm⟩ := gamma_scaled_reciprocal_mean hshape zero_lt_one c
  simp only [mul_one, add_sub_cancel_right] at hYm
  have hYp : ∀ᵐ g ∂ν, 0 < Y g := inverseGammaPayoff_ae_pos ((j : ℝ) + 1) 1 hc
  obtain ⟨hKi, hKm⟩ := inverseCountPayoff_mean hj hp hp1 hc
  have hXi : Integrable X μ := by
    rw [hXeq]
    rw [← hmap] at hKi
    exact hKi.comp_measurable hs
  have hXm : (∫ ω, X ω ∂μ) = c / j := by
    rw [hXeq, ← hKm, ← hmap]
    exact (integral_map hs.aemeasurable (measurable_of_countable
      (inverseCountPayoff j p c)).aestronglyMeasurable).symm
  have hXp (ω : ℕ → Bool) : 0 < X ω := by
    rw [hXeq]
    exact inverseCountPayoff_pos hj hp hc
  dsimp only
  refine ⟨inferInstance, hν, bernoulliPath_independent p, hcoin, measurable_stoppedTrials j,
    stoppedTrials_support j, stoppedTrials_ae j hp hp1, fun n ↦ stoppedTrials_measure j n hp hp1,
    countGammaJoint_probability j hp hp1, (countGammaJoint_fst j hp).trans hmap.symm,
    countGammaJoint_snd j hp hp1, hXp, hYp, hXi, hYi, hXm, hYm, ?_⟩
  intro L hL
  have hgap (a b : ℝ) (hab : ∀ x ∈ Ioi (0 : ℝ), a * x + b ≤ L x) :
      (∫⁻ ω, ENNReal.ofReal (L (X ω) - (a * X ω + b)) ∂μ) ≤
        ∫⁻ g, ENNReal.ofReal (L (Y g) - (a * Y g + b)) ∂ν := by
    rw [hXeq]
    refine (lintegral_map (μ := μ) (g := stoppedFailures j) (measurable_of_countable
      (fun k ↦ ENNReal.ofReal (L (inverseCountPayoff j p c k) -
        (a * inverseCountPayoff j p c k + b)))) hs).symm.le.trans ?_
    rw [hmap]
    exact inverseCountPayoff_gap_le hj hp hp1 hc hL a b hab
  have hXa : ∀ᵐ ω ∂μ, X ω ∈ Ioi (0 : ℝ) := ae_of_all _ hXp
  have hmean : (∫ ω, X ω ∂μ) = ∫ g, Y g ∂ν := hXm.trans hYm.symm
  obtain ⟨hsupport, hnegX, hnegY, hfinite⟩ :=
    rayLoss_comparison hL hXa hYp hXi hYi hmean hgap
  refine ⟨hsupport, hnegX, hnegY, hgap, ?_, hfinite⟩
  obtain ⟨a, b, hab⟩ := hsupport
  exact (affineGap_le_iff_extendedRisk_le hL hXa hYp hXi hYi hmean a b hab).mp (hgap a b hab)

end Lemmarc.D001
