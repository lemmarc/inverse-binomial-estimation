import Lemmarc.D001.V32.ConvexDomination
import Lemmarc.D001.V33A.GammaSupport
import Lemmarc.D001.V33A.JensenEquality

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Lemmarc.D001

open _root_.Lemmarc.D001.V31

private theorem inverseCountPayoff_loss_strict (j : ℕ) (hj : 1 ≤ j)
    (p c : ℝ) (hp : 0 < p) (hp1 : p < 1) (hc : 0 < c)
    {L : ℝ → ℝ} (hL : ConvexOn ℝ (Ioi 0) L)
    (hfinite : Integrable (fun g : ℝ ↦ L (c / g)) (gammaMeasure ((j : ℝ) + 1) 1))
    (hna : ¬ ∃ a b : ℝ, ∀ x ∈ Ioi (0 : ℝ), L x = a * x + b) :
    (∫ k, L (inverseCountPayoff j p c k) ∂countMeasure j p) <
      ∫ g, L (c / g) ∂gammaMeasure ((j : ℝ) + 1) 1 := by
  let μ := countMeasure j p
  let ν := gammaMeasure ((j : ℝ) + 1) 1
  let X := inverseCountPayoff j p c
  let Y (g : ℝ) := c / g
  obtain ⟨hμ, hν, hXp, hYp, hX, hY, hXm, hYm, hbase⟩ :=
    firstTheoremCountLaw j hj p c hp hp1 hc
  obtain ⟨⟨a, b, hab⟩, _, _, _, hfiniteCase⟩ := hbase L hL
  obtain ⟨hLX, _⟩ := hfiniteCase hfinite
  change Integrable X μ at hX
  change Integrable Y ν at hY
  change Integrable (L ∘ X) μ at hLX
  change Integrable (L ∘ Y) ν at hfinite
  change (∫ k, X k ∂μ) = _ at hXm
  change (∫ g, Y g ∂ν) = _ at hYm
  let gap (x : ℝ) := L x - (a * x + b)
  let w (k : ℕ) := ENNReal.ofReal (countWeight j p k)
  let A (k : ℕ) := w k * ENNReal.ofReal (gap (X k))
  let B (k : ℕ) := w k * ∫⁻ g, ENNReal.ofReal (gap (Y g)) ∂gammaComponent j p k
  have hsumX : (∫⁻ k, ENNReal.ofReal (gap (X k)) ∂μ) = ∑' k, A k :=
    lintegral_countMeasure j p _
  have hsumY : (∫⁻ g, ENNReal.ofReal (gap (Y g)) ∂ν) = ∑' k, B k :=
    lintegral_gamma_mixture j hp hp1 _
  have hAX : Integrable (fun k ↦ a * X k + b) μ := (hX.const_mul a).add (integrable_const b)
  have hAY : Integrable (fun g ↦ a * Y g + b) ν := (hY.const_mul a).add (integrable_const b)
  have hgapX : Integrable (gap ∘ X) μ := hLX.sub hAX
  have hgapY : Integrable (gap ∘ Y) ν := hfinite.sub hAY
  have hgapX₀ : 0 ≤ᵐ[μ] gap ∘ X :=
    ae_of_all _ fun k ↦ sub_nonneg.mpr (hab (X k) (hXp k))
  have hgapY₀ : 0 ≤ᵐ[ν] gap ∘ Y := hYp.mono fun g hg ↦ sub_nonneg.mpr (hab (Y g) hg)
  have hgapXfin := (lintegral_ofReal_ne_top_iff_integrable hgapX.aestronglyMeasurable hgapX₀).mpr hgapX
  have hgapYfin := (lintegral_ofReal_ne_top_iff_integrable hgapY.aestronglyMeasurable hgapY₀).mpr hgapY
  have hw (k : ℕ) : 0 < w k := ENNReal.ofReal_pos.mpr (countWeight_pos j k hp hp1)

  -- Each positively weighted component inherits integrability from the marginal.
  have hcomponent (k : ℕ) : Integrable (L ∘ Y) (gammaComponent j p k) := by
    apply (integrable_smul_measure (hw k).ne' ENNReal.ofReal_ne_top).mp
    apply hfinite.mono_measure
    change w k • gammaComponent j p k ≤ gammaMeasure ((j : ℝ) + 1) 1
    rw [← gamma_mixture_measure j hp hp1]
    exact Measure.le_sum (fun n ↦ w n • gammaComponent j p n) k

  -- Every component has the same equality criterion. The sum needs only one strict term.
  have hterm (k : ℕ) : A k < B k := by
    let := gammaComponent_probability j k hp
    obtain ⟨hi, hm⟩ := gamma_component_reciprocal_mean hj k hp c
    change Integrable Y (gammaComponent j p k) at hi
    change (∫ g, Y g ∂gammaComponent j p k) = X k at hm
    have hpos : ∀ᵐ g ∂gammaComponent j p k, Y g ∈ Ioi (0 : ℝ) :=
      inverseGammaPayoff_ae_pos _ _ hc
    have hmpos : (∫ g, Y g ∂gammaComponent j p k) ∈ Ioi (0 : ℝ) := hm.symm ▸ hXp k
    have hJ := ray_jensen_of_integrable hL hpos hi hmpos (hcomponent k)
    have hEq := ray_jensen_eq_iff_affine hL hpos hi hmpos (hcomponent k)
      (fun hU hUne hUpos ↦ gammaComponent_reciprocal_open_pos j k hp hc hU hUne hUpos)
    have hJstrict := lt_of_le_of_ne hJ (fun he ↦ hna (hEq.mp he))
    rw [hm] at hJ hJstrict
    have hAi : Integrable (fun g ↦ a * Y g + b) (gammaComponent j p k) :=
      (hi.const_mul a).add (integrable_const b)
    have hGi : Integrable (gap ∘ Y) (gammaComponent j p k) := (hcomponent k).sub hAi
    have hG₀ : 0 ≤ᵐ[gammaComponent j p k] gap ∘ Y :=
      hpos.mono fun g hg ↦ sub_nonneg.mpr (hab (Y g) hg)
    have hG : (∫⁻ g, ENNReal.ofReal (gap (Y g)) ∂gammaComponent j p k) =
        ENNReal.ofReal ((∫ g, L (Y g) ∂gammaComponent j p k) - (a * X k + b)) := by
      change (∫⁻ g, ENNReal.ofReal ((gap ∘ Y) g) ∂gammaComponent j p k) = _
      rw [lintegral_ofReal_eq_of_integrable_nonneg hGi hG₀]
      change ENNReal.ofReal (∫ g, (L ∘ Y) g - (a * Y g + b) ∂gammaComponent j p k) = _
      rw [integral_sub (hcomponent k) hAi, integral_affine hi, hm]
      rfl
    have hGlt : gap (X k) < (∫ g, L (Y g) ∂gammaComponent j p k) - (a * X k + b) :=
      sub_lt_sub_right hJstrict _
    change w k * ENNReal.ofReal (gap (X k)) <
      w k * (∫⁻ g, ENNReal.ofReal (gap (Y g)) ∂gammaComponent j p k)
    rw [hG]
    exact ENNReal.mul_lt_mul_right (hw k).ne' ENNReal.ofReal_ne_top
      ((ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (sub_nonneg.mpr (hab (X k) (hXp k))) hGlt)).2 hGlt)

  have hsum := ENNReal.tsum_lt_tsum (hsumX ▸ hgapXfin) (fun k ↦ (hterm k).le) (hterm 0)
  have hlg : (∫ k, (gap ∘ X) k ∂μ) < ∫ g, (gap ∘ Y) g ∂ν := by
    rw [integral_eq_lintegral_of_nonneg_ae hgapX₀ hgapX.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae hgapY₀ hgapY.aestronglyMeasurable]
    exact (ENNReal.toReal_lt_toReal hgapXfin hgapYfin).2 (hsumX.symm ▸ hsumY.symm ▸ hsum)
  change (∫ k, (L ∘ X) k - (a * X k + b) ∂μ) <
    ∫ g, (L ∘ Y) g - (a * Y g + b) ∂ν at hlg
  rw [integral_sub hLX hAX, integral_sub hfinite hAY, integral_affine hX,
    integral_affine hY, hXm, hYm] at hlg
  exact (sub_lt_sub_iff_right _).mp hlg

/-- Strict domination by the Gamma limit for every non-affine ray-convex loss of finite risk. -/
theorem inverseBinomial_convexDomination_strict (j : ℕ) (hj : 1 ≤ j)
    (p c : ℝ) (hp : 0 < p) (hp1 : p < 1) (hc : 0 < c)
    {L : ℝ → ℝ} (hL : ConvexOn ℝ (Ioi 0) L)
    (hfinite : Integrable (fun g : ℝ ↦ L (c / g)) (gammaMeasure ((j : ℝ) + 1) 1))
    (hna : ¬ ∃ a b : ℝ, ∀ x ∈ Ioi (0 : ℝ), L x = a * x + b) :
    (∫ ω, L (c / (p * ((stoppedTrials j ω : ℝ) - 1))) ∂bernoulliPathMeasure p) <
      ∫ g, L (c / g) ∂gammaMeasure ((j : ℝ) + 1) 1 := by
  have hXeq (ω : ℕ → Bool) :
      c / (p * ((stoppedTrials j ω : ℝ) - 1)) = inverseCountPayoff j p c (stoppedFailures j ω) := by
    dsimp [stoppedTrials, inverseCountPayoff]
    push_cast
    ring_nf
  simp_rw [hXeq]
  rw [← integral_map (measurable_stoppedFailures j).aemeasurable
    (measurable_of_countable (fun k ↦ L (inverseCountPayoff j p c k))).aestronglyMeasurable,
    stoppedFailures_map j hp hp1]
  exact inverseCountPayoff_loss_strict j hj p c hp hp1 hc hL hfinite hna

/-- At finite Gamma comparison risk, equality of stopped and Gamma risks is equivalent to
affinity on the whole positive ray. -/
theorem inverseBinomial_convexDomination_eq_iff_affine (j : ℕ) (hj : 1 ≤ j)
    (p c : ℝ) (hp : 0 < p) (hp1 : p < 1) (hc : 0 < c)
    {L : ℝ → ℝ} (hL : ConvexOn ℝ (Ioi 0) L)
    (hfinite : Integrable (fun g : ℝ ↦ L (c / g)) (gammaMeasure ((j : ℝ) + 1) 1)) :
    let X (ω : ℕ → Bool) := c / (p * ((stoppedTrials j ω : ℝ) - 1))
    let Y (g : ℝ) := c / g
    Integrable (L ∘ X) (bernoulliPathMeasure p) ∧
      ((∫ ω, L (X ω) ∂bernoulliPathMeasure p) = ∫ g, L (Y g) ∂gammaMeasure ((j : ℝ) + 1) 1 ↔
        ∃ a b : ℝ, ∀ x ∈ Ioi (0 : ℝ), L x = a * x + b) := by
  dsimp only
  obtain ⟨hμ, hν, _, _, _, _, _, _, _, _, _, hXp, hYp, hX, hY, hXm, hYm, hbase⟩ :=
    inverseBinomial_convexDomination_qOne j hj p c hp hp1 hc
  obtain ⟨_, _, _, _, _, hcase⟩ := hbase L hL
  refine ⟨(hcase hfinite).1, ?_⟩
  constructor
  · intro heq
    by_contra hna
    exact (inverseBinomial_convexDomination_strict j hj p c hp hp1 hc hL hfinite hna).ne heq
  · rintro ⟨a, b, hab⟩
    let X (ω : ℕ → Bool) := c / (p * ((stoppedTrials j ω : ℝ) - 1))
    let Y (g : ℝ) := c / g
    change (∫ ω, L (X ω) ∂bernoulliPathMeasure p) = ∫ g, L (Y g) ∂gammaMeasure ((j : ℝ) + 1) 1
    have hXa : (fun ω ↦ L (X ω)) =ᵐ[bernoulliPathMeasure p] fun ω ↦ a * X ω + b :=
      ae_of_all _ fun ω ↦ hab _ (hXp ω)
    have hYa : (fun g ↦ L (Y g)) =ᵐ[gammaMeasure ((j : ℝ) + 1) 1] fun g ↦ a * Y g + b :=
      hYp.mono fun _ hpos ↦ hab _ hpos
    change Integrable X (bernoulliPathMeasure p) at hX
    change Integrable Y (gammaMeasure ((j : ℝ) + 1) 1) at hY
    change (∫ ω, X ω ∂bernoulliPathMeasure p) = _ at hXm
    change (∫ g, Y g ∂gammaMeasure ((j : ℝ) + 1) 1) = _ at hYm
    rw [integral_congr_ae hXa, integral_congr_ae hYa, integral_affine hX,
      integral_affine hY, hXm, hYm]

end Lemmarc.D001
