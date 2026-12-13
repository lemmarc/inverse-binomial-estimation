import Lemmarc.D001.V34B.Optimizer

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace Lemmarc.D001.V34B

/-- A parameter-independent probability law on strictly positive actions at each failure count.
For threshold `j+1`, failure count `k` corresponds to total trial count `j+k+1`. -/
abbrev PositiveCountRule := ℕ → ProbabilityMeasure (Ioi (0 : ℝ))

/-- The risk in the fixed inverse-binomial experiment, allowing infinite expectation. -/
noncomputable def countRuleRisk (j : ℕ) (K : PositiveCountRule) (p q a b : ℝ) : ℝ≥0∞ :=
  ∫⁻ k, ∫⁻ z, ENNReal.ofReal (asymmAbsLoss a b ((z : ℝ) / p ^ q))
    ∂(K k : Measure (Ioi (0 : ℝ))) ∂V31.countMeasure j p

/-- Mendo's risk for estimating `p` under the loss `x ↦ L(x^q)`. -/
noncomputable def transformedRisk (j : ℕ) (K : PositiveCountRule) (p q a b : ℝ) : ℝ≥0∞ :=
  ∫⁻ k, ∫⁻ d, ENNReal.ofReal (asymmAbsLoss a b (((d : ℝ) / p) ^ q))
    ∂(K k : Measure (Ioi (0 : ℝ))) ∂V31.countMeasure j p

noncomputable def rootAction (q : ℝ) (z : Ioi (0 : ℝ)) : Ioi (0 : ℝ) :=
  ⟨(z : ℝ) ^ q⁻¹, Real.rpow_pos_of_pos z.property _⟩

/-- Taking the positive root acts on each realized output of a randomized rule. -/
noncomputable def rootRule (q : ℝ) (K : PositiveCountRule) : PositiveCountRule :=
  fun k ↦ (K k).map (rootAction q)

theorem action_loss_transform {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (a b : ℝ) (z : Ioi (0 : ℝ)) :
    asymmAbsLoss a b (((rootAction q z : ℝ) / p) ^ q) =
    asymmAbsLoss a b ((z : ℝ) / p ^ q) := by
  rw [Real.div_rpow (rootAction q z).property.le hp.le]
  simp only [rootAction, Real.rpow_inv_rpow z.property.le hq.ne']

theorem rootRule_risk {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (j : ℕ) (K : PositiveCountRule) (a b : ℝ) :
    transformedRisk j (rootRule q K) p q a b = countRuleRisk j K p q a b := by
  unfold transformedRisk countRuleRisk
  apply lintegral_congr
  intro k
  have hf : Measurable (rootAction q) :=
    (measurable_subtype_coe.pow_const _).subtype_mk
  have hg : Measurable (fun d : Ioi (0 : ℝ) ↦
      ENNReal.ofReal (asymmAbsLoss a b (((d : ℝ) / p)^q))) := by
    unfold asymmAbsLoss
    fun_prop
  simp only [rootRule, ProbabilityMeasure.toMeasure_map, lintegral_map hg hf,
    action_loss_transform hp hq]

/-- The lower-bound direction of Mendo's Theorem 3 for the transformed loss.
The benchmark from his Eq. (18) is the Gamma comparison infimum over all positive scales. -/
def MendoLimsupLower (j : ℕ) (q a b : ℝ) : Prop :=
  ∀ K : PositiveCountRule,
    (⨅ Ω : Ioi (0 : ℝ), ENNReal.ofReal (gammaRisk j q ((Ω : ℝ)^q) a b)) ≤
      limsup (fun p ↦ transformedRisk j K p q a b) (𝓝[>] 0)

/-- A genuine asymptotic external obligation implies the explicit uniform lower bound. -/
theorem positive_lower_of_mendo {j : ℕ} {q a b m : ℝ}
    (hq : 0 < q) (hqr : q < (j : ℝ)+1) (hm : 0 < m) (ha : 0 < a) (hb : 0 < b)
    (hF : cdf (gammaMeasure ((j:ℝ)+1-q) 1) m = a/(a+b))
    (hM : MendoLimsupLower j q a b) (K : PositiveCountRule) :
    ENNReal.ofReal (a - (a+b)*cdf (gammaMeasure ((j:ℝ)+1) 1) m) ≤
      ⨆ p : Ioo (0 : ℝ) 1, countRuleRisk j K p q a b := by
  have hval : gammaRisk j q (m^q) a b = _ := gammaRisk_at_quantile hq hqr hm ha hb hF
  rw [← hval]
  refine le_trans (b := ⨅ Ω : Ioi (0 : ℝ), ENNReal.ofReal (gammaRisk j q ((Ω : ℝ)^q) a b))
    (le_iInf fun Ω ↦ ?_) ((hM (rootRule q K)).trans ?_)
  · apply ENNReal.ofReal_le_ofReal
    by_cases heq : (Ω : ℝ)^q = m^q
    · rw [heq]
    exact (gammaRisk_strict_min hq hqr hm ha hb hF (Real.rpow_pos_of_pos Ω.property _) heq).le
  · apply limsup_le_of_le isCobounded_le_of_bot
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
      with p hp hp1
    rw [rootRule_risk hp hq]
    exact le_iSup (fun p : Ioo (0 : ℝ) 1 ↦ countRuleRisk j K p q a b) ⟨p,hp,hp1⟩

/-- The raw Gamma-ratio action, embedded as a deterministic probability kernel. -/
noncomputable def gammaRatioRule {j : ℕ} {q c : ℝ}
    (hq : 0 < q) (hqr : q < (j : ℝ)+1) (hc : 0 < c) : PositiveCountRule :=
  fun k ↦ ⟨Measure.dirac (⟨c * V34A.gammaRatio ((j : ℝ)+k+1) q,
    mul_pos hc (V34A.gammaRatio_pos hq (by linarith [Nat.cast_nonneg (α := ℝ) k]))⟩ :
      Ioi (0 : ℝ)), inferInstance⟩

theorem gammaRatioRule_risk {j : ℕ} {p q c a b : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hq : 0 < q) (hqr : q < (j : ℝ)+1) (hc : 0 < c) (ha : 0 < a) (hb : 0 < b) :
    countRuleRisk j (gammaRatioRule hq hqr hc) p q a b =
      ENNReal.ofReal (V34A.asymmetricRisk j p q c a b) := by
  let := V31.countMeasure_probability j hp hp1
  unfold countRuleRisk gammaRatioRule V34A.asymmetricRisk
  rw [V34A.stoppedRisk_integral j hp hp1 q c]
  have hnonneg : 0 ≤ᵐ[V31.countMeasure j p] (asymmAbsLoss a b ∘ V34A.countPayoff j p q c) :=
    ae_of_all _ fun k ↦ by change 0 ≤ asymmAbsLoss a b _; unfold asymmAbsLoss; positivity
  refine Eq.trans ?_ (ofReal_integral_eq_lintegral_ofReal
    (asymmAbsLoss_integrable (V34A.countPayoff_mean hp hp1 hq hqr hc).1 a b) hnonneg).symm
  apply lintegral_congr
  intro k
  exact lintegral_dirac _ (fun z : Ioi (0 : ℝ) ↦ ENNReal.ofReal (asymmAbsLoss a b ((z : ℝ)/p^q)))

/-- Assuming Mendo's asymptotic lower bound, the optimum over all positive randomized
count rules equals the closed-form risk and is attained by the unrandomized Gamma ratio. -/
theorem positive_minimax_of_mendo {j : ℕ} {q a b m : ℝ}
    (hq : 0 < q) (hqr : q < (j : ℝ)+1) (hm : 0 < m) (ha : 0 < a) (hb : 0 < b)
    (hF : cdf (gammaMeasure ((j:ℝ)+1-q) 1) m = a/(a+b))
    (hM : MendoLimsupLower j q a b) :
    let V := ENNReal.ofReal (a - (a+b)*cdf (gammaMeasure ((j:ℝ)+1) 1) m)
    let Kstar := gammaRatioRule hq hqr (Real.rpow_pos_of_pos hm q)
    (⨅ K : PositiveCountRule, ⨆ p : Ioo (0 : ℝ) 1, countRuleRisk j K p q a b) = V ∧
      (⨆ p : Ioo (0 : ℝ) 1, countRuleRisk j Kstar p q a b) = V := by
  intro V Kstar
  have hlow := positive_lower_of_mendo hq hqr hm ha hb hF hM
  have hc := Real.rpow_pos_of_pos hm q
  have hu : (⨆ p : Ioo (0 : ℝ) 1, countRuleRisk j Kstar p q a b) ≤ V := by
    refine iSup_le fun p ↦ ?_
    rw [gammaRatioRule_risk p.property.1 p.property.2 hq hqr hc ha hb]
    apply ENNReal.ofReal_le_ofReal
    have h := (family_risk_bounds hq hqr hc ha hb).1 p p.property
    exact h.le.trans_eq (gammaRisk_at_quantile hq hqr hm ha hb hF)
  exact ⟨((iInf_le _ Kstar).trans hu).antisymm (le_iInf hlow), hu.antisymm (hlow Kstar)⟩

end Lemmarc.D001.V34B
