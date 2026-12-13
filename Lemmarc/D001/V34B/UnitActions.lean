import Lemmarc.D001.V34B.Clipping
import Lemmarc.D001.V34B.External

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Lemmarc.D001.V34B

noncomputable def clippedRule {j : ℕ} {q c h : ℝ}
    (hq : 0 < q) (hqr : q < (j : ℝ)+1) (hc : 0 < c) (hh : 0 < h) : PositiveCountRule :=
  fun k ↦ ⟨Measure.dirac (⟨min (V34A.estimator j q c k) h,
    lt_min (mul_pos hc (V34A.gammaRatio_pos hq (by linarith [Nat.cast_nonneg (α := ℝ) k]))) hh⟩ :
    Ioi (0 : ℝ)), inferInstance⟩

theorem clippedRule_risk {j : ℕ} {p q c a b h : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hq : 0 < q) (hqr : q < (j : ℝ)+1) (hc : 0 < c) (ha : 0 < a) (hb : 0 < b)
    (hh : 0 < h) : countRuleRisk j (clippedRule hq hqr hc hh) p q a b =
      ENNReal.ofReal (clippedRisk j p q c a b h) := by
  let := V31.countMeasure_probability j hp hp1
  let L := fun x ↦ asymmAbsLoss a b (min x (h/p^q))
  have hreduce := V34A.stoppedRisk_integral j hp hp1 q c L
  have hi := asymmAbsLoss_integrable ((V34A.countPayoff_mean hp hp1 hq hqr hc).1.inf
    (integrable_const (h/p^q))) a b
  have hnn : 0 ≤ᵐ[V31.countMeasure j p] L ∘ V34A.countPayoff j p q c :=
    ae_of_all _ fun _ ↦ by dsimp [L, asymmAbsLoss]; positivity
  change _ = ENNReal.ofReal (∫ ω, L (V34A.stoppedPayoff j p q c ω) ∂bernoulliPathMeasure p)
  rw [hreduce]
  refine Eq.trans ?_ (ofReal_integral_eq_lintegral_ofReal (f := fun k ↦ L (V34A.countPayoff j p q c k)) hi hnn).symm
  unfold countRuleRisk clippedRule
  apply lintegral_congr
  intro k
  simp only [ProbabilityMeasure.coe_mk, lintegral_dirac]
  dsimp only [L, Function.comp_apply, V34A.countPayoff, V34A.estimator]
  rw [min_div_div_right (Real.rpow_pos_of_pos hp q).le]

/-- Almost-sure action restrictions at every count allow arbitrary randomized rules. -/
def SupportedRules (S : Set ℝ) := {K : PositiveCountRule //
  ∀ k, ∀ᵐ (z : Ioi (0 : ℝ)) ∂(K k : Measure (Ioi (0 : ℝ))), (z : ℝ) ∈ S}

private theorem clipped_supported {j : ℕ} {q c h : ℝ}
    (hq : 0 < q) (hqr : q < (j : ℝ)+1) (hc : 0 < c) (hh : 0 < h)
    {S : Set ℝ} (hS : Ioc (0 : ℝ) h ⊆ S) :
    ∀ k, ∀ᵐ (z : Ioi (0 : ℝ)) ∂(clippedRule hq hqr hc hh k : Measure (Ioi (0 : ℝ))), (z : ℝ) ∈ S := by
  intro k
  rw [clippedRule, ProbabilityMeasure.coe_mk, ae_dirac_eq, Filter.eventually_pure]
  exact hS ⟨lt_min (mul_pos hc (V34A.gammaRatio_pos hq (by linarith [Nat.cast_nonneg (α := ℝ) k]))) hh,
    min_le_right _ _⟩

private theorem supported_minimax {j : ℕ} {q m a b h : ℝ}
    (hq : 0 < q) (hqr : q < (j : ℝ)+1) (hm : 0 < m) (ha : 0 < a) (hb : 0 < b)
    (hF : cdf (gammaMeasure ((j : ℝ)+1-q) 1) m = a/(a+b)) (hM : MendoLimsupLower j q a b)
    (hh : 0 < h) {S : Set ℝ} (hS : Ioc (0 : ℝ) h ⊆ S)
    (hu : ∀ p ∈ Ioo (0 : ℝ) 1, clippedRisk j p q (m^q) a b h ≤ gammaRisk j q (m^q) a b) :
    let V := ENNReal.ofReal (a-(a+b)*cdf (gammaMeasure ((j : ℝ)+1) 1) m)
    (⨅ K : SupportedRules S, ⨆ p : Ioo (0 : ℝ) 1, countRuleRisk j K.val p q a b) = V ∧
    (⨆ p : Ioo (0 : ℝ) 1, countRuleRisk j (clippedRule hq hqr (Real.rpow_pos_of_pos hm q) hh) p q a b) = V := by
  intro V
  have hc := Real.rpow_pos_of_pos hm q
  let K : SupportedRules S := ⟨clippedRule hq hqr hc hh, clipped_supported hq hqr hc hh hS⟩
  have hlow := positive_lower_of_mendo hq hqr hm ha hb hF hM
  have hub : (⨆ p : Ioo (0 : ℝ) 1, countRuleRisk j K.val p q a b) ≤ V := by
    refine iSup_le fun p ↦ ?_
    rw [show K.val = _ from (rfl : K.val = clippedRule hq hqr hc hh),
      clippedRule_risk p.property.1 p.property.2 hq hqr hc ha hb hh]
    exact ENNReal.ofReal_le_ofReal ((hu p p.property).trans_eq (gammaRisk_at_quantile hq hqr hm ha hb hF))
  exact ⟨((iInf_le _ K).trans hub).antisymm (le_iInf fun D ↦ hlow D.val), hub.antisymm (hlow K.val)⟩

theorem unit_minimax_of_mendo {j : ℕ} {q m a b : ℝ}
    (hq : 0 < q) (hqr : q < (j : ℝ)+1) (hm : 0 < m) (ha : 0 < a) (hb : 0 < b)
    (hF : cdf (gammaMeasure ((j : ℝ)+1-q) 1) m = a/(a+b)) (hM : MendoLimsupLower j q a b) :
    let V := ENNReal.ofReal (a-(a+b)*cdf (gammaMeasure ((j : ℝ)+1) 1) m)
    (⨅ K : SupportedRules (Ioc (0 : ℝ) 1), ⨆ p : Ioo (0 : ℝ) 1, countRuleRisk j K.val p q a b) = V ∧
    (⨆ p : Ioo (0 : ℝ) 1, countRuleRisk j (clippedRule hq hqr (Real.rpow_pos_of_pos hm q) zero_lt_one) p q a b) = V :=
  supported_minimax hq hqr hm ha hb hF hM zero_lt_one (fun _ h ↦ h) fun p hp ↦
    (clippedRisk_le_of_target_le hp.1 hp.2 hq hqr (Real.rpow_pos_of_pos hm q) hb.le
      (Real.rpow_le_one hp.1.le hp.2.le hq.le)).trans
      ((family_risk_bounds hq hqr (Real.rpow_pos_of_pos hm q) ha hb).1 p hp).le

theorem open_unit_minimax_of_mendo {j : ℕ} {q m a b : ℝ}
    (hq : 0 < q) (hqr : q < (j : ℝ)+1) (hm : 0 < m) (ha : 0 < a) (hb : 0 < b)
    (hF : cdf (gammaMeasure ((j : ℝ)+1-q) 1) m = a/(a+b)) (hM : MendoLimsupLower j q a b) :
    let V := ENNReal.ofReal (a-(a+b)*cdf (gammaMeasure ((j : ℝ)+1) 1) m)
    ∃ h : ℝ, ∃ hh : 0 < h, h < 1 ∧
    (⨅ K : SupportedRules (Ioo (0 : ℝ) 1), ⨆ p : Ioo (0 : ℝ) 1, countRuleRisk j K.val p q a b) = V ∧
    (⨆ p : Ioo (0 : ℝ) 1, countRuleRisk j (clippedRule hq hqr (Real.rpow_pos_of_pos hm q) hh) p q a b) = V := by
  intro V
  obtain ⟨h, hrange, hu⟩ := exists_open_cutoff (p₀ := 1/2) (by norm_num) (by norm_num)
    hq hqr (Real.rpow_pos_of_pos hm q) ha hb
  have hh := (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 1/2) q).trans hrange.1
  exact ⟨h, hh, hrange.2, supported_minimax hq hqr hm ha hb hF hM hh
    (fun _ hx ↦ ⟨hx.1, hx.2.trans_lt hrange.2⟩) (fun p hp ↦ (hu p hp).le)⟩

end Lemmarc.D001.V34B
