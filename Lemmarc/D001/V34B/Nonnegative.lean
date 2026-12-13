import Lemmarc.D001.V34B.UnitActions

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Lemmarc.D001.V34B

abbrev NonnegativeCountRule := ℕ → ProbabilityMeasure (Ici (0 : ℝ))

noncomputable def nonnegativeRuleRisk (j : ℕ) (K : NonnegativeCountRule) (p q a b : ℝ) : ℝ≥0∞ :=
  ∫⁻ k, ∫⁻ z, ENNReal.ofReal (asymmAbsLoss a b ((z : ℝ) / p ^ q))
    ∂(K k : Measure (Ici (0 : ℝ))) ∂V31.countMeasure j p

/-- Midpoint convexity of the loss on the entire real line, including zero. -/
theorem asymmAbsLoss_midpoint {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (u v : ℝ) :
    2 * asymmAbsLoss a b ((u+v)/2) ≤ asymmAbsLoss a b u + asymmAbsLoss a b v := by
  have half (x y : ℝ) : 2 * max ((x+y)/2) 0 ≤ max x 0 + max y 0 := by
    rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), mul_zero, max_le_iff]
    constructor
    · linarith [le_max_left x 0, le_max_left y 0]
    · exact add_nonneg (le_max_right _ _) (le_max_right _ _)
  have hl := mul_le_mul_of_nonneg_left (half (1-u) (1-v)) ha
  have hr := mul_le_mul_of_nonneg_left (half (u-1) (v-1)) hb
  rw [show (1-u+(1-v))/2 = 1-(u+v)/2 by ring] at hl
  rw [show (u-1+(v-1))/2 = (u+v)/2-1 by ring] at hr
  unfold asymmAbsLoss
  linarith only [hl,hr]

/-- Average the realized action with the positive reference at the same count. -/
noncomputable def midpointAction (t : Ioi (0 : ℝ)) (z : Ici (0 : ℝ)) : Ioi (0 : ℝ) :=
  ⟨((z : ℝ) + t) / 2, by
    change 0 < ((z:ℝ)+(t:ℝ))/2
    exact half_pos (add_pos_of_nonneg_of_pos (show 0 ≤ (z:ℝ) from z.property) (show 0 < (t:ℝ) from t.property))⟩

noncomputable def midpointRule (A : ℕ → Ioi (0 : ℝ)) (K : NonnegativeCountRule) :
    PositiveCountRule := fun k ↦ (K k).map (midpointAction (A k))

noncomputable def referenceRule (A : ℕ → Ioi (0 : ℝ)) : PositiveCountRule :=
  fun k ↦ ⟨Measure.dirac (A k), inferInstance⟩

/-- The midpoint bound integrates over the actual randomized action and then over the count.
Both sides allow infinite risk. -/
theorem midpointRule_risk_le (j : ℕ) (A : ℕ → Ioi (0 : ℝ)) (K : NonnegativeCountRule)
    (p q : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * countRuleRisk j (midpointRule A K) p q a b ≤
      nonnegativeRuleRisk j K p q a b + countRuleRisk j (referenceRule A) p q a b := by
  let L := fun x : ℝ ↦ ENNReal.ofReal (asymmAbsLoss a b (x / p^q))
  have hL : Measurable L := by unfold L asymmAbsLoss; fun_prop
  have hmid (k : ℕ) : Measurable (midpointAction (A k)) := by
    apply Measurable.subtype_mk
    change Measurable (fun z : Ici (0:ℝ) ↦ ((z:ℝ)+(A k:ℝ))/2)
    fun_prop
  have hpoint (k : ℕ) (z : Ici (0 : ℝ)) :
      L (midpointAction (A k) z) + L (midpointAction (A k) z) ≤ L z + L (A k) := by
    have hn (x : ℝ) : 0 ≤ asymmAbsLoss a b x := by unfold asymmAbsLoss; positivity
    unfold L
    rw [← ENNReal.ofReal_add (hn _) (hn _), ← ENNReal.ofReal_add (hn _) (hn _), ← two_mul]
    apply ENNReal.ofReal_le_ofReal
    change 2 * asymmAbsLoss a b ((((z:ℝ)+(A k:ℝ))/2)/p^q) ≤ _
    rw [show (((z:ℝ)+(A k:ℝ))/2)/p^q = ((z:ℝ)/p^q+(A k:ℝ)/p^q)/2 by ring]
    exact asymmAbsLoss_midpoint ha hb _ _
  have hinner (k : ℕ) :
      2 * (∫⁻ z, L (z:ℝ) ∂(midpointRule A K k : Measure (Ioi (0:ℝ)))) ≤
        (∫⁻ z, L (z:ℝ) ∂(K k : Measure (Ici (0:ℝ)))) +
        ∫⁻ z, L (z:ℝ) ∂(referenceRule A k : Measure (Ioi (0:ℝ))) := by
    change 2 * (∫⁻ z, L (z:ℝ) ∂(K k : Measure (Ici (0:ℝ))).map (midpointAction (A k))) ≤
      _ + ∫⁻ z, L (z:ℝ) ∂Measure.dirac (A k)
    have hLpos : Measurable (fun z : Ioi (0:ℝ) ↦ L (z:ℝ)) := hL.comp measurable_subtype_coe
    have hLmid : Measurable (fun z : Ici (0:ℝ) ↦ L (midpointAction (A k) z)) := hLpos.comp (hmid k)
    have hLnonneg : Measurable (fun z : Ici (0:ℝ) ↦ L (z:ℝ)) := hL.comp measurable_subtype_coe
    rw [lintegral_map hLpos (hmid k), lintegral_dirac, two_mul, ← lintegral_add_left hLmid]
    calc
      _ ≤ ∫⁻ z, L (z:ℝ) + L (A k) ∂(K k : Measure (Ici (0:ℝ))) :=
        lintegral_mono (hpoint k)
      _ = _ := by rw [lintegral_add_left hLnonneg]; simp
  unfold countRuleRisk nonnegativeRuleRisk
  rw [← lintegral_const_mul _ (measurable_of_countable _),
    ← lintegral_add_left (measurable_of_countable _)]
  exact lintegral_mono hinner

/-- Allowing a zero action preserves Mendo's positive-action lower bound. -/
theorem nonnegative_lower_of_mendo {j : ℕ} {q a b m : ℝ}
    (hq : 0 < q) (hqr : q < (j : ℝ)+1) (hm : 0 < m) (ha : 0 < a) (hb : 0 < b)
    (hF : cdf (gammaMeasure ((j:ℝ)+1-q) 1) m = a/(a+b))
    (hM : MendoLimsupLower j q a b) (K : NonnegativeCountRule) :
    ENNReal.ofReal (a - (a+b)*cdf (gammaMeasure ((j:ℝ)+1) 1) m) ≤
      ⨆ p : Ioo (0 : ℝ) 1, nonnegativeRuleRisk j K p q a b := by
  let V := ENNReal.ofReal (a - (a+b)*cdf (gammaMeasure ((j:ℝ)+1) 1) m)
  let A : ℕ → Ioi (0:ℝ) := fun k ↦ ⟨m^q * V34A.gammaRatio ((j:ℝ)+k+1) q,
    mul_pos (Real.rpow_pos_of_pos hm _) (V34A.gammaRatio_pos hq
      (by linarith [Nat.cast_nonneg (α := ℝ) k]))⟩
  have hlow : V ≤ ⨆ p : Ioo (0:ℝ) 1, countRuleRisk j (midpointRule A K) p q a b :=
    positive_lower_of_mendo hq hqr hm ha hb hF hM _
  have href : (⨆ p : Ioo (0:ℝ) 1, countRuleRisk j (referenceRule A) p q a b) = V :=
    (positive_minimax_of_mendo hq hqr hm ha hb hF hM).2
  apply ENNReal.le_of_add_le_add_right (a := V) ENNReal.ofReal_ne_top
  rw [← two_mul]
  refine (mul_le_mul_right hlow 2).trans ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun p ↦ (midpointRule_risk_le j A K p q ha.le hb.le).trans ?_
  exact add_le_add (le_iSup (fun p : Ioo (0:ℝ) 1 ↦ nonnegativeRuleRisk j K p q a b) p)
    ((le_iSup (fun p : Ioo (0:ℝ) 1 ↦ countRuleRisk j (referenceRule A) p q a b) p).trans_eq href)

/-- Regard each positive output as a nonnegative output. -/
noncomputable def includePositiveRule (K : PositiveCountRule) : NonnegativeCountRule :=
  fun k ↦ (K k).map (fun z : Ioi (0:ℝ) ↦ (⟨(z:ℝ), (show 0 < (z:ℝ) from z.property).le⟩ : Ici (0:ℝ)))

theorem includePositiveRule_risk (j : ℕ) (K : PositiveCountRule) (p q a b : ℝ) :
    nonnegativeRuleRisk j (includePositiveRule K) p q a b = countRuleRisk j K p q a b := by
  apply lintegral_congr
  intro k
  have hf : Measurable (fun z : Ioi (0:ℝ) ↦ (⟨(z:ℝ), (show 0 < (z:ℝ) from z.property).le⟩ : Ici (0:ℝ))) :=
    measurable_subtype_coe.subtype_mk
  have hg : Measurable (fun z : Ici (0:ℝ) ↦ ENNReal.ofReal (asymmAbsLoss a b ((z:ℝ)/p^q))) := by
    unfold asymmAbsLoss
    fun_prop
  simp only [includePositiveRule, ProbabilityMeasure.toMeasure_map, lintegral_map hg hf]

/-- Exact conditional minimax value and its attainment on the closed nonnegative ray. -/
theorem nonnegative_minimax_of_mendo {j : ℕ} {q a b m : ℝ}
    (hq : 0 < q) (hqr : q < (j : ℝ)+1) (hm : 0 < m) (ha : 0 < a) (hb : 0 < b)
    (hF : cdf (gammaMeasure ((j:ℝ)+1-q) 1) m = a/(a+b))
    (hM : MendoLimsupLower j q a b) :
    let V := ENNReal.ofReal (a - (a+b)*cdf (gammaMeasure ((j:ℝ)+1) 1) m)
    let Kstar := includePositiveRule (gammaRatioRule hq hqr (Real.rpow_pos_of_pos hm q))
    (⨅ K : NonnegativeCountRule, ⨆ p : Ioo (0:ℝ) 1, nonnegativeRuleRisk j K p q a b) = V ∧
      (⨆ p : Ioo (0:ℝ) 1, nonnegativeRuleRisk j Kstar p q a b) = V := by
  intro V Kstar
  have hu : (⨆ p : Ioo (0:ℝ) 1, nonnegativeRuleRisk j Kstar p q a b) = V := by
    simp only [Kstar, includePositiveRule_risk]
    exact (positive_minimax_of_mendo hq hqr hm ha hb hF hM).2
  exact ⟨((iInf_le _ Kstar).trans_eq hu).antisymm
    (le_iInf (nonnegative_lower_of_mendo hq hqr hm ha hb hF hM)), hu⟩

/-- Nonnegative count rules supported on the closed unit interval at every count. -/
def ClosedUnitCountRule := {K : NonnegativeCountRule //
  ∀ k, ∀ᵐ z : Ici (0:ℝ) ∂(K k : Measure (Ici (0:ℝ))), (z:ℝ) ≤ 1}

/-- Clipping the optimal rule at one attains the conditional minimax value on the closed interval. -/
theorem closed_unit_minimax_of_mendo {j : ℕ} {q m a b : ℝ}
    (hq : 0 < q) (hqr : q < (j : ℝ)+1) (hm : 0 < m) (ha : 0 < a) (hb : 0 < b)
    (hF : cdf (gammaMeasure ((j : ℝ)+1-q) 1) m = a/(a+b)) (hM : MendoLimsupLower j q a b) :
    let V := ENNReal.ofReal (a-(a+b)*cdf (gammaMeasure ((j : ℝ)+1) 1) m)
    let Kstar := includePositiveRule (clippedRule hq hqr (Real.rpow_pos_of_pos hm q) zero_lt_one)
    (⨅ K : ClosedUnitCountRule, ⨆ p : Ioo (0:ℝ) 1, nonnegativeRuleRisk j K.val p q a b) = V ∧
      (⨆ p : Ioo (0:ℝ) 1, nonnegativeRuleRisk j Kstar p q a b) = V := by
  intro V Kstar
  have hval : (⨆ p : Ioo (0:ℝ) 1, nonnegativeRuleRisk j Kstar p q a b) = V := by
    simp only [Kstar, includePositiveRule_risk]
    exact (unit_minimax_of_mendo hq hqr hm ha hb hF hM).2
  have hmem (k : ℕ) : ∀ᵐ z : Ici (0:ℝ) ∂(Kstar k : Measure (Ici (0:ℝ))), (z:ℝ) ≤ 1 := by
    have hf : Measurable (fun z : Ioi (0:ℝ) ↦
        (⟨(z:ℝ), (show 0 < (z:ℝ) from z.property).le⟩ : Ici (0:ℝ))) := measurable_subtype_coe.subtype_mk
    change ∀ᵐ z : Ici (0:ℝ) ∂(Measure.dirac (⟨min (V34A.estimator j q (m^q) k) 1, _⟩ : Ioi (0:ℝ))).map
      (fun y : Ioi (0:ℝ) ↦ (⟨(y:ℝ), (show 0 < (y:ℝ) from y.property).le⟩ : Ici (0:ℝ))), (z:ℝ) ≤ 1
    rw [Measure.map_dirac' hf, ae_dirac_eq, Filter.eventually_pure]
    exact min_le_right _ _
  let K : ClosedUnitCountRule := ⟨Kstar, hmem⟩
  exact ⟨((iInf_le _ K).trans_eq hval).antisymm
    (le_iInf fun D ↦ nonnegative_lower_of_mendo hq hqr hm ha hb hF hM D.val), hval⟩

end Lemmarc.D001.V34B
