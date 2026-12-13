import Lemmarc.D001.V34B.Bounds

open MeasureTheory Set
open Lemmarc.D001.V34A

namespace Lemmarc.D001.V34B

/-- Clip the observed action at a fixed threshold before normalization. -/
noncomputable def clippedRisk (j : ℕ) (p q c a b h : ℝ) : ℝ :=
  ∫ ω, asymmAbsLoss a b (min (V34A.stoppedPayoff j p q c ω) (h / p ^ q)) ∂bernoulliPathMeasure p

theorem clippedPayoff_eq {p q : ℝ} (hp : 0 < p) (j : ℕ) (c h : ℝ) (ω : ℕ → Bool) :
    min (V34A.stoppedPayoff j p q c ω) (h / p ^ q) =
      min (estimator j q c (stoppedFailures j ω)) h / p ^ q := by
  rw [V34A.stoppedPayoff_eq_count]
  apply min_div_div_right (Real.rpow_pos_of_pos hp q).le

theorem clippedEstimator_mem {j : ℕ} {q c h : ℝ} (hq : 0 < q) (hqr : q < (j : ℝ)+1)
    (hc : 0 < c) (hh : 0 < h) (hh1 : h < 1) (k : ℕ) :
    min (estimator j q c k) h ∈ Ioo 0 1 := by
  have hshape : q < (j : ℝ) + k + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  exact ⟨lt_min (mul_pos hc (gammaRatio_pos hq hshape)) hh, (min_le_right _ _).trans_lt hh1⟩

private theorem loss_clip_above {a b x u : ℝ} (hb : 0 ≤ b) (hu : 1 ≤ u) :
    asymmAbsLoss a b (min x u) ≤ asymmAbsLoss a b x := by
  rcases le_total x u with h | h
  · simp [min_eq_left h]
  rw [min_eq_right h]
  have hx := hu.trans h
  simp only [asymmAbsLoss, max_eq_right (sub_nonpos.mpr hu), max_eq_right (sub_nonpos.mpr hx),
    max_eq_left (sub_nonneg.mpr hu), max_eq_left (sub_nonneg.mpr hx), mul_zero, zero_add]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right h _) hb

private theorem loss_clip_slack {a b x t h : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : 0 < t) (ht1 : t ≤ 1) (hh : h ≤ 1) :
    asymmAbsLoss a b (min x (h/t)) ≤ asymmAbsLoss a b x + max a b * (1-h)/t := by
  have hcost : 0 ≤ max a b * (1-h)/t :=
    div_nonneg (mul_nonneg (ha.trans (le_max_left _ _)) (sub_nonneg.mpr hh)) ht.le
  rcases le_total 1 (h/t) with hu | hu
  · exact (loss_clip_above hb hu).trans (le_add_of_nonneg_right hcost)
  rcases le_total x (h/t) with hx | hx
  · rw [min_eq_left hx]
    exact le_add_of_nonneg_right hcost
  rw [min_eq_right hx, asymmAbsLoss, max_eq_left (sub_nonneg.mpr hu),
    max_eq_right (sub_nonpos.mpr hu), mul_zero, add_zero]
  have hraw : 0 ≤ asymmAbsLoss a b x := by unfold asymmAbsLoss; positivity
  apply le_add_of_nonneg_left hraw |>.trans' _
  rw [le_div_iff₀ ht]
  calc
    a * (1-h/t) * t = a * (t-h) := by field_simp
    _ ≤ a * (1-h) := mul_le_mul_of_nonneg_left (sub_le_sub_right ht1 _) ha
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr hh)

private theorem clipped_integrable {j : ℕ} {p q c : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hq : 0 < q) (hqr : q < (j : ℝ)+1) (hc : 0 < c) (a b h : ℝ) :
    Integrable (fun ω ↦ asymmAbsLoss a b (min (V34A.stoppedPayoff j p q c ω) (h/p^q)))
      (bernoulliPathMeasure p) :=
  asymmAbsLoss_integrable ((V34A.stoppedPayoff_moments hp hp1 hq hqr hc).2.1.inf
    (integrable_const (h/p^q))) a b

theorem clippedRisk_le_of_target_le {j : ℕ} {p q c a b h : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hq : 0 < q) (hqr : q < (j : ℝ)+1) (hc : 0 < c) (hb : 0 ≤ b) (hh : p ^ q ≤ h) :
    clippedRisk j p q c a b h ≤ asymmetricRisk j p q c a b := by
  apply integral_mono (clipped_integrable hp hp1 hq hqr hc a b h)
    (asymmAbsLoss_integrable (V34A.stoppedPayoff_moments hp hp1 hq hqr hc).2.1 a b)
  exact fun _ ↦ loss_clip_above hb ((one_le_div (Real.rpow_pos_of_pos hp q)).2 hh)

theorem clippedRisk_le_slack {j : ℕ} {p q c a b h : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hq : 0 < q) (hqr : q < (j : ℝ)+1) (hc : 0 < c) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hh : h ≤ 1) : clippedRisk j p q c a b h ≤
      asymmetricRisk j p q c a b + max a b * (1-h)/p^q := by
  have hi := asymmAbsLoss_integrable (V34A.stoppedPayoff_moments hp hp1 hq hqr hc).2.1 a b
  have hmono : clippedRisk j p q c a b h ≤ ∫ ω, ((asymmAbsLoss a b ∘ V34A.stoppedPayoff j p q c) ω + max a b * (1-h)/p^q) ∂bernoulliPathMeasure p := by
    apply integral_mono (clipped_integrable hp hp1 hq hqr hc a b h) (hi.add (integrable_const _))
    exact fun _ ↦ loss_clip_slack ha hb (Real.rpow_pos_of_pos hp _)
      (Real.rpow_le_one hp.le hp1.le hq.le) hh
  rw [integral_add hi (integrable_const (max a b * (1-h)/p^q))] at hmono
  simpa only [V34A.asymmetricRisk, Function.comp_apply, integral_const, probReal_univ, one_smul] using hmono

/-- A fixed cutoff strictly below one works simultaneously for the whole experiment. -/
theorem exists_open_cutoff {j : ℕ} {q c a b p₀ : ℝ} (hp₀ : 0 < p₀) (hp₀1 : p₀ < 1)
    (hq : 0 < q) (hqr : q < (j : ℝ)+1) (hc : 0 < c) (ha : 0 < a) (hb : 0 < b) :
    ∃ h ∈ Ioo (p₀ ^ q) 1, ∀ p ∈ Ioo (0 : ℝ) 1,
      clippedRisk j p q c a b h < gammaRisk j q c a b := by
  let t := p₀ ^ q
  let d := gammaRisk j q c a b - asymmetricRisk j p₀ q c a b
  let C := max a b
  have ht : 0 < t := Real.rpow_pos_of_pos hp₀ _
  have ht1 : t < 1 := Real.rpow_lt_one hp₀.le hp₀1 hq
  have hd : 0 < d := sub_pos.mpr ((family_risk_bounds hq hqr hc ha hb).1 p₀ ⟨hp₀, hp₀1⟩)
  have hC : 0 < C := ha.trans_le (le_max_left _ _)
  have hleft : max t (1-d*t/C) < 1 := max_lt ht1 (by linarith [div_pos (mul_pos hd ht) hC])
  obtain ⟨h, hlo, hh⟩ := exists_between hleft
  have hth : t < h := (le_max_left _ _).trans_lt hlo
  have hdC : (1-h)*C < d*t := (lt_div_iff₀ hC).1
    (by linarith [(le_max_right t (1-d*t/C)).trans_lt hlo])
  refine ⟨h, ⟨hth,hh⟩, fun p hp ↦ ?_⟩
  rcases le_or_gt p p₀ with hsmall | hlarge
  · exact (clippedRisk_le_of_target_le hp.1 hp.2 hq hqr hc hb.le
      ((Real.rpow_le_rpow hp.1.le hsmall hq.le).trans hth.le)).trans_lt
        ((family_risk_bounds hq hqr hc ha hb).1 p hp)
  · have hle := (stopped_asymmetric_comparison hp₀ hlarge hp.2 hq hqr hc ha hb).1
    have htp : t ≤ p^q := Real.rpow_le_rpow hp₀.le hlarge.le hq.le
    have hcost : C*(1-h)/p^q < d := (div_lt_iff₀ (Real.rpow_pos_of_pos hp.1 q)).2
      (by rw [mul_comm C]; exact hdC.trans_le (mul_le_mul_of_nonneg_left htp hd.le))
    have hbound := clippedRisk_le_slack hp.1 hp.2 hq hqr hc ha.le hb.le hh.le
    dsimp [C,d] at hcost
    linarith

end Lemmarc.D001.V34B
