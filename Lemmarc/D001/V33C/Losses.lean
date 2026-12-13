import Lemmarc.D001.V32.RayRisk

open MeasureTheory Set

namespace Lemmarc.D001

/-- The excess over a threshold. -/
noncomputable def stopLoss (h x : ℝ) : ℝ := max (x - h) 0

theorem stopLoss_convexOn (h : ℝ) : ConvexOn ℝ (Ioi 0) (stopLoss h) := by
  exact ((convexOn_id (convex_Ioi (0 : ℝ))).add_const (-h)).sup
    (convexOn_const 0 (convex_Ioi 0))

theorem stopLoss_eq_zero_of_le {x h : ℝ} (hx : x ≤ h) : stopLoss h x = 0 :=
  max_eq_right (sub_nonpos.mpr hx)

theorem stopLoss_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ) (h : ℝ) :
    Integrable (stopLoss h ∘ f) μ := (hf.sub (integrable_const h)).pos_part

/-- For a positive threshold, the hinge is affine precisely while it vanishes on the interval. -/
theorem stopLoss_affine_Ioc_iff {h M : ℝ} (hh : 0 < h) :
    (∃ u v : ℝ, ∀ x ∈ Ioc 0 M, stopLoss h x = u*x+v) ↔ M ≤ h := by
  constructor
  · rintro ⟨u, v, huv⟩
    by_contra! hM
    have hhalf := huv (h/2) ⟨by positivity, by linarith⟩
    have hhinge := huv h ⟨hh, hM.le⟩
    have htop := huv M ⟨hh.trans hM, le_rfl⟩
    rw [stopLoss_eq_zero_of_le (by linarith)] at hhalf
    rw [stopLoss_eq_zero_of_le le_rfl] at hhinge
    have hup : u * h = 0 := by linarith
    have hu := (mul_eq_zero.mp hup).resolve_right hh.ne'
    rw [stopLoss, max_eq_left (sub_nonneg.mpr hM.le), hu, zero_mul, zero_add] at htop
    rw [hu, zero_mul, zero_add] at hhinge
    linarith
  · intro hM
    refine ⟨0, 0, fun x hx ↦ ?_⟩
    simp [stopLoss_eq_zero_of_le (hx.2.trans hM)]

/-- Asymmetric absolute loss at the unit target. -/
noncomputable def asymmAbsLoss (a b x : ℝ) : ℝ := a * max (1-x) 0 + b * max (x-1) 0

theorem asymmAbsLoss_eq_affine_add_stopLoss (a b x : ℝ) :
    asymmAbsLoss a b x = a*(1-x) + (a+b)*stopLoss 1 x := by
  unfold asymmAbsLoss stopLoss
  rcases le_total x 1 with hx | hx
  · rw [max_eq_left (sub_nonneg.mpr hx), max_eq_right (sub_nonpos.mpr hx)]
    ring
  · rw [max_eq_right (sub_nonpos.mpr hx), max_eq_left (sub_nonneg.mpr hx)]
    ring

theorem asymmAbsLoss_convexOn {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ConvexOn ℝ (Ioi 0) (asymmAbsLoss a b) := by
  have hleft : ConvexOn ℝ (Ioi (0 : ℝ)) (fun x : ℝ ↦ max (1-x) 0) := by
    have hneg := (concaveOn_id (𝕜 := ℝ) (convex_Ioi (0 : ℝ))).neg
    have h := (hneg.add_const 1).sup (convexOn_const 0 (convex_Ioi 0))
    change ConvexOn ℝ _ (fun x : ℝ ↦ max (-x+1) 0) at h
    simpa only [sub_eq_add_neg, add_comm] using h
  exact (hleft.smul ha).add ((stopLoss_convexOn 1).smul hb)

theorem asymmAbsLoss_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ) (a b : ℝ) :
    Integrable (asymmAbsLoss a b ∘ f) μ :=
  (((integrable_const 1).sub hf).pos_part.const_mul a).add
    ((stopLoss_integrable hf 1).const_mul b)

theorem asymmAbsLoss_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ) (a b : ℝ) :
    (∫ x, asymmAbsLoss a b (f x) ∂μ) =
      a*(1 - ∫ x, f x ∂μ) + (a+b)*(∫ x, stopLoss 1 (f x) ∂μ) := by
  simp_rw [asymmAbsLoss_eq_affine_add_stopLoss]
  have hl : Integrable (fun x ↦ a * (1 - f x)) μ := ((integrable_const 1).sub hf).const_mul a
  have hr : Integrable (fun x ↦ (a+b) * stopLoss 1 (f x)) μ :=
    (stopLoss_integrable hf 1).const_mul (a+b)
  rw [integral_add hl hr, integral_const_mul, integral_const_mul,
    integral_sub (integrable_const 1) hf, integral_const]
  simp

theorem asymmAbsLoss_affine_Ioc_iff {a b M : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∃ u v : ℝ, ∀ x ∈ Ioc 0 M, asymmAbsLoss a b x = u*x+v) ↔ M ≤ 1 := by
  constructor
  · rintro ⟨u, v, huv⟩
    apply (stopLoss_affine_Ioc_iff zero_lt_one).mp
    refine ⟨(u+a)/(a+b), (v-a)/(a+b), fun x hx ↦ ?_⟩
    have heq := huv x hx
    rw [asymmAbsLoss_eq_affine_add_stopLoss] at heq
    field_simp [ne_of_gt (add_pos ha hb)]
    linarith only [heq]
  · intro hM
    refine ⟨-a, a, fun x hx ↦ ?_⟩
    rw [asymmAbsLoss_eq_affine_add_stopLoss, stopLoss_eq_zero_of_le (hx.2.trans hM)]
    ring

end Lemmarc.D001
