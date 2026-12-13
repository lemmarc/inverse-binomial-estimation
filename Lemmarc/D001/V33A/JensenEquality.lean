import Lemmarc.D001.V32.RayRisk

open MeasureTheory Set

namespace Lemmarc.D001

/-- For a positive integrable payoff that charges every nonempty open subset of the
positive ray, equality in Jensen's inequality forces the loss to be affine on the ray. -/
theorem ray_jensen_eq_iff_affine {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {L : ℝ → ℝ} (hL : ConvexOn ℝ (Ioi 0) L) {f : Ω → ℝ}
    (hpos : ∀ᵐ x ∂μ, f x ∈ Ioi (0 : ℝ)) (hf : Integrable f μ)
    (hm : (∫ x, f x ∂μ) ∈ Ioi (0 : ℝ)) (hLf : Integrable (L ∘ f) μ)
    (hall : ∀ {U : Set ℝ}, IsOpen U → U.Nonempty → U ⊆ Ioi 0 → 0 < μ (f ⁻¹' U)) :
    (L (∫ x, f x ∂μ) = ∫ x, L (f x) ∂μ) ↔
      ∃ a b : ℝ, ∀ x ∈ Ioi (0 : ℝ), L x = a * x + b := by
  constructor
  · intro heq
    let m := ∫ x, f x ∂μ
    obtain ⟨a, ha⟩ := V31.ray_supporting_line hL hm
    let b := L m - a * m
    have hminor (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) : a * x + b ≤ L x := by
      calc
        a * x + b = L m + a * (x - m) := by
          dsimp [b]
          ring
        _ ≤ L x := ha x hx
    have haff : Integrable (fun x ↦ a * f x + b) μ :=
      (hf.const_mul a).add (integrable_const b)
    have hmean : (∫ x, a * f x + b ∂μ) = L m := by
      rw [integral_affine hf]
      change a * m + (L m - a * m) = L m
      ring
    have heq_ae : (fun x ↦ a * f x + b) =ᵐ[μ] L ∘ f :=
      (integral_eq_iff_of_ae_le haff hLf (hpos.mono fun x hx ↦ hminor (f x) hx)).mp
        (hmean.trans heq)
    refine ⟨a, b, fun x hx ↦ ?_⟩
    by_contra hn
    let gap (y : ℝ) := L y - (a * y + b)
    let U : Set ℝ := Ioi 0 ∩ gap ⁻¹' Ioi 0
    have hgap : ContinuousOn gap (Ioi 0) :=
      (hL.continuousOn isOpen_Ioi).sub
        ((continuous_const.mul continuous_id).add continuous_const).continuousOn
    have hxU : x ∈ U := ⟨hx, sub_pos.mpr (lt_of_le_of_ne (hminor x hx) (Ne.symm hn))⟩
    have hUpos := hall (hgap.isOpen_inter_preimage isOpen_Ioi isOpen_Ioi)
      ⟨x, hxU⟩ inter_subset_left
    have hUnull : μ (f ⁻¹' U) = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp heq_ae)
      intro y hy hyEq
      change a * f y + b = L (f y) at hyEq
      have hyGap : 0 < L (f y) - (a * f y + b) := hy.2
      exact (ne_of_gt (sub_pos.mp hyGap)) hyEq.symm
    exact (ne_of_gt hUpos) hUnull
  · rintro ⟨a, b, hab⟩
    rw [hab _ hm, ← integral_affine hf]
    exact integral_congr_ae (hpos.mono fun x hx ↦ (hab (f x) hx).symm)

end Lemmarc.D001
