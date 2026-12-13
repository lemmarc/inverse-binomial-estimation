import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.Integral

open MeasureTheory Set
open scoped ENNReal

namespace Lemmarc.D001.V31

theorem ray_supporting_line {L : ℝ → ℝ} (hL : ConvexOn ℝ (Ioi 0) L)
    {m : ℝ} (hm : m ∈ Ioi 0) :
    ∃ a : ℝ, ∀ x ∈ Ioi (0 : ℝ), L m + a * (x - m) ≤ L x := by
  let leftSlopes : Set ℝ := (fun x ↦ (L m - L x) / (m - x)) '' Ioo 0 m
  have hnonempty : leftSlopes.Nonempty :=
    (nonempty_Ioo.mpr hm).image _
  have hbound : BddAbove leftSlopes := by
    refine ⟨(L (m + 1) - L m) / (m + 1 - m), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hL.slope_mono_adjacent hx.1 (by simpa only [mem_Ioi] using add_pos hm zero_lt_one)
      hx.2 (lt_add_of_pos_right m zero_lt_one)
  refine ⟨sSup leftSlopes, ?_⟩
  intro x hx
  rcases lt_trichotomy x m with hxm | rfl | hmx
  · have hs := le_csSup hbound (show (L m - L x) / (m - x) ∈ leftSlopes from ⟨x, ⟨hx, hxm⟩, rfl⟩)
    rw [div_le_iff₀ (sub_pos.mpr hxm)] at hs
    linarith only [hs, show sSup leftSlopes * (x - m) = -(sSup leftSlopes * (m - x)) by ring]
  · simp
  · have hs : sSup leftSlopes ≤ (L x - L m) / (x - m) := by
      apply csSup_le hnonempty
      rintro _ ⟨y, hy, rfl⟩
      exact hL.slope_mono_adjacent hy.1 hx hy.2 hmx
    rw [le_div_iff₀ (sub_pos.mpr hmx)] at hs
    linarith

theorem ray_jensen_of_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {L : ℝ → ℝ} (hL : ConvexOn ℝ (Ioi 0) L) {f : Ω → ℝ}
    (hpos : ∀ᵐ x ∂μ, f x ∈ Ioi (0 : ℝ)) (hf : Integrable f μ)
    (hm : (∫ x, f x ∂μ) ∈ Ioi (0 : ℝ)) (hLf : Integrable (L ∘ f) μ) :
    L (∫ x, f x ∂μ) ≤ ∫ x, L (f x) ∂μ := by
  let m := ∫ x, f x ∂μ
  obtain ⟨a, ha⟩ := ray_supporting_line hL hm
  have hdiff : Integrable (fun x ↦ f x - m) μ := hf.sub (integrable_const m)
  have haff : Integrable (fun x ↦ L m + a * (f x - m)) μ :=
    (integrable_const (L m)).add (hdiff.const_mul a)
  have hle := integral_mono_ae haff hLf (hpos.mono fun x hx ↦ ha (f x) hx)
  have hmean : (∫ x, L m + a * (f x - m) ∂μ) = L m := by
    rw [integral_add (integrable_const _) (hdiff.const_mul a), integral_const_mul,
      integral_sub hf (integrable_const m)]
    simp [m]
  rwa [hmean] at hle

/-- Jensen applied to the loss after subtracting any affine minorant on the ray. -/
theorem ray_jensen_extended {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {L : ℝ → ℝ} (hL : ConvexOn ℝ (Ioi 0) L) {f : Ω → ℝ}
    (hpos : ∀ᵐ x ∂μ, f x ∈ Ioi (0 : ℝ)) (hf : Integrable f μ)
    (hm : (∫ x, f x ∂μ) ∈ Ioi (0 : ℝ)) (hLm : AEStronglyMeasurable (L ∘ f) μ)
    (a b : ℝ) (hminor : ∀ x ∈ Ioi (0 : ℝ), a * x + b ≤ L x) :
    ENNReal.ofReal (L (∫ x, f x ∂μ) - (a * (∫ x, f x ∂μ) + b)) ≤
      ∫⁻ x, ENNReal.ofReal (L (f x) - (a * f x + b)) ∂μ := by
  let gap (x : Ω) := L (f x) - (a * f x + b)
  change _ ≤ ∫⁻ x, ENNReal.ofReal (gap x) ∂μ
  by_cases htop : (∫⁻ x, ENNReal.ofReal (gap x) ∂μ) = ∞
  · simp [htop]
  have haff : Integrable (fun x ↦ a * f x + b) μ :=
    (hf.const_mul a).add (integrable_const b)
  have hgapm : AEStronglyMeasurable gap μ := hLm.sub haff.aestronglyMeasurable
  have hgap0 : 0 ≤ᵐ[μ] gap := hpos.mono fun x hx ↦ sub_nonneg.mpr (hminor (f x) hx)
  have hgapi := (lintegral_ofReal_ne_top_iff_integrable hgapm hgap0).mp htop
  have hLi : Integrable (L ∘ f) μ := by
    rw [show L ∘ f = gap + (fun x ↦ a * f x + b) by
      ext x
      simp [gap]]
    exact hgapi.add haff
  have hJ := ray_jensen_of_integrable hL hpos hf hm hLi
  have hgmean : (∫ x, gap x ∂μ) =
      (∫ x, L (f x) ∂μ) - (a * (∫ x, f x ∂μ) + b) := by
    rw [show gap = (fun x ↦ (L ∘ f) x - (a * f x + b)) from rfl,
      integral_sub hLi haff, integral_add (hf.const_mul a) (integrable_const b),
      integral_const_mul, integral_const]
    simp
  calc
    _ ≤ ENNReal.ofReal (∫ x, gap x ∂μ) := by
      rw [hgmean]
      exact ENNReal.ofReal_le_ofReal (sub_le_sub_right hJ _)
    _ = _ := by
      rw [integral_eq_lintegral_of_nonneg_ae hgap0 hgapm, ENNReal.ofReal_toReal htop]

#check ray_jensen_extended
#print axioms ray_jensen_extended
#check ray_supporting_line
#check ray_jensen_of_integrable
#print axioms ray_supporting_line
#print axioms ray_jensen_of_integrable

end Lemmarc.D001.V31
