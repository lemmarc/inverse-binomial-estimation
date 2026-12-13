import Lemmarc.D001.V31.RayJensen
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Data.EReal.Operations

open MeasureTheory Set
open scoped ENNReal

namespace Lemmarc.D001

/-- The values assigned to a ray-convex loss off the ray do not affect its almost-everywhere
measurability under a positive random variable. -/
theorem rayLoss_aestronglyMeasurable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {L : ℝ → ℝ} {f : Ω → ℝ} (hL : ConvexOn ℝ (Ioi 0) L)
    (hpos : ∀ᵐ x ∂μ, f x ∈ Ioi (0 : ℝ)) (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (L ∘ f) μ := by
  classical
  let representative : ℝ → ℝ := (Ioi (0 : ℝ)).piecewise L (fun _ ↦ 0)
  have hmeas : Measurable representative :=
    (hL.continuousOn isOpen_Ioi).measurable_piecewise continuous_const.continuousOn measurableSet_Ioi
  refine (hmeas.comp_aemeasurable hf.aemeasurable).aestronglyMeasurable.congr ?_
  filter_upwards [hpos] with x hx
  change representative (f x) = L (f x)
  exact piecewise_eq_of_mem _ L (fun _ ↦ 0) hx

theorem rayLoss_exists_affine_minorant {L : ℝ → ℝ} (hL : ConvexOn ℝ (Ioi 0) L) :
    ∃ a b : ℝ, ∀ x ∈ Ioi (0 : ℝ), a * x + b ≤ L x := by
  obtain ⟨a, ha⟩ := _root_.Lemmarc.D001.V31.ray_supporting_line hL
    (show (1 : ℝ) ∈ Ioi 0 from mem_Ioi.mpr zero_lt_one)
  refine ⟨a, L 1 - a, fun x hx ↦ ?_⟩
  calc
    _ = L 1 + a * (x - 1) := by ring
    _ ≤ L x := ha x hx

private theorem integrable_negativePart_of_minorant {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {F A : Ω → ℝ} (hF : AEStronglyMeasurable F μ)
    (hA : Integrable A μ) (hminor : A ≤ᵐ[μ] F) :
    Integrable (fun x ↦ max (-(F x)) 0) μ := by
  exact hA.neg_part.mono_nonneg (by fun_prop)
    (Filter.Eventually.of_forall fun _ ↦ le_max_right _ _)
    (hminor.mono fun _ hx ↦ max_le_max (neg_le_neg hx) le_rfl)

theorem integral_affine {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ) (a b : ℝ) :
    (∫ x, a * f x + b ∂μ) = a * (∫ x, f x ∂μ) + b := by
  rw [integral_add (hf.const_mul a) (integrable_const b), integral_const_mul]
  simp

/-- Equal first moments allow the finite affine terms to be restored after a comparison
of nonnegative gaps. The right loss can have infinite positive risk. -/
theorem rayLoss_comparison {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : Ω → ℝ} {g : Ω' → ℝ} {L : ℝ → ℝ} (hL : ConvexOn ℝ (Ioi 0) L)
    (hfpos : ∀ᵐ x ∂μ, f x ∈ Ioi (0 : ℝ)) (hgpos : ∀ᵐ y ∂ν, g y ∈ Ioi (0 : ℝ))
    (hf : Integrable f μ) (hg : Integrable g ν)
    (hmean : (∫ x, f x ∂μ) = ∫ y, g y ∂ν)
    (hgap : ∀ a b : ℝ, (∀ x ∈ Ioi (0 : ℝ), a * x + b ≤ L x) →
      (∫⁻ x, ENNReal.ofReal (L (f x) - (a * f x + b)) ∂μ) ≤
        ∫⁻ y, ENNReal.ofReal (L (g y) - (a * g y + b)) ∂ν) :
    (∃ a b : ℝ, ∀ x ∈ Ioi (0 : ℝ), a * x + b ≤ L x) ∧
      Integrable (fun x ↦ max (-(L (f x))) 0) μ ∧
      Integrable (fun y ↦ max (-(L (g y))) 0) ν ∧
      (Integrable (L ∘ g) ν →
        Integrable (L ∘ f) μ ∧ (∫ x, L (f x) ∂μ) ≤ ∫ y, L (g y) ∂ν) := by
  obtain ⟨a, b, hab⟩ := rayLoss_exists_affine_minorant hL
  have hLf := rayLoss_aestronglyMeasurable hL hfpos hf.aestronglyMeasurable
  have hLg := rayLoss_aestronglyMeasurable hL hgpos hg.aestronglyMeasurable
  let af (x : Ω) := a * f x + b
  let ag (y : Ω') := a * g y + b
  have hafi : Integrable af μ := (hf.const_mul a).add (integrable_const b)
  have hagi : Integrable ag ν := (hg.const_mul a).add (integrable_const b)
  have hfm : af ≤ᵐ[μ] L ∘ f := hfpos.mono fun x hx ↦ hab (f x) hx
  have hgm : ag ≤ᵐ[ν] L ∘ g := hgpos.mono fun y hy ↦ hab (g y) hy
  refine ⟨⟨a, b, hab⟩, integrable_negativePart_of_minorant hLf hafi hfm,
    integrable_negativePart_of_minorant hLg hagi hgm, ?_⟩
  intro hright
  let rf (x : Ω) := L (f x) - af x
  let rg (y : Ω') := L (g y) - ag y
  have hrfn : 0 ≤ᵐ[μ] rf := hfm.mono fun _ hx ↦ sub_nonneg.mpr hx
  have hrgn : 0 ≤ᵐ[ν] rg := hgm.mono fun _ hy ↦ sub_nonneg.mpr hy
  have hrgi : Integrable rg ν := hright.sub hagi
  have hrightTop : (∫⁻ y, ENNReal.ofReal (rg y) ∂ν) ≠ ∞ :=
    (lintegral_ofReal_ne_top_iff_integrable hrgi.aestronglyMeasurable hrgn).mpr hrgi
  have hle : (∫⁻ x, ENNReal.ofReal (rf x) ∂μ) ≤ ∫⁻ y, ENNReal.ofReal (rg y) ∂ν :=
    hgap a b hab
  have hrfi : Integrable rf μ :=
    (lintegral_ofReal_ne_top_iff_integrable (hLf.sub hafi.aestronglyMeasurable) hrfn).mp
      ((lt_of_le_of_lt hle (lt_top_iff_ne_top.mpr hrightTop)).ne)
  have hleft : Integrable (L ∘ f) μ := by
    simpa [rf, Pi.add_def, Function.comp_def] using hrfi.add hafi
  have hleReal : (∫ x, rf x ∂μ) ≤ ∫ y, rg y ∂ν := by
    rw [integral_eq_lintegral_of_nonneg_ae hrfn hrfi.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae hrgn hrgi.aestronglyMeasurable]
    exact ENNReal.toReal_mono hrightTop hle
  have haff : (∫ x, af x ∂μ) = ∫ y, ag y ∂ν := by
    simp only [af, ag, integral_affine hf, integral_affine hg, hmean]
  change (∫ x, (L ∘ f) x - af x ∂μ) ≤ ∫ y, (L ∘ g) y - ag y ∂ν at hleReal
  rw [integral_sub hleft hafi, integral_sub hright hagi, haff] at hleReal
  exact ⟨hleft, (sub_le_sub_iff_right _).mp hleReal⟩

/-- The signed extended expectation, used below only for losses with integrable negative part. -/
noncomputable def extendedRisk {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : Ω → ℝ) : EReal :=
  ((∫⁻ x, ENNReal.ofReal (F x) ∂μ) : EReal) -
    ((∫⁻ x, ENNReal.ofReal (-F x) ∂μ) : EReal)

private theorem lintegral_ofReal_ne_top_iff_integrable_positivePart
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F : Ω → ℝ}
    (hF : AEStronglyMeasurable F μ) :
    (∫⁻ x, ENNReal.ofReal (F x) ∂μ) ≠ ∞ ↔
      Integrable (fun x ↦ max (F x) 0) μ := by
  have heq : ∀ x, ENNReal.ofReal (F x) = ENNReal.ofReal (max (F x) 0) := by
    intro x
    rcases le_or_gt 0 (F x) with hx | hx
    · rw [max_eq_left hx]
    · rw [max_eq_right hx.le, ENNReal.ofReal_eq_zero.mpr hx.le, ENNReal.ofReal_zero]
  simp only [heq]
  exact lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
    (Filter.Eventually.of_forall fun _ ↦ le_max_right _ _)

/-- For an integrable loss, its extended and ordinary expectations coincide. -/
theorem extendedRisk_eq_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Ω → ℝ} (hF : Integrable F μ) : extendedRisk μ F = (∫ x, F x ∂μ : ℝ) := by
  have hp := (lintegral_ofReal_ne_top_iff_integrable_positivePart
    hF.aestronglyMeasurable).mpr hF.pos_part
  have hn := (lintegral_ofReal_ne_top_iff_integrable_positivePart
    hF.neg.aestronglyMeasurable).mpr hF.neg_part
  change (∫⁻ x, ENNReal.ofReal (-F x) ∂μ) ≠ ∞ at hn
  rw [extendedRisk, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hF, EReal.coe_sub,
    EReal.coe_ennreal_toReal hp, EReal.coe_ennreal_toReal hn]

/-- Subtracting any integrable minorant leaves a nonnegative gap whose extended integral,
plus the minorant's finite integral, recovers the signed extended expectation. -/
theorem extendedRisk_eq_gap_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F A : Ω → ℝ} (hF : AEStronglyMeasurable F μ) (hA : Integrable A μ)
    (hminor : A ≤ᵐ[μ] F) :
    extendedRisk μ F =
      ((∫⁻ x, ENNReal.ofReal (F x - A x) ∂μ) : EReal) + (∫ x, A x ∂μ : ℝ) := by
  let gap (x : Ω) := F x - A x
  have hgm : AEStronglyMeasurable gap μ := hF.sub hA.aestronglyMeasurable
  have hgn : 0 ≤ᵐ[μ] gap := hminor.mono fun _ hx ↦ sub_nonneg.mpr hx
  have hgap := lintegral_ofReal_ne_top_iff_integrable hgm hgn
  change _ = ((∫⁻ x, ENNReal.ofReal (gap x) ∂μ) : EReal) + (∫ x, A x ∂μ : ℝ)
  have hsplit : gap + A = F := by
    ext x
    simp [gap]
  by_cases hgi : Integrable gap μ
  · have hFi : Integrable F μ := hsplit ▸ hgi.add hA
    rw [extendedRisk_eq_integral hFi, ← EReal.coe_ennreal_toReal (hgap.mpr hgi),
      ← integral_eq_lintegral_of_nonneg_ae hgn hgm, ← EReal.coe_add,
      ← integral_add hgi hA]
    change _ = (((∫ x, (gap + A) x ∂μ) : ℝ) : EReal)
    rw [hsplit]
  · have hni := integrable_negativePart_of_minorant hF hA hminor
    have hn := (lintegral_ofReal_ne_top_iff_integrable_positivePart hF.neg).mpr hni
    have hpi : ¬ Integrable (fun x ↦ max (F x) 0) μ := by
      intro hpi
      have hFi : Integrable F μ := by
        convert hpi.sub hni using 1
        ext x
        change F x = max (F x) 0 - max (-F x) 0
        rcases le_or_gt 0 (F x) with hx | hx
        · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
        · rw [max_eq_right hx.le, max_eq_left (neg_nonneg.mpr hx.le), zero_sub, neg_neg]
      exact hgi (hFi.sub hA)
    have hp : (∫⁻ x, ENNReal.ofReal (F x) ∂μ) = ∞ :=
      not_ne_iff.mp (mt (lintegral_ofReal_ne_top_iff_integrable_positivePart hF).mp hpi)
    rw [extendedRisk, hp, EReal.coe_ennreal_top, EReal.top_sub,
      not_ne_iff.mp (mt hgap.mp hgi), EReal.coe_ennreal_top, EReal.top_add_coe]
    exact fun h ↦ hn (EReal.coe_ennreal_eq_top_iff.mp h)

/-- When first moments agree, comparison of the signed expectations is equivalent to
comparison after subtracting any common affine minorant. -/
theorem affineGap_le_iff_extendedRisk_le {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : Ω → ℝ} {g : Ω' → ℝ} {L : ℝ → ℝ} (hL : ConvexOn ℝ (Ioi 0) L)
    (hfpos : ∀ᵐ x ∂μ, f x ∈ Ioi (0 : ℝ)) (hgpos : ∀ᵐ y ∂ν, g y ∈ Ioi (0 : ℝ))
    (hf : Integrable f μ) (hg : Integrable g ν)
    (hmean : (∫ x, f x ∂μ) = ∫ y, g y ∂ν)
    (a b : ℝ) (hab : ∀ x ∈ Ioi (0 : ℝ), a * x + b ≤ L x) :
    (∫⁻ x, ENNReal.ofReal (L (f x) - (a * f x + b)) ∂μ) ≤
      (∫⁻ y, ENNReal.ofReal (L (g y) - (a * g y + b)) ∂ν) ↔
    extendedRisk μ (L ∘ f) ≤ extendedRisk ν (L ∘ g) := by
  have hLf := rayLoss_aestronglyMeasurable hL hfpos hf.aestronglyMeasurable
  have hLg := rayLoss_aestronglyMeasurable hL hgpos hg.aestronglyMeasurable
  rw [extendedRisk_eq_gap_add hLf ((hf.const_mul a).add (integrable_const b))
    (hfpos.mono fun x hx ↦ hab (f x) hx),
    extendedRisk_eq_gap_add hLg ((hg.const_mul a).add (integrable_const b))
    (hgpos.mono fun y hy ↦ hab (g y) hy)]
  simp only [Function.comp_apply, Pi.add_apply]
  rw [integral_affine hf, integral_affine hg, hmean,
    (EReal.addLECancellable_coe _).add_le_add_iff_right]
  exact EReal.coe_ennreal_le_coe_ennreal_iff.symm

end Lemmarc.D001
