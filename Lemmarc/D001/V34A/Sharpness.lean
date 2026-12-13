import Lemmarc.D001.V34A.Chain
import Lemmarc.D001.V34A.Distribution

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
open Lemmarc.D001.V31

namespace Lemmarc.D001.V34A

private theorem eventually_valid : ∀ᶠ p : ℝ in 𝓝[>] 0, p ∈ Ioo (0 : ℝ) 1 :=
  (show ∀ᶠ p : ℝ in 𝓝[>] 0, 0 < p from self_mem_nhdsWithin).and
    ((eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds)

private theorem risk_eq_gap_shift {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {X : Ω → ℝ} {m : ℝ} (hX : Integrable X ν)
    (hpos : ∀ᵐ ω ∂ν, X ω ∈ Ioi (0 : ℝ)) (hm : (∫ ω, X ω ∂ν) = m)
    {L : ℝ → ℝ} (hL : ConvexOn ℝ (Ioi 0) L) {a b : ℝ}
    (hab : ∀ x ∈ Ioi (0 : ℝ), a * x + b ≤ L x) :
    extendedRisk ν (L ∘ X) =
      ((∫⁻ ω, ENNReal.ofReal (L (X ω) - (a * X ω + b)) ∂ν) : EReal) +
        ((a * m + b : ℝ) : EReal) := by
  have hi : Integrable (fun ω ↦ a * X ω + b) ν := (hX.const_mul a).add (integrable_const b)
  rw [extendedRisk_eq_gap_add (rayLoss_aestronglyMeasurable hL hpos hX.aestronglyMeasurable)
    hi (hpos.mono fun ω hω ↦ hab (X ω) hω), integral_affine hX, hm]
  rfl

/-- Signed extended risks converge even when the Gamma comparison has infinite positive risk. -/
theorem stopped_extendedRisk_tendsto {j : ℕ} {q c : ℝ} (hq : 0 < q)
    (hqr : q < (j : ℝ) + 1) (hc : 0 < c) {L : ℝ → ℝ} (hL : ConvexOn ℝ (Ioi 0) L) :
    Tendsto (fun p ↦ extendedRisk (bernoulliPathMeasure p) (L ∘ stoppedPayoff j p q c))
      (𝓝[>] (0 : ℝ))
      (𝓝 (extendedRisk (gammaMeasure ((j : ℝ)+1) 1) (L ∘ gammaPayoff q c))) := by
  let ν := gammaMeasure ((j : ℝ)+1) 1
  let := isProbabilityMeasure_gammaMeasure (a := (j : ℝ)+1) (r := 1) (by positivity) zero_lt_one
  obtain ⟨a, b, hab⟩ := rayLoss_exists_affine_minorant hL
  let H (x : ℝ) := ENNReal.ofReal (L x - (a*x+b))
  let U (p : ℝ) := ∫⁻ k, H (countPayoff j p q c k) ∂countMeasure j p
  let V := ∫⁻ g, H (gammaPayoff q c g) ∂ν
  have hH : ContinuousOn H (Ioi 0) :=
    ENNReal.continuous_ofReal.comp_continuousOn ((hL.continuousOn isOpen_Ioi).sub
      ((continuousOn_const.mul continuousOn_id).add continuousOn_const))
  have hlim : Tendsto U (𝓝[>] (0 : ℝ)) (𝓝 V) := by
    apply tendsto_of_le_liminf_of_limsup_le (gamma_lintegral_le_liminf hq hqr hc hH)
    apply limsup_le_of_le (by isBoundedDefault)
    filter_upwards [eventually_valid] with p hp
    exact countGamma_gap_le hp.1 hp.2 hq hqr hc hL a b hab
  let C := a * mean j q c + b
  have hcoe : Tendsto (fun p ↦ (U p : EReal)) (𝓝[>] (0 : ℝ)) (𝓝 (V : EReal)) :=
    continuous_coe_ennreal_ereal.continuousAt.tendsto.comp hlim
  have hshift : Tendsto (fun p ↦ (U p : EReal) + (C : EReal)) (𝓝[>] (0 : ℝ))
      (𝓝 ((V : EReal) + (C : EReal))) :=
    (EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot C)) (Or.inr (EReal.coe_ne_top C))).tendsto.comp
      (hcoe.prodMk_nhds tendsto_const_nhds)
  obtain ⟨hi, hm⟩ := gammaPayoff_mean hq hqr c
  rw [risk_eq_gap_shift hi (gammaPayoff_ae_pos _ _ q hc) hm hL hab]
  apply hshift.congr'
  filter_upwards [eventually_valid] with p hp
  rw [stoppedRisk_extended j hp.1 hp.2]
  let := countMeasure_probability j hp.1 hp.2
  obtain ⟨hip, hmp⟩ := countPayoff_mean hp.1 hp.2 hq hqr hc
  exact (risk_eq_gap_shift hip (ae_of_all _ fun _ ↦ countPayoff_pos hp.1 hq hqr hc) hmp hL hab).symm

/-- Ordinary convex risk approaches the finite comparison risk on the positive side of zero. -/
theorem stopped_risk_tendsto {j : ℕ} {q c : ℝ} (hq : 0 < q) (hqr : q < (j : ℝ)+1)
    (hc : 0 < c) {L : ℝ → ℝ} (hL : ConvexOn ℝ (Ioi 0) L)
    (hi : Integrable (L ∘ gammaPayoff q c) (gammaMeasure ((j : ℝ)+1) 1)) :
    Tendsto (fun p ↦ ∫ ω, L (stoppedPayoff j p q c ω) ∂bernoulliPathMeasure p)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ g, L (gammaPayoff q c g) ∂gammaMeasure ((j : ℝ)+1) 1)) := by
  have ht := stopped_extendedRisk_tendsto hq hqr hc hL
  rw [extendedRisk_eq_integral hi] at ht
  have hr := (EReal.tendsto_toReal (EReal.coe_ne_top _) (EReal.coe_ne_bot _)).comp ht
  rw [EReal.toReal_coe] at hr
  refine hr.congr' ?_
  filter_upwards [eventually_valid] with p hp
  have hf := ((stoppedGamma_comparison hp.1 hp.2 hq hqr hc hL).2.2.2 hi).1
  simp only [Function.comp_apply, extendedRisk_eq_integral hf, EReal.toReal_coe]

/-- Supremum over exactly the open parameter interval, at finite Gamma risk. -/
theorem stopped_risk_supremum {j : ℕ} {q c : ℝ} (hq : 0 < q) (hqr : q < (j : ℝ)+1)
    (hc : 0 < c) {L : ℝ → ℝ} (hL : ConvexOn ℝ (Ioi 0) L)
    (hi : Integrable (L ∘ gammaPayoff q c) (gammaMeasure ((j : ℝ)+1) 1)) :
    sSup ((fun p ↦ ∫ ω, L (stoppedPayoff j p q c ω) ∂bernoulliPathMeasure p) '' Ioo 0 1) =
      ∫ g, L (gammaPayoff q c g) ∂gammaMeasure ((j : ℝ)+1) 1 := by
  let R (p : ℝ) := ∫ ω, L (stoppedPayoff j p q c ω) ∂bernoulliPathMeasure p
  let B := ∫ g, L (gammaPayoff q c g) ∂gammaMeasure ((j : ℝ)+1) 1
  have hub : B ∈ upperBounds (R '' Ioo 0 1) := by
    rintro _ ⟨p, hp, rfl⟩
    exact ((stoppedGamma_comparison hp.1 hp.2 hq hqr hc hL).2.2.2 hi).2
  apply le_antisymm (csSup_le ((nonempty_Ioo.mpr zero_lt_one).image R) hub)
  apply le_of_tendsto (stopped_risk_tendsto hq hqr hc hL hi)
  exact eventually_valid.mono fun p hp ↦ le_csSup ⟨B, hub⟩ (mem_image_of_mem R hp)

/-- The supremum of signed extended risks also covers an infinite positive Gamma risk. -/
theorem stopped_extendedRisk_supremum {j : ℕ} {q c : ℝ} (hq : 0 < q)
    (hqr : q < (j : ℝ)+1) (hc : 0 < c) {L : ℝ → ℝ} (hL : ConvexOn ℝ (Ioi 0) L) :
    sSup ((fun p ↦ extendedRisk (bernoulliPathMeasure p) (L ∘ stoppedPayoff j p q c)) '' Ioo 0 1) =
      extendedRisk (gammaMeasure ((j : ℝ)+1) 1) (L ∘ gammaPayoff q c) := by
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨p, hp, rfl⟩
    exact (stoppedGamma_comparison hp.1 hp.2 hq hqr hc hL).2.2.1
  · apply le_of_tendsto (stopped_extendedRisk_tendsto hq hqr hc hL)
    exact eventually_valid.mono fun p hp ↦ le_sSup (mem_image_of_mem _ hp)

end Lemmarc.D001.V34A
