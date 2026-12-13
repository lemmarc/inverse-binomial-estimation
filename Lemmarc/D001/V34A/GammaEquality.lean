import Lemmarc.D001.V34A.Comparison
import Lemmarc.D001.V33A.GammaSupport
import Lemmarc.D001.V33A.JensenEquality
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Lemmarc.D001.V34A

open V31

/-- The inverse-power image of every Gamma component charges every nonempty
open subset of the positive ray. Only the positive branch of real powers is used. -/
theorem gammaComponent_open_pos (j k : ℕ) {p q c : ℝ} (hp : 0 < p) (hq : 0 < q) (hc : 0 < c)
    {U : Set ℝ} (hU : IsOpen U) (hUne : U.Nonempty) (hUpos : U ⊆ Ioi 0) :
    0 < gammaComponent j p k (gammaPayoff q c ⁻¹' U) := by
  have hcont : ContinuousOn (gammaPayoff q c) (Ioi 0) :=
    continuousOn_const.div (continuous_id.continuousOn.rpow_const (fun _ _ ↦ Or.inr hq.le))
      fun x hx ↦ (Real.rpow_pos_of_pos (mem_Ioi.mp hx) q).ne'
  let S := Ioi (0 : ℝ) ∩ gammaPayoff q c ⁻¹' U
  have hSne : S.Nonempty := by
    obtain ⟨y, hy⟩ := hUne
    have hcy : 0 < c / y := div_pos hc (hUpos hy)
    refine ⟨(c / y) ^ q⁻¹, Real.rpow_pos_of_pos hcy _, ?_⟩
    change c / ((c / y) ^ q⁻¹) ^ q ∈ U
    rwa [Real.rpow_inv_rpow hcy.le hq.ne', div_div_eq_mul_div, mul_div_cancel_left₀ _ hc.ne']
  exact (gammaMeasure_open_pos (by positivity) (one_div_pos.mpr hp)
    (hcont.isOpen_inter_preimage isOpen_Ioi hU) hSne inter_subset_left).trans_le
      (measure_mono inter_subset_right)

/-- For non-affine losses with finite Gamma risk, Jensen is strict on every
component. The signed component risks are summable by marginal integrability. -/
theorem countGamma_strict {j : ℕ} {p q c : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hq : 0 < q) (hqj : q < (j : ℝ) + 1) (hc : 0 < c)
    {L : ℝ → ℝ} (hL : ConvexOn ℝ (Ioi 0) L)
    (hfinite : Integrable (L ∘ gammaPayoff q c) (gammaMeasure ((j : ℝ) + 1) 1))
    (hna : ¬ ∃ a b : ℝ, ∀ x ∈ Ioi (0 : ℝ), L x = a * x + b) :
    (∫ k, L (countPayoff j p q c k) ∂countMeasure j p) <
      ∫ g, L (gammaPayoff q c g) ∂gammaMeasure ((j : ℝ) + 1) 1 := by
  let X := countPayoff j p q c
  let Y := gammaPayoff q c
  let w := countWeight j p
  have hw (k : ℕ) : 0 < w k := countWeight_pos j k hp hp1
  have hfi := ((countGamma_comparison hp hp1 hq hqj hc hL).2.2.2 hfinite).1
  change Integrable (L ∘ X) (Measure.sum (fun k ↦ ENNReal.ofReal (w k) • Measure.dirac k)) at hfi
  have hγ : Integrable (L ∘ Y)
      (Measure.sum (fun k ↦ ENNReal.ofReal (w k) • gammaComponent j p k)) := by
    rw [show Measure.sum (fun k ↦ ENNReal.ofReal (w k) • gammaComponent j p k) =
      gammaMeasure ((j : ℝ) + 1) 1 from gamma_mixture_measure j hp hp1]
    exact hfinite
  have hterm (k : ℕ) : L (X k) < ∫ g, L (Y g) ∂gammaComponent j p k := by
    let := gammaComponent_probability j k hp
    obtain ⟨hi, hm⟩ := gammaComponent_mean k hp hq hqj c
    have hcomp : Integrable (L ∘ Y) (gammaComponent j p k) :=
      (integrable_smul_measure (ENNReal.ofReal_pos.mpr (hw k)).ne' ENNReal.ofReal_ne_top).mp
        (hγ.mono_measure (Measure.le_sum (fun n ↦ ENNReal.ofReal (w n) • gammaComponent j p n) k))
    have hpos : ∀ᵐ g ∂gammaComponent j p k, Y g ∈ Ioi (0 : ℝ) :=
      gammaPayoff_ae_pos _ _ q hc
    have hmpos : (∫ g, Y g ∂gammaComponent j p k) ∈ Ioi (0 : ℝ) :=
      hm.symm ▸ countPayoff_pos hp hq hqj hc
    have hle := ray_jensen_of_integrable hL hpos hi hmpos hcomp
    have heq := ray_jensen_eq_iff_affine hL hpos hi hmpos hcomp
      (fun hU hUne hUpos ↦ gammaComponent_open_pos j k hp hq hc hU hUne hUpos)
    change (∫ g, Y g ∂gammaComponent j p k) = X k at hm
    rw [← hm]
    exact lt_of_le_of_ne hle (fun h ↦ hna (heq.mp h))
  have hsX : HasSum (fun k ↦ w k * L (X k)) (∫ k, L (X k) ∂countMeasure j p) := by
    simpa only [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw _).le,
      smul_eq_mul, Function.comp_apply, countMeasure, w] using hasSum_integral_measure hfi
  have hsY : HasSum (fun k ↦ w k * ∫ g, L (Y g) ∂gammaComponent j p k)
      (∫ g, L (Y g) ∂gammaMeasure ((j : ℝ) + 1) 1) := by
    simpa only [integral_smul_measure, ENNReal.toReal_ofReal (hw _).le, smul_eq_mul,
      Function.comp_apply, w, gamma_mixture_measure j hp hp1] using hasSum_integral_measure hγ
  have hlt (k : ℕ) := mul_lt_mul_of_pos_left (hterm k) (hw k)
  exact hasSum_lt (fun k ↦ (hlt k).le) (hlt 0) hsX hsY

/-- Equality at finite Gamma risk is exactly affinity on the entire positive ray. -/
theorem countGamma_eq_iff_affine {j : ℕ} {p q c : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hq : 0 < q) (hqj : q < (j : ℝ) + 1) (hc : 0 < c)
    {L : ℝ → ℝ} (hL : ConvexOn ℝ (Ioi 0) L)
    (hfinite : Integrable (L ∘ gammaPayoff q c) (gammaMeasure ((j : ℝ) + 1) 1)) :
    ((∫ k, L (countPayoff j p q c k) ∂countMeasure j p) =
      ∫ g, L (gammaPayoff q c g) ∂gammaMeasure ((j : ℝ) + 1) 1) ↔
        ∃ a b : ℝ, ∀ x ∈ Ioi (0 : ℝ), L x = a * x + b := by
  constructor
  · intro heq
    by_contra hna
    exact (countGamma_strict hp hp1 hq hqj hc hL hfinite hna).ne heq
  · rintro ⟨a, b, hab⟩
    let := countMeasure_probability j hp hp1
    let := isProbabilityMeasure_gammaMeasure (a := (j : ℝ) + 1) (r := 1) (by positivity) zero_lt_one
    obtain ⟨hX, hXm⟩ := countPayoff_mean hp hp1 hq hqj hc
    obtain ⟨hY, hYm⟩ := gammaPayoff_mean hq hqj c
    have hXa (k : ℕ) := hab (countPayoff j p q c k) (countPayoff_pos hp hq hqj hc)
    have hYa : (fun g ↦ L (gammaPayoff q c g)) =ᵐ[gammaMeasure ((j : ℝ) + 1) 1]
        (fun g ↦ a * gammaPayoff q c g + b) :=
      (gammaPayoff_ae_pos ((j : ℝ) + 1) 1 q hc).mono fun g hg ↦ hab (gammaPayoff q c g) hg
    simp_rw [hXa]
    rw [integral_congr_ae hYa, integral_affine hX, integral_affine hY, hXm, hYm]

end Lemmarc.D001.V34A
