import Lemmarc.D001.V34A.Histogram
import Lemmarc.D001.V34A.HistogramLimits

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace Lemmarc.D001.V34A

/-- Fatou's lemma for the rescaled histogram, along all real parameters decreasing to zero. -/
theorem gamma_lintegral_le_liminf {j : ℕ} {q c : ℝ} (hq : 0 < q)
    (hqr : q < (j : ℝ) + 1) (hc : 0 < c) {H : ℝ → ℝ≥0∞} (hH : ContinuousOn H (Ioi 0)) :
    (∫⁻ x, H (gammaPayoff q c x) ∂gammaMeasure ((j : ℝ) + 1) 1) ≤
      liminf (fun p : ℝ ↦ ∫⁻ k, H (countPayoff j p q c k) ∂V31.countMeasure j p) (𝓝[>] 0) := by
  let r := (j : ℝ) + 1
  let D (p x : ℝ) := ENNReal.ofReal (V31.countWeight j p ⌊x / p⌋₊ / p)
  let Z (p x : ℝ) := countPayoff j p q c ⌊x / p⌋₊
  let G (p x : ℝ) := D p x * H (Z p x)
  have hpos : ∀ᶠ p : ℝ in 𝓝[>] 0, 0 < p := self_mem_nhdsWithin
  have hm (p : ℝ) : Measurable (G p) := by
    have hfloor : Measurable (fun x : ℝ ↦ ⌊x / p⌋₊) :=
      (show Monotone (Nat.floor : ℝ → ℕ) from fun _ _ h ↦ Nat.floor_mono h).measurable.comp
        (measurable_id.div_const p)
    exact (measurable_of_countable (fun k ↦ ENNReal.ofReal (V31.countWeight j p k / p))).comp hfloor |>.mul
      ((measurable_of_countable (fun k ↦ H (countPayoff j p q c k))).comp hfloor)
  have ht {x : ℝ} (hx : 0 < x) :
      Tendsto (fun p ↦ G p x) (𝓝[>] 0) (𝓝 (gammaPDF r 1 x * H (gammaPayoff q c x))) := by
    have hz : Tendsto (fun p ↦ Z p x) (𝓝[>] 0) (𝓝[Ioi 0] (gammaPayoff q c x)) := by
      apply tendsto_nhdsWithin_iff.mpr
      exact ⟨histogram_payoff_tendsto hx hq hqr, hpos.mono
        fun p hp ↦ countPayoff_pos hp hq hqr hc⟩
    have hy : gammaPayoff q c x ∈ Ioi (0 : ℝ) := div_pos hc (Real.rpow_pos_of_pos hx q)
    have hd : Tendsto (fun p ↦ D p x) (𝓝[>] 0) (𝓝 (gammaPDF r 1 x)) :=
      (ENNReal.continuous_ofReal.tendsto _).comp (histogram_density_tendsto j hx)
    exact ENNReal.Tendsto.mul hd
      (Or.inl (ENNReal.ofReal_pos.mpr (gammaPDFReal_pos (by positivity : 0 < (j : ℝ) + 1)
        zero_lt_one hx)).ne') ((hH _ hy).tendsto.comp hz) (Or.inr ENNReal.ofReal_ne_top)
  have hf : (∫⁻ x in Ioi (0 : ℝ), gammaPDF r 1 x * H (gammaPayoff q c x)) ≤
      liminf (fun p ↦ ∫⁻ x in Ioi (0 : ℝ), G p x) (𝓝[>] 0) := by
    refine le_trans (lintegral_mono_ae ?_) (lintegral_liminf_le hm)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (ht hx).liminf_eq.symm.le
  have he : (fun p ↦ ∫⁻ x in Ioi (0 : ℝ), G p x) =ᶠ[𝓝[>] 0]
      (fun p : ℝ ↦ ∫⁻ k, H (countPayoff j p q c k) ∂V31.countMeasure j p) :=
    hpos.mono fun p hp ↦
      (histogram_lintegral j hp (fun k ↦ H (countPayoff j p q c k))).symm
  change (∫⁻ x, H (gammaPayoff q c x) ∂gammaMeasure r 1) ≤ _
  calc
    _ = ∫⁻ x in Ioi (0 : ℝ), H (gammaPayoff q c x) ∂gammaMeasure r 1 := by
      rw [Measure.restrict_eq_self_of_ae_mem (V31.gamma_ae_pos r 1)]
    _ = ∫⁻ x in Ioi (0 : ℝ), gammaPDF r 1 x * H (gammaPayoff q c x) :=
      setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable volume
        (measurable_gammaPDFReal r 1).ennreal_ofReal _ measurableSet_Ioi
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)
    _ ≤ _ := hf.trans_eq (Filter.liminf_congr he)

end Lemmarc.D001.V34A
