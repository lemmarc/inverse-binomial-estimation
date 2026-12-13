import Lemmarc.D001.V31.GammaMoments

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace Lemmarc.D001

theorem gammaCDF_eq_zero_of_nonpos {a x : ℝ} (ha : 0 < a) (hx : x ≤ 0) :
    cdf (gammaMeasure a 1) x = 0 := by
  let := isProbabilityMeasure_gammaMeasure ha zero_lt_one
  have hzero : gammaMeasure a 1 (Iic x) = 0 := by
    apply measure_mono_null _ (ae_iff.mp (_root_.Lemmarc.D001.V31.gamma_ae_pos a 1))
    exact fun _ hg hpos ↦ hpos.not_ge (hg.trans hx)
  rw [cdf_eq_real, measureReal_def, hzero, ENNReal.toReal_zero]

theorem gammaCDF_continuous {a : ℝ} (ha : 0 < a) :
    Continuous (cdf (gammaMeasure a 1) : ℝ → ℝ) := by
  let := isProbabilityMeasure_gammaMeasure ha zero_lt_one
  let F := cdf (gammaMeasure a 1)
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  have hleft : Function.leftLim F x = F x := by
    have hmono : Monotone F := F.mono
    have hzero : F.measure {x} = 0 := by
      rw [show F.measure = gammaMeasure a 1 from measure_cdf _]
      exact (withDensity_absolutelyContinuous volume _) (measure_singleton x)
    rw [F.measure_singleton, ENNReal.ofReal_eq_zero, sub_nonpos] at hzero
    exact (hmono.leftLim_le le_rfl).antisymm hzero
  have hl := F.mono.continuousWithinAt_Iio_iff_leftLim_eq.mpr hleft
  have hboth := hl.union (F.right_continuous x)
  simpa [Iio_union_Ici, continuousWithinAt_univ] using hboth

theorem gammaCDF_strictMonoOn {a : ℝ} (ha : 0 < a) :
    StrictMonoOn (cdf (gammaMeasure a 1) : ℝ → ℝ) (Ioi 0) := by
  let := isProbabilityMeasure_gammaMeasure ha zero_lt_one
  intro x hx y _ hxy
  let F := cdf (gammaMeasure a 1)
  have hmass : 0 < gammaMeasure a 1 (Ioc x y) := by
    have hPDF : Measurable (gammaPDF a 1) := (measurable_gammaPDFReal a 1).ennreal_ofReal
    rw [gammaMeasure, withDensity_apply _ measurableSet_Ioc, setLIntegral_pos_iff hPDF]
    have hvol : 0 < volume (Ioc x y) := by
      rw [Real.volume_Ioc, ENNReal.ofReal_pos]
      exact sub_pos.mpr hxy
    refine hvol.trans_le (measure_mono fun g hg ↦ ⟨?_, hg⟩)
    exact (ENNReal.ofReal_pos.mpr (gammaPDFReal_pos ha zero_lt_one (hx.trans hg.1))).ne'
  change F x < F y
  have hinterval := F.measure_Ioc x y
  rw [show F.measure = gammaMeasure a 1 from measure_cdf _] at hinterval
  rw [hinterval, ENNReal.ofReal_pos, sub_pos] at hmass
  exact hmass

/-- The shape-`a`, rate-one Gamma CDF attains one half at exactly one positive point. -/
theorem gammaMedian_existsUnique {a : ℝ} (ha : 0 < a) :
    ∃! m : ℝ, 0 < m ∧ cdf (gammaMeasure a 1) m = 1 / 2 := by
  let F := cdf (gammaMeasure a 1)
  have hlt : ∃ l : ℝ, F l ≤ 1 / 2 :=
    ⟨0, by rw [gammaCDF_eq_zero_of_nonpos ha le_rfl]; norm_num⟩
  have hgt : ∃ u : ℝ, 1 / 2 ≤ F u :=
    ((tendsto_cdf_atTop (gammaMeasure a 1)).eventually_const_le (by norm_num)).exists
  obtain ⟨m, hm⟩ := mem_range_of_exists_le_of_exists_ge (gammaCDF_continuous ha) hlt hgt
  have hmpos : 0 < m := by
    by_contra! h
    rw [gammaCDF_eq_zero_of_nonpos ha h] at hm
    norm_num at hm
  refine ⟨m, ⟨hmpos, hm⟩, ?_⟩
  rintro n ⟨hnpos, hn⟩
  exact (gammaCDF_strictMonoOn ha).injOn hnpos hmpos (hn.trans hm.symm)

end Lemmarc.D001
