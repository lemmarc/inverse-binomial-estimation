import Lemmarc.D001.V32.GammaMedian

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace Lemmarc.D001.V34B

/-- The endpoint limits on the positive half-line, including shapes below one. -/
theorem gammaCDF_endpoints {s : ℝ} (hs : 0 < s) :
    Tendsto (cdf (gammaMeasure s 1)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (cdf (gammaMeasure s 1)) atTop (𝓝 1) := by
  have h := (gammaCDF_continuous hs).continuousAt (x := 0)
  rw [ContinuousAt, gammaCDF_eq_zero_of_nonpos hs le_rfl] at h
  exact ⟨h.mono_left nhdsWithin_le_nhds, tendsto_cdf_atTop _⟩

/-- Every interior probability is attained at a unique positive, finite real argument. -/
theorem gammaQuantile_existsUnique {s u : ℝ} (hs : 0 < s) (hu : 0 < u) (hu1 : u < 1) :
    ∃! m : ℝ, 0 < m ∧ cdf (gammaMeasure s 1) m = u := by
  let F := cdf (gammaMeasure s 1)
  have hlo : ∃ x : ℝ, F x ≤ u := ⟨0, (gammaCDF_eq_zero_of_nonpos hs le_rfl).le.trans hu.le⟩
  have hhi : ∃ x : ℝ, u ≤ F x := ((gammaCDF_endpoints hs).2.eventually_const_le hu1).exists
  obtain ⟨m, hm⟩ := mem_range_of_exists_le_of_exists_ge (gammaCDF_continuous hs) hlo hhi
  have hmpos : 0 < m := by
    by_contra! h
    exact hu.ne' (hm.symm.trans (gammaCDF_eq_zero_of_nonpos hs h))
  refine ⟨m, ⟨hmpos, hm⟩, ?_⟩
  rintro x ⟨hx, hxF⟩
  exact (gammaCDF_strictMonoOn hs).injOn hx hmpos (hxF.trans hm.symm)

/-- The quantile level for asymmetric absolute loss is interior for all positive weights. -/
theorem asymmetricQuantile_existsUnique {s a b : ℝ} (hs : 0 < s) (ha : 0 < a) (hb : 0 < b) :
    ∃! m : ℝ, 0 < m ∧ cdf (gammaMeasure s 1) m = a / (a + b) :=
  gammaQuantile_existsUnique hs (div_pos ha (add_pos ha hb))
    ((div_lt_one (add_pos ha hb)).2 (lt_add_of_pos_right _ hb))

end Lemmarc.D001.V34B
