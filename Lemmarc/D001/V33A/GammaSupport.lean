import Lemmarc.D001.V32.GammaMixture

open MeasureTheory ProbabilityTheory Set

namespace Lemmarc.D001

/-- The Gamma density gives positive mass to every measurable subset of the positive ray
with positive Lebesgue measure. -/
theorem gammaMeasure_pos_of_volume_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {U : Set ℝ} (hU : MeasurableSet U) (hUpos : U ⊆ Ioi 0) (hvol : 0 < volume U) :
    0 < gammaMeasure a b U := by
  have hPDF : Measurable (gammaPDF a b) := (measurable_gammaPDFReal a b).ennreal_ofReal
  rw [gammaMeasure, withDensity_apply _ hU, setLIntegral_pos_iff hPDF]
  refine hvol.trans_le (measure_mono fun g hg ↦ ⟨?_, hg⟩)
  exact (ENNReal.ofReal_pos.mpr (gammaPDFReal_pos ha hb (hUpos hg))).ne'

/-- Every nonempty open set contained in the positive ray has positive Gamma mass. -/
theorem gammaMeasure_open_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {U : Set ℝ} (hU : IsOpen U) (hUne : U.Nonempty) (hUpos : U ⊆ Ioi 0) :
    0 < gammaMeasure a b U :=
  gammaMeasure_pos_of_volume_pos ha hb hU.measurableSet hUpos (hU.measure_pos volume hUne)

/-- The reciprocal payoff from any Gamma component has positive probability in
every nonempty open set contained in the positive ray. -/
theorem gammaComponent_reciprocal_open_pos (j k : ℕ) {p c : ℝ} (hp : 0 < p) (hc : 0 < c)
    {U : Set ℝ} (hU : IsOpen U) (hUne : U.Nonempty) (hUpos : U ⊆ Ioi 0) :
    0 < gammaComponent j p k ((fun g : ℝ ↦ c / g) ⁻¹' U) := by
  have hprePos : (fun g : ℝ ↦ c / g) ⁻¹' U ⊆ Ioi 0 :=
    fun _ hg ↦ (div_pos_iff_of_pos_left hc).mp (hUpos hg)
  have hcontinuous : ContinuousOn (fun g : ℝ ↦ c / g) (Ioi 0) :=
    continuousOn_const.div continuous_id.continuousOn fun g hg ↦ (show 0 < g from hg).ne'
  have hpreOpen := hcontinuous.isOpen_preimage isOpen_Ioi hprePos hU
  have hpreNonempty : ((fun g : ℝ ↦ c / g) ⁻¹' U).Nonempty := by
    obtain ⟨y, hy⟩ := hUne
    refine ⟨c / y, ?_⟩
    change c / (c / y) ∈ U
    rwa [div_div_eq_mul_div, mul_div_cancel_left₀ _ hc.ne']
  exact gammaMeasure_open_pos (by positivity) (one_div_pos.mpr hp) hpreOpen hpreNonempty hprePos

end Lemmarc.D001
