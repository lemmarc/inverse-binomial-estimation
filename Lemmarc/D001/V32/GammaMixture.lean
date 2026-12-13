import Lemmarc.D001.V31.CountMixture
import Lemmarc.D001.V31.Jensen

open MeasureTheory ProbabilityTheory Real Set
open scoped Nat NNReal ENNReal

namespace Lemmarc.D001

open _root_.Lemmarc.D001.V31

/-- The conditional law of the scaled Gamma variable given `k` failures and
`j + 1` successes. The second Gamma parameter is the rate. -/
noncomputable def gammaComponent (j : ℕ) (p : ℝ) (k : ℕ) : Measure ℝ :=
  gammaMeasure ((j : ℝ) + (k : ℝ) + 1) (1 / p)

theorem gammaComponent_probability (j k : ℕ) {p : ℝ} (hp : 0 < p) :
    IsProbabilityMeasure (gammaComponent j p k) :=
  isProbabilityMeasure_gammaMeasure (by positivity) (one_div_pos.mpr hp)

private theorem measurable_gammaPDF (a b : ℝ) : Measurable (gammaPDF a b) :=
  (measurable_gammaPDFReal a b).ennreal_ofReal

private theorem one_add_poisson_rate {p : ℝ} (hp : 0 < p) :
    1 + (1 - p) / p = 1 / p := by
  field_simp [hp.ne']
  ring

private theorem gamma_poisson_count_coefficient (j k : ℕ) {p : ℝ} (hp : 0 < p) :
    ((1 - p) / p) ^ k * Gamma ((j : ℝ) + 1 + (k : ℝ)) /
      ((k ! : ℝ) * Gamma ((j : ℝ) + 1) *
        (1 + (1 - p) / p) ^ ((j : ℝ) + 1 + (k : ℝ))) = countWeight j p k := by
  have hshape : (j : ℝ) + 1 + (k : ℝ) = ((j + k + 1 : ℕ) : ℝ) := by
    push_cast
    ring
  have hgamma : Gamma ((j + k + 1 : ℕ) : ℝ) = ((k + j)! : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one, Gamma_nat_eq_factorial, Nat.add_comm j k]
  have hchoose : ((k + j).choose j : ℝ) * (k ! : ℝ) * (j ! : ℝ) = ((k + j)! : ℝ) := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial k j
  rw [one_add_poisson_rate hp, hshape, hgamma, Gamma_nat_eq_factorial, Real.rpow_natCast, ← hchoose,
    show j + k + 1 = (j + 1) + k by omega, pow_add]
  unfold countWeight
  simp only [div_pow, one_pow]
  field_simp [hp.ne', Nat.factorial_ne_zero]

/-- Each discrete–continuous component factors into the Gamma marginal density
times a Poisson atom. The Poisson law is used pointwise as a summation identity. -/
theorem gamma_count_atom (j k : ℕ) {p g : ℝ} (hp : 0 < p) (hp1 : p < 1) (hg : 0 < g) :
    gammaPDF ((j : ℝ) + 1) 1 g *
        poissonMeasure ((((1 - p) / p) * g).toNNReal) {k} =
      ENNReal.ofReal (countWeight j p k) *
        gammaPDF ((j : ℝ) + (k : ℝ) + 1) (1 / p) g := by
  have ht : 0 < (1 - p) / p := div_pos (sub_pos.mpr hp1) hp
  have hshape : (j : ℝ) + 1 + (k : ℝ) = (j : ℝ) + (k : ℝ) + 1 := by ring
  have hatom := gamma_poisson_atom (a := (j : ℝ) + 1) (by positivity) ht hg k
  rw [gamma_poisson_count_coefficient j k hp, one_add_poisson_rate hp, hshape] at hatom
  have hmarg : 0 ≤ gammaPDFReal ((j : ℝ) + 1) 1 g :=
    gammaPDFReal_nonneg (by positivity) zero_lt_one g
  have hmass := countWeight_pos j k hp hp1
  rw [gammaPDF, gammaPDF, poissonMeasure_singleton, ← ENNReal.ofReal_mul hmarg,
    ← ENNReal.ofReal_mul hmass.le, ← poissonMeasure_real_singleton, hatom]

private theorem poisson_tsum_singleton (z : ℝ≥0) :
    (∑' k, poissonMeasure z {k}) = 1 := by
  calc
    _ = poissonMeasure z univ := by
      simp_rw [poissonMeasure_singleton]
      rw [poissonMeasure, Measure.sum_apply _ MeasurableSet.univ]
      simp
    _ = 1 := measure_univ

/-- The full marginal law of the positive Gamma coordinate, obtained by summing
the conditional density over all possible failure counts. -/
theorem gamma_mixture_measure (j : ℕ) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    Measure.sum (fun k ↦ ENNReal.ofReal (countWeight j p k) • gammaComponent j p k) =
      gammaMeasure ((j : ℝ) + 1) 1 := by
  let density (k : ℕ) := ENNReal.ofReal (countWeight j p k) •
    gammaPDF ((j : ℝ) + (k : ℝ) + 1) (1 / p)
  have hmeas (k : ℕ) : Measurable (density k) :=
    measurable_const.mul (measurable_gammaPDF _ _)
  have hcomponent (k : ℕ) : volume.withDensity (density k) =
      ENNReal.ofReal (countWeight j p k) • gammaComponent j p k :=
    withDensity_smul _ (measurable_gammaPDF _ _)
  simp_rw [← hcomponent]
  rw [← withDensity_tsum hmeas]
  apply withDensity_congr_ae
  filter_upwards [volume.ae_ne (0 : ℝ)] with g hg
  rw [Pi.tsum_apply (Pi.summable.mpr fun _ ↦ CompleteLattice.summable)]
  rcases lt_or_gt_of_ne hg with hneg | hpos
  · simp [density, gammaPDF_of_neg hneg]
  · change (∑' k, ENNReal.ofReal (countWeight j p k) *
      gammaPDF ((j : ℝ) + (k : ℝ) + 1) (1 / p) g) = _
    simp_rw [← gamma_count_atom j _ hp hp1 hpos]
    rw [ENNReal.tsum_mul_left, poisson_tsum_singleton, mul_one]

theorem lintegral_gamma_mixture (j : ℕ) {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (f : ℝ → ℝ≥0∞) :
    (∫⁻ g, f g ∂gammaMeasure ((j : ℝ) + 1) 1) =
      ∑' k, ENNReal.ofReal (countWeight j p k) * ∫⁻ g, f g ∂gammaComponent j p k := by
  rw [← gamma_mixture_measure j hp hp1]
  exact lintegral_countable_mixture _ _ _

/-- Joint law on failure counts and the scaled Gamma variable. -/
noncomputable def countGammaJoint (j : ℕ) (p : ℝ) : Measure (ℕ × ℝ) :=
  Measure.sum (fun k ↦ ENNReal.ofReal (countWeight j p k) •
    (gammaComponent j p k).map (Prod.mk k))

theorem countGammaJoint_fst (j : ℕ) {p : ℝ} (hp : 0 < p) :
    (countGammaJoint j p).map Prod.fst = countMeasure j p := by
  rw [countGammaJoint, Measure.map_sum measurable_fst.aemeasurable, countMeasure]
  congr 1
  funext k
  have := gammaComponent_probability j k hp
  rw [Measure.map_smul _ measurable_fst.aemeasurable,
    Measure.map_map measurable_fst measurable_prodMk_left]
  change _ • (gammaComponent j p k).map (fun _ ↦ k) = _
  rw [Measure.map_const, measure_univ, one_smul]

theorem countGammaJoint_snd (j : ℕ) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    (countGammaJoint j p).map Prod.snd = gammaMeasure ((j : ℝ) + 1) 1 := by
  rw [countGammaJoint, Measure.map_sum measurable_snd.aemeasurable, ← gamma_mixture_measure j hp hp1]
  congr 1
  funext k
  rw [Measure.map_smul _ measurable_snd.aemeasurable,
    Measure.map_map measurable_snd measurable_prodMk_left]
  change _ • (gammaComponent j p k).map id = _
  rw [Measure.map_id]

theorem countGammaJoint_probability (j : ℕ) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    IsProbabilityMeasure (countGammaJoint j p) := by
  have := countMeasure_probability j hp hp1
  refine ⟨?_⟩
  rw [← preimage_univ (f := Prod.fst), ← Measure.map_apply measurable_fst MeasurableSet.univ,
    countGammaJoint_fst j hp, measure_univ]

/-- The joint probability on the (k)-th fiber is the probability of that count
times the conditional Gamma probability. -/
theorem countGammaJoint_fiber (j k : ℕ) (p : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    countGammaJoint j p ({k} ×ˢ s) =
      ENNReal.ofReal (countWeight j p k) * gammaComponent j p k s := by
  have hrect : MeasurableSet ({k} ×ˢ s) := (measurableSet_singleton k).prod hs
  rw [countGammaJoint, Measure.sum_apply _ hrect, tsum_eq_single k]
  · simp [Measure.map_apply measurable_prodMk_left hrect]
  · intro n hn
    simp [Measure.map_apply measurable_prodMk_left hrect, hn]

#print axioms gammaComponent_probability
#print axioms gamma_count_atom
#print axioms gamma_mixture_measure
#print axioms lintegral_gamma_mixture
#print axioms countGammaJoint_fst
#print axioms countGammaJoint_snd
#print axioms countGammaJoint_probability
#print axioms countGammaJoint_fiber

end Lemmarc.D001
