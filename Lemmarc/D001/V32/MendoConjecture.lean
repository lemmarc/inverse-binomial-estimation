import Lemmarc.D001.V32.AbsoluteRisk
import Lemmarc.D001.V32.GammaMedian
import Lemmarc.D001.V32.GammaCDFRecurrence
import Lemmarc.D001.V32.GammaAbsoluteRisk

open MeasureTheory ProbabilityTheory Real

namespace Lemmarc.D001

private theorem mendoMedian_existsUnique (j : ℕ) (hj : 1 ≤ j) :
    ∃! m : ℝ, 0 < m ∧ cdf (gammaMeasure (j : ℝ) 1) m = 1 / 2 :=
  gammaMedian_existsUnique (by exact_mod_cast (show 0 < j by omega))

/-- The Gamma(shape r − 1, rate 1) median, where r = j + 1. -/
noncomputable def mendoMedian (j : ℕ) (hj : 1 ≤ j) : ℝ :=
  Classical.choose (mendoMedian_existsUnique j hj).exists

theorem mendoMedian_spec (j : ℕ) (hj : 1 ≤ j) :
    0 < mendoMedian j hj ∧ cdf (gammaMeasure (j : ℝ) 1) (mendoMedian j hj) = 1 / 2 ∧
      ∀ m : ℝ, 0 < m → cdf (gammaMeasure (j : ℝ) 1) m = 1 / 2 → m = mendoMedian j hj := by
  have hmed := Classical.choose_spec (mendoMedian_existsUnique j hj).exists
  refine ⟨hmed.1, hmed.2, ?_⟩
  intro m hm hF
  obtain ⟨m₀, _, huniq⟩ := mendoMedian_existsUnique j hj
  exact (huniq m ⟨hm, hF⟩).trans (huniq (mendoMedian j hj) hmed).symm

/-- The comparison risk at Mendo's median numerator. -/
theorem gamma_absoluteRisk_mendoMedian (j : ℕ) (hj : 1 ≤ j) :
    let m := mendoMedian j hj
    (∫ g : ℝ, |m / g - 1| ∂gammaMeasure ((j : ℝ) + 1) 1) =
      2 * m ^ j * exp (-m) / Gamma ((j : ℝ) + 1) := by
  let m := mendoMedian j hj
  obtain ⟨hm, hmedian, _⟩ := mendoMedian_spec j hj
  change cdf (gammaMeasure (j : ℝ) 1) m = 1 / 2 at hmedian
  change (∫ g : ℝ, |m / g - 1| ∂gammaMeasure ((j : ℝ) + 1) 1) = _
  rw [gamma_absoluteRisk j hj m]
  calc
    _ = 2 * (cdf (gammaMeasure (j : ℝ) 1) m - cdf (gammaMeasure ((j : ℝ) + 1) 1) m) := by
      rw [hmedian]
      ring
    _ = _ := by
      rw [gamma_cdf_sub_succ j hj hm]
      ring

/-- The original non-strict conjecture from Mendo §4.2 for the normalized
absolute risk of the stopped inverse-binomial estimator. -/
theorem mendo_conjecture_section42 (j : ℕ) (hj : 1 ≤ j) (p : ℝ)
    (hp : 0 < p) (hp1 : p < 1) :
    let m := mendoMedian j hj
    let μ := bernoulliPathMeasure p
    let X (ω : ℕ → Bool) := m / (p * ((stoppedTrials j ω : ℝ) - 1))
    Integrable (fun ω ↦ |X ω - 1|) μ ∧
      (∫ ω, |X ω - 1| ∂μ) ≤ 2 * m ^ j * exp (-m) / Gamma ((j : ℝ) + 1) := by
  let m := mendoMedian j hj
  have hm : 0 < m := (mendoMedian_spec j hj).1
  obtain ⟨hμ, _, _, _, _, _, _, _, _, _, _, _, _, hX, _, _, _, _⟩ :=
    inverseBinomial_convexDomination_qOne j hj p m hp hp1 hm
  refine ⟨(hX.sub (integrable_const 1)).abs, ?_⟩
  exact (inverseBinomial_absoluteRisk_le j hj p m hp hp1 hm).trans_eq
    (gamma_absoluteRisk_mendoMedian j hj)

end Lemmarc.D001
