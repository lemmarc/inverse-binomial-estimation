import Lemmarc.D001.V32.MendoConjecture
import Lemmarc.D001.V33A.StrictDomination

open MeasureTheory ProbabilityTheory Real Set

namespace Lemmarc.D001

private theorem normalizedAbsoluteLoss_not_affine :
    ¬ ∃ a b : ℝ, ∀ x ∈ Ioi (0 : ℝ), |x - 1| = a * x + b := by
  rintro ⟨a, b, hab⟩
  have hhalf := hab (1 / 2) (by norm_num)
  have hone := hab 1 (by norm_num)
  have htwo := hab 2 (by norm_num)
  norm_num at hhalf hone htwo
  linarith

/-- The normalized absolute risk lies strictly below Mendo's Section 4.2 bound. -/
theorem mendo_conjecture_section42_strict (j : ℕ) (hj : 1 ≤ j) (p : ℝ)
    (hp : 0 < p) (hp1 : p < 1) :
    let m := mendoMedian j hj
    let μ := bernoulliPathMeasure p
    let X (ω : ℕ → Bool) := m / (p * ((stoppedTrials j ω : ℝ) - 1))
    Integrable (fun ω ↦ |X ω - 1|) μ ∧
      (∫ ω, |X ω - 1| ∂μ) < 2 * m ^ j * exp (-m) / Gamma ((j : ℝ) + 1) := by
  let m := mendoMedian j hj
  have hm : 0 < m := (mendoMedian_spec j hj).1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hX, hY, _, _, _⟩ :=
    inverseBinomial_convexDomination_qOne j hj p m hp hp1 hm
  have habs : ConvexOn ℝ (Ioi 0) (fun x : ℝ ↦ |x - 1|) := by
    simpa only [Real.dist_eq] using (convexOn_dist (1 : ℝ) (convex_Ioi (0 : ℝ)))
  refine ⟨(hX.sub (integrable_const 1)).abs, ?_⟩
  exact (inverseBinomial_convexDomination_strict j hj p m hp hp1 hm habs
    (hY.sub (integrable_const 1)).abs normalizedAbsoluteLoss_not_affine).trans_eq
    (gamma_absoluteRisk_mendoMedian j hj)

end Lemmarc.D001
