import Lemmarc.D001.V32.ConvexDomination
import Mathlib.Analysis.Normed.Module.Convex

open MeasureTheory ProbabilityTheory Set

namespace Lemmarc.D001

/-- Normalized absolute loss at any positive numerator. -/
theorem inverseBinomial_absoluteRisk_le (j : ℕ) (hj : 1 ≤ j) (p c : ℝ)
    (hp : 0 < p) (hp1 : p < 1) (hc : 0 < c) :
    (∫ ω, |c / (p * ((stoppedTrials j ω : ℝ) - 1)) - 1| ∂bernoulliPathMeasure p) ≤
      ∫ g, |c / g - 1| ∂gammaMeasure ((j : ℝ) + 1) 1 := by
  obtain ⟨_, hν, _, _, _, _, _, _, _, _, _, _, _, _, hY, _, _, hcomparison⟩ :=
    inverseBinomial_convexDomination_qOne j hj p c hp hp1 hc
  have habs : ConvexOn ℝ (Ioi 0) (fun x : ℝ ↦ |x - 1|) := by
    simpa only [Real.dist_eq] using (convexOn_dist (1 : ℝ) (convex_Ioi (0 : ℝ)))
  obtain ⟨_, _, _, _, _, hfinite⟩ := hcomparison _ habs
  exact (hfinite (hY.sub (integrable_const 1)).abs).2

end Lemmarc.D001
