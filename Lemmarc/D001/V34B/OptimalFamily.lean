import Lemmarc.D001.V34B.Optimizer

open ProbabilityTheory Set Filter Topology
open Lemmarc.D001.V34A

namespace Lemmarc.D001.V34B

/-- Exact optimized risk, strict interior bound, boundary limit and unique
positive numerator for the stopped Bernoulli experiment. -/
theorem optimalFamily {j : ℕ} {q m a b : ℝ} (hq : 0 < q) (hqr : q < (j : ℝ)+1)
    (hm : 0 < m) (ha : 0 < a) (hb : 0 < b)
    (hF : cdf (gammaMeasure ((j : ℝ)+1-q) 1) m = a/(a+b)) :
    let R := a - (a+b)*cdf (gammaMeasure ((j : ℝ)+1) 1) m
    0 < R ∧
    (∀ p ∈ Ioo (0 : ℝ) 1, asymmetricRisk j p q (m^q) a b < R) ∧
    Tendsto (fun p ↦ asymmetricRisk j p q (m^q) a b) (𝓝[>] 0) (𝓝 R) ∧
    familySup j q (m^q) a b = R ∧
    ∀ c : ℝ, 0 < c → c ≠ m^q → R < familySup j q c a b := by
  dsimp only
  have he : gammaRisk j q (m^q) a b = _ := gammaRisk_at_quantile hq hqr hm ha hb hF
  rw [← he]
  have hc := Real.rpow_pos_of_pos hm q
  obtain ⟨hlt, hlim, hsup⟩ := family_risk_bounds hq hqr hc ha hb
  refine ⟨gammaRisk_pos hq hqr hc ha hb, hlt, hlim, hsup, fun c hpos hne ↦ ?_⟩
  rw [(family_risk_bounds hq hqr hpos ha hb).2.2]
  exact gammaRisk_strict_min hq hqr hm ha hb hF hpos hne

end Lemmarc.D001.V34B
