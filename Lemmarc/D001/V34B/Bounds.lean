import Lemmarc.D001.V34A.Plateau
import Lemmarc.D001.V34A.Sharpness

open MeasureTheory ProbabilityTheory Set Filter Topology
open Lemmarc.D001.V34A

namespace Lemmarc.D001.V34B

noncomputable def gammaRisk (j : ℕ) (q c a b : ℝ) : ℝ :=
  ∫ g, asymmAbsLoss a b (gammaPayoff q c g) ∂gammaMeasure ((j : ℝ) + 1) 1

noncomputable def familySup (j : ℕ) (q c a b : ℝ) : ℝ :=
  sSup ((fun p ↦ asymmetricRisk j p q c a b) '' Ioo 0 1)

theorem gammaRisk_integrable {j : ℕ} {q : ℝ} (hq : 0 < q) (hqr : q < (j : ℝ)+1)
    (c a b : ℝ) : Integrable (asymmAbsLoss a b ∘ gammaPayoff q c)
      (gammaMeasure ((j : ℝ)+1) 1) := by
  let := isProbabilityMeasure_gammaMeasure (a := (j : ℝ)+1) (r := 1) (by positivity) zero_lt_one
  exact asymmAbsLoss_integrable (gammaPayoff_mean hq hqr c).1 a b

theorem family_risk_bounds {j : ℕ} {q c a b : ℝ} (hq : 0 < q) (hqr : q < (j : ℝ)+1)
    (hc : 0 < c) (ha : 0 < a) (hb : 0 < b) :
    (∀ p ∈ Ioo (0 : ℝ) 1, asymmetricRisk j p q c a b < gammaRisk j q c a b) ∧
    Tendsto (fun p ↦ asymmetricRisk j p q c a b) (𝓝[>] 0) (𝓝 (gammaRisk j q c a b)) ∧
    familySup j q c a b = gammaRisk j q c a b := by
  have hL := asymmAbsLoss_convexOn ha.le hb.le
  have hi := gammaRisk_integrable hq hqr c a b
  refine ⟨?_, stopped_risk_tendsto hq hqr hc hL hi, stopped_risk_supremum hq hqr hc hL hi⟩
  intro p hp
  apply (stoppedGamma_lt_iff_not_affine hp.1 hp.2 hq hqr hc hL hi).2
  rintro ⟨u, v, huv⟩
  have h := (asymmAbsLoss_affine_Ioc_iff (M := 2) ha hb).1 ⟨u, v, fun x hx ↦ huv x hx.1⟩
  norm_num at h

theorem gammaRisk_pos {j : ℕ} {q c a b : ℝ} (hq : 0 < q) (hqr : q < (j : ℝ)+1)
    (hc : 0 < c) (ha : 0 < a) (hb : 0 < b) : 0 < gammaRisk j q c a b := by
  apply lt_of_le_of_lt _ ((family_risk_bounds hq hqr hc ha hb).1 (1/2) ⟨by norm_num, by norm_num⟩)
  apply integral_nonneg
  intro ω
  unfold asymmAbsLoss
  positivity

end Lemmarc.D001.V34B
