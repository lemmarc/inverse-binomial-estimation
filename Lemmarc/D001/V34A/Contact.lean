import Lemmarc.D001.V34A.Comparison

open MeasureTheory Set
open scoped ENNReal

namespace Lemmarc.D001.V34A

open V31

/-- Integrating the nonnegative gap under a single count marginal recovers the
ordinary risk less the expected affine minorant, also for signed integrable losses. -/
private theorem countGap_integral {j : ℕ} {p q c : ℝ}
    (hp : 0 < p) (hp' : p < 1) (hq : 0 < q) (hqj : q < (j : ℝ) + 1) (hc : 0 < c) {L : ℝ → ℝ}
    (hfin : Integrable (L ∘ countPayoff j p q c) (countMeasure j p))
    (a b : ℝ) (hab : ∀ x ∈ Ioi (0 : ℝ), a * x + b ≤ L x) :
    let X := countPayoff j p q c
    (∫⁻ k, ENNReal.ofReal (L (X k) - (a * X k + b)) ∂countMeasure j p) =
      ENNReal.ofReal ((∫ k, L (X k) ∂countMeasure j p) - (a * (mean j q c) + b)) := by
  let := countMeasure_probability j hp hp'
  let X := countPayoff j p q c
  obtain ⟨hi, hm⟩ := countPayoff_mean hp hp' hq hqj hc
  have ha : Integrable (fun k ↦ a * X k + b) (countMeasure j p) :=
    (hi.const_mul a).add (integrable_const b)
  have hg : Integrable (fun k ↦ L (X k) - (a * X k + b)) (countMeasure j p) := hfin.sub ha
  have hpos : 0 ≤ᵐ[countMeasure j p] (fun k ↦ L (X k) - (a * X k + b)) :=
    ae_of_all _ fun k ↦ sub_nonneg.mpr (hab _ (countPayoff_pos hp hq hqj hc (k := k)))
  dsimp only
  rw [lintegral_ofReal_eq_of_integrable_nonneg hg hpos]
  change Integrable (fun k ↦ L (X k)) (countMeasure j p) at hfin
  change Integrable X (countMeasure j p) at hi
  change (∫ k, X k ∂countMeasure j p) = _ at hm
  rw [integral_sub hfin ha, integral_affine hi, hm]

/-- Equality of the two finite convex risks forces one supporting line to touch
every later-count payoff.  We support at the early payoff for zero failures, so
the Jensen gap there is exactly the full conditional expected gap. -/
theorem countParameter_contact_of_eq {j : ℕ} {p₁ p₂ q c : ℝ}
    (h₁ : 0 < p₁) (h₁₂ : p₁ < p₂) (h₂ : p₂ < 1) (hq : 0 < q) (hqj : q < (j : ℝ) + 1) (hc : 0 < c)
    {L : ℝ → ℝ} (hL : ConvexOn ℝ (Ioi 0) L)
    (hfin : Integrable (L ∘ countPayoff j p₁ q c) (countMeasure j p₁))
    (heq : (∫ k, L (countPayoff j p₂ q c k) ∂countMeasure j p₂) =
      ∫ k, L (countPayoff j p₁ q c k) ∂countMeasure j p₁) :
    ∃ a b : ℝ, (∀ x ∈ Ioi (0 : ℝ), a * x + b ≤ L x) ∧
      ∀ n, L (countPayoff j p₁ q c n) = a * countPayoff j p₁ q c n + b := by
  let X₁ := countPayoff j p₁ q c
  let X₂ := countPayoff j p₂ q c
  have hmpos : X₂ 0 ∈ Ioi (0 : ℝ) := countPayoff_pos (h₁.trans h₁₂) hq hqj hc
  obtain ⟨a, ha⟩ := ray_supporting_line hL hmpos
  let b := L (X₂ 0) - a * X₂ 0
  have hab (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) : a * x + b ≤ L x := by
    calc
      a * x + b = L (X₂ 0) + a * (x - X₂ 0) := by dsimp [b]; ring
      _ ≤ L x := ha x hx
  let gap (x : ℝ) := ENNReal.ofReal (L x - (a * x + b))
  let w (k : ℕ) := ENNReal.ofReal (countWeight j p₂ k)
  let A (k : ℕ) := w k * gap (X₂ k)
  let B (k : ℕ) := w k * ∫⁻ n, gap (X₁ (k + n)) ∂countRow j p₁ p₂ k
  have hfin₂ := ((countParameter_comparison h₁ h₁₂ h₂ hq hqj hc hL).2.2.2 hfin).1
  have hA : (∑' k, A k) =
      ENNReal.ofReal ((∫ k, L (X₂ k) ∂countMeasure j p₂) - (a * (mean j q c) + b)) :=
    (lintegral_countMeasure j p₂ (fun k ↦ gap (X₂ k))).symm.trans
      (countGap_integral (h₁.trans h₁₂) h₂ hq hqj hc hfin₂ a b hab)
  have hB : (∑' k, B k) =
      ENNReal.ofReal ((∫ k, L (X₁ k) ∂countMeasure j p₁) - (a * (mean j q c) + b)) :=
    (lintegral_countRow_mixture j h₁ h₁₂ h₂ (fun k ↦ gap (X₁ k))).symm.trans
      (countGap_integral h₁ (h₁₂.trans h₂) hq hqj hc hfin a b hab)
  have hsum : (∑' k, A k) = ∑' k, B k := by rw [hA, hB, heq]
  have hAle (k : ℕ) : A k ≤ B k := mul_le_mul_right
    (countRow_gap_le h₁ h₁₂ hq hqj hc hL a b hab k) (w k)
  have hzero : A 0 = B 0 := by
    by_contra hne
    exact (ENNReal.tsum_lt_tsum (hA ▸ ENNReal.ofReal_ne_top) hAle
      (lt_of_le_of_ne (hAle 0) hne)).ne hsum
  have hag : gap (X₂ 0) = 0 := by simp [gap, b]
  have hw : w 0 ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (countWeight_pos j 0 (h₁.trans h₁₂) h₂)).ne'
  change w 0 * gap (X₂ 0) = w 0 * (∫⁻ n, gap (X₁ (0 + n)) ∂countRow j p₁ p₂ 0) at hzero
  rw [hag, mul_zero] at hzero
  have hrow := (mul_eq_zero.mp hzero.symm).resolve_left hw
  simp only [countRow, Nat.add_zero, Nat.zero_add, lintegral_countMeasure] at hrow
  refine ⟨a, b, hab, fun n ↦ ?_⟩
  have hprob := countWeight_pos j n (div_pos h₁ (h₁.trans h₁₂))
    ((div_lt_one (h₁.trans h₁₂)).mpr h₁₂)
  have hg := (mul_eq_zero.mp (tsum_eq_zero_iff.mp hrow n)).resolve_left
    (ENNReal.ofReal_pos.mpr hprob).ne'
  exact le_antisymm (sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp hg))
    (hab _ (countPayoff_pos h₁ hq hqj hc))

end Lemmarc.D001.V34A
