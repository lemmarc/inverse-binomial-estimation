import Lemmarc.D001.V32.ConvexDominationCore

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

namespace Lemmarc.D001.V34A

/-- The Gamma ratio in the unnormalized estimator at a total trial count. -/
noncomputable def gammaRatio (n q : ℝ) : ℝ := Gamma (n - q) / Gamma n

/-- The normalized estimator at the failure count preceding success number j+1. -/
noncomputable def countPayoff (j : ℕ) (p q c : ℝ) (k : ℕ) : ℝ :=
  c * gammaRatio ((j : ℝ) + k + 1) q / p ^ q

noncomputable def gammaPayoff (q c x : ℝ) : ℝ := c / x ^ q

noncomputable def mean (j : ℕ) (q c : ℝ) : ℝ :=
  c * gammaRatio ((j : ℝ) + 1) q

theorem gammaRatio_pos {n q : ℝ} (hq : 0 < q) (hqn : q < n) : 0 < gammaRatio n q :=
  div_pos (Gamma_pos_of_pos (sub_pos.mpr hqn)) (Gamma_pos_of_pos (hq.trans hqn))

theorem countPayoff_pos {j k : ℕ} {p q c : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hqj : q < (j : ℝ) + 1) (hc : 0 < c) : 0 < countPayoff j p q c k := by
  exact div_pos (mul_pos hc (gammaRatio_pos hq (by linarith [Nat.cast_nonneg (α := ℝ) k])))
    (Real.rpow_pos_of_pos hp q)

theorem mean_pos {j : ℕ} {q c : ℝ} (hq : 0 < q) (hqj : q < (j : ℝ) + 1)
    (hc : 0 < c) : 0 < mean j q c := mul_pos hc (gammaRatio_pos hq hqj)

theorem gammaPayoff_ae_pos (a b q : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᵐ x ∂gammaMeasure a b, 0 < gammaPayoff q c x :=
  (V31.gamma_ae_pos a b).mono fun _ hx ↦ div_pos hc (Real.rpow_pos_of_pos hx q)

theorem measurable_gammaPayoff (q c : ℝ) : Measurable (gammaPayoff q c) := by
  unfold gammaPayoff
  fun_prop

theorem measurable_countPayoff (j : ℕ) (p q c : ℝ) : Measurable (countPayoff j p q c) :=
  measurable_of_countable _

theorem gammaPayoff_moment {a b q : ℝ} (hq : 0 < q) (hqa : q < a) (hb : 0 < b) (c : ℝ) :
    Integrable (gammaPayoff q c) (gammaMeasure a b) ∧
      (∫ x, gammaPayoff q c x ∂gammaMeasure a b) = c * b ^ q * gammaRatio a q := by
  obtain ⟨hi, hm⟩ := V31.gamma_inverse_moment_real hq hqa hb
  have heq : gammaPayoff q c =ᵐ[gammaMeasure a b] fun x ↦ c * x ^ (-q) :=
    (V31.gamma_ae_pos a b).mono fun _ hx ↦ by simp [gammaPayoff, Real.rpow_neg hx.le, div_eq_mul_inv]
  refine ⟨(hi.const_mul c).congr heq.symm, ?_⟩
  rw [integral_congr_ae heq, integral_const_mul, hm]
  unfold gammaRatio
  ring

theorem gammaPayoff_mean {j : ℕ} {q : ℝ} (hq : 0 < q) (hqj : q < (j : ℝ) + 1) (c : ℝ) :
    Integrable (gammaPayoff q c) (gammaMeasure ((j : ℝ) + 1) 1) ∧
      (∫ x, gammaPayoff q c x ∂gammaMeasure ((j : ℝ) + 1) 1) = mean j q c := by
  simpa [mean] using gammaPayoff_moment hq hqj zero_lt_one c

theorem gammaComponent_mean {j : ℕ} (k : ℕ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hqj : q < (j : ℝ) + 1) (c : ℝ) :
    Integrable (gammaPayoff q c) (gammaComponent j p k) ∧
      (∫ x, gammaPayoff q c x ∂gammaComponent j p k) = countPayoff j p q c k := by
  have hqn : q < (j : ℝ) + k + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨hi, hm⟩ := gammaPayoff_moment hq hqn (one_div_pos.mpr hp) c
  refine ⟨hi, hm.trans ?_⟩
  rw [Real.div_rpow zero_le_one hp.le, Real.one_rpow]
  simp [countPayoff, div_eq_mul_inv, mul_right_comm]

theorem countPayoff_mean {j : ℕ} {p q c : ℝ} (hp : 0 < p) (hp1 : p < 1) (hq : 0 < q)
    (hqj : q < (j : ℝ) + 1) (hc : 0 < c) :
    Integrable (countPayoff j p q c) (V31.countMeasure j p) ∧
      (∫ k, countPayoff j p q c k ∂V31.countMeasure j p) = mean j q c := by
  obtain ⟨hGi, hGm⟩ := gammaPayoff_mean hq hqj c
  have hGpos := gammaPayoff_ae_pos ((j : ℝ) + 1) 1 q hc
  have hlin :
      (∫⁻ k, ENNReal.ofReal (countPayoff j p q c k) ∂V31.countMeasure j p) =
        ENNReal.ofReal (mean j q c) := by
    rw [lintegral_countMeasure, ← hGm, ← lintegral_ofReal_eq_of_integrable_nonneg hGi
      (hGpos.mono fun _ hg ↦ hg.le), lintegral_gamma_mixture j hp hp1]
    refine tsum_congr fun k ↦ congrArg (_ * ·) ?_
    obtain ⟨hki, hkm⟩ := gammaComponent_mean k hp hq hqj c
    have hkpos := gammaPayoff_ae_pos ((j : ℝ) + k + 1) (1 / p) q hc
    rw [lintegral_ofReal_eq_of_integrable_nonneg hki (hkpos.mono fun _ hg ↦ hg.le), hkm]
  have hXp : 0 ≤ᵐ[V31.countMeasure j p] countPayoff j p q c :=
    ae_of_all _ fun _ ↦ (countPayoff_pos hp hq hqj hc).le
  have hXm := (measurable_countPayoff j p q c).aestronglyMeasurable (μ := V31.countMeasure j p)
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hXm hXp).1 (hlin ▸ ENNReal.ofReal_ne_top), ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hXp hXm, hlin, ENNReal.toReal_ofReal (mean_pos hq hqj hc).le]

/-- The unnormalized estimator at k failures. -/
noncomputable def estimator (j : ℕ) (q c : ℝ) (k : ℕ) : ℝ :=
  c * gammaRatio ((j : ℝ) + k + 1) q

theorem estimator_mean {j : ℕ} {p q c : ℝ} (hp : 0 < p) (hp1 : p < 1) (hq : 0 < q)
    (hqj : q < (j : ℝ) + 1) (hc : 0 < c) :
    Integrable (estimator j q c) (V31.countMeasure j p) ∧
      (∫ k, estimator j q c k ∂V31.countMeasure j p) = p ^ q * mean j q c := by
  obtain ⟨hi, hm⟩ := countPayoff_mean hp hp1 hq hqj hc
  have heq : estimator j q c = fun k ↦ p ^ q * countPayoff j p q c k := by
    funext k
    unfold estimator countPayoff
    field_simp [(Real.rpow_pos_of_pos hp q).ne']
  rw [heq]
  exact ⟨hi.const_mul _, by rw [integral_const_mul, hm]⟩

/-- DeGroot's unbiased estimator, in the Gamma-ratio normalization. -/
theorem estimator_unbiased {j : ℕ} {p q : ℝ} (hp : 0 < p) (hp1 : p < 1) (hq : 0 < q)
    (hqj : q < (j : ℝ) + 1) :
    let c := Gamma ((j : ℝ) + 1) / Gamma ((j : ℝ) + 1 - q)
    Integrable (estimator j q c) (V31.countMeasure j p) ∧
      (∫ k, estimator j q c k ∂V31.countMeasure j p) = p ^ q := by
  dsimp only
  have hG := Gamma_pos_of_pos (hq.trans hqj)
  have hGq := Gamma_pos_of_pos (sub_pos.mpr hqj)
  obtain ⟨hi, hm⟩ := estimator_mean hp hp1 hq hqj (div_pos hG hGq)
  exact ⟨hi, by simpa [mean, gammaRatio, hG.ne', hGq.ne'] using hm⟩

theorem gammaRatio_one {n : ℝ} (hn : 1 < n) : gammaRatio n 1 = 1 / (n - 1) :=
  V31.reciprocal_gamma_ratio hn

theorem countPayoff_one {j : ℕ} (hj : 1 ≤ j) (p c : ℝ) (k : ℕ) :
    countPayoff j p 1 c k = inverseCountPayoff j p c k := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hn : 1 < (j : ℝ) + k + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  simp only [countPayoff, inverseCountPayoff, Real.rpow_one, gammaRatio_one hn, add_sub_cancel_right]
  simp [div_eq_mul_inv, mul_left_comm, mul_comm]

theorem gammaPayoff_one (c x : ℝ) : gammaPayoff 1 c x = c / x := by
  simp [gammaPayoff]

theorem mean_one {j : ℕ} (hj : 1 ≤ j) (c : ℝ) : mean j 1 c = c / j := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  simp [mean, gammaRatio_one (show 1 < (j : ℝ) + 1 by linarith), div_eq_mul_inv]

/-- For integer m, the Gamma ratio is the reciprocal falling factorial of n at trial n+1. -/
theorem gammaRatio_nat (n m : ℕ) (hm : m ≤ n) :
    gammaRatio ((n : ℝ) + 1) m = 1 / (n.descFactorial m : ℝ) := by
  have hs : (n : ℝ) + 1 - m = ((n - m : ℕ) : ℝ) + 1 := by rw [Nat.cast_sub hm]; ring
  have hf : (((n - m).factorial : ℝ) * n.descFactorial m) = n.factorial := by
    exact_mod_cast Nat.factorial_mul_descFactorial hm
  unfold gammaRatio
  rw [hs, Gamma_nat_eq_factorial, Gamma_nat_eq_factorial, ← hf]
  simp [div_eq_mul_inv, (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _) :
    ((n - m).factorial : ℝ) ≠ 0), mul_left_comm]

end Lemmarc.D001.V34A
