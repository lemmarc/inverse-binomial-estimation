import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Lemmarc.D001.V34A.Moments

open Filter Set Topology Real Real.BohrMollerup

namespace Lemmarc.D001.V34A

private theorem logGammaSeq_eq (a : ℝ) (ha : 0 < a) (k : ℕ) :
    logGammaSeq a k = a * log k + log k.factorial - log (Gamma (a + k + 1)) + log (Gamma a) := by
  have hf {y : ℝ} (hy : 0 < y) :
      (log ∘ Gamma) (y + 1) = (log ∘ Gamma) y + log y := by
    simp only [Function.comp_apply, Gamma_add_one hy.ne', log_mul hy.ne' (Gamma_pos_of_pos hy).ne']
    ring
  have H := f_add_nat_eq (f := log ∘ Gamma) (@hf) ha (k + 1)
  simp only [Function.comp_apply, Nat.cast_add_one, ← add_assoc] at H
  rw [logGammaSeq, H]
  ring

/-- Euler's logarithmic Gamma limit at two positive shapes gives the normalized ratio. -/
theorem tendsto_scaled_gammaRatio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (b - a) * (Gamma (a + k) / Gamma (b + k)))
      atTop (𝓝 1) := by
  have hlog := ((tendsto_log_gamma hb).sub (tendsto_log_gamma ha)).add_const
    (log (Gamma a) - log (Gamma b))
  have hlim : Tendsto (fun k : ℕ ↦ (b - a) * log k + (log (Gamma (a + k + 1)) - log (Gamma (b + k + 1))))
      atTop (𝓝 0) := by
    convert hlog using 1
    · ext k
      simp only [logGammaSeq_eq a ha, logGammaSeq_eq b hb]
      ring
    · congr 1
      ring
  have hshift : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (b - a) * (Gamma (a + k + 1) / Gamma (b + k + 1)))
      atTop (𝓝 1) := by
    have ht := continuous_exp.continuousAt.tendsto.comp hlim
    rw [exp_zero] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    simp only [Function.comp_apply, exp_add, exp_sub, exp_log (Gamma_pos_of_pos
      (by positivity : 0 < a + k + 1)), exp_log (Gamma_pos_of_pos (by positivity : 0 < b + k + 1))]
    rw [rpow_def_of_pos (Nat.cast_pos.mpr hk), mul_comm (log _)]
  have hquot : Tendsto (fun k : ℕ ↦ (b + k) / (a + k)) atTop (𝓝 1) := by
    simpa using tendsto_add_mul_div_add_mul_atTop_nhds b a (1 : ℝ) (d := 1) one_ne_zero
  have ht := hshift.mul hquot
  rw [mul_one] at ht
  refine ht.congr (fun k ↦ ?_)
  have hA : 0 < a + (k : ℝ) := by positivity
  have hB : 0 < b + (k : ℝ) := by positivity
  simp only [Gamma_add_one hA.ne', Gamma_add_one hB.ne']
  field_simp

/-- Specialization of the two-shape asymptotic to the estimator's failure-count index. -/
theorem tendsto_scaled_estimatorRatio {j : ℕ} {q : ℝ} (hqj : q < (j : ℝ) + 1) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ q * gammaRatio ((j : ℝ) + k + 1) q) atTop (𝓝 1) := by
  have ht := tendsto_scaled_gammaRatio (sub_pos.mpr hqj) (show 0 < (j : ℝ) + 1 by positivity)
  convert ht using 1
  ext k
  unfold gammaRatio
  congr 2 <;> ring_nf

theorem countPayoff_tendsto_zero {j : ℕ} (p : ℝ) {q : ℝ} (c : ℝ)
    (hq : 0 < q) (hqj : q < (j : ℝ) + 1) :
    Tendsto (countPayoff j p q c) atTop (𝓝 0) := by
  have hinv := (tendsto_rpow_neg_atTop hq).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht := (((tendsto_scaled_estimatorRatio hqj).mul hinv).const_mul c).div_const (p ^ q)
  simp only [mul_zero, zero_div] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  simp only [Function.comp_apply, Real.rpow_neg hk'.le, countPayoff]
  field_simp

theorem countPayoff_zero (j : ℕ) (p q c : ℝ) : countPayoff j p q c 0 = mean j q c / p ^ q := by
  simp [countPayoff, mean]

/-- Gamma recurrence written without division by the payoff. -/
theorem countPayoff_succ {j : ℕ} (p : ℝ) {q : ℝ} (c : ℝ) (k : ℕ) (hq : 0 < q)
    (hqj : q < (j : ℝ) + 1) :
    countPayoff j p q c (k + 1) = countPayoff j p q c k *
      (((j : ℝ) + k + 1 - q) / ((j : ℝ) + k + 1)) := by
  let n := (j : ℝ) + k + 1
  have hnq : 0 < n - q := by dsimp [n]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hn : 0 < n := by linarith
  unfold countPayoff gammaRatio
  rw [Nat.cast_add_one, show (j : ℝ) + (k + 1) + 1 = n + 1 by dsimp [n]; ring,
    show n + 1 - q = (n - q)+1 by ring, Gamma_add_one hnq.ne', Gamma_add_one hn.ne']
  change c * ((n - q) * Gamma (n - q) / (n * Gamma n)) / p ^ q =
    c * (Gamma (n - q) / Gamma n) / p ^ q * ((n - q) / n)
  ring_nf

theorem countPayoff_strictAnti {j : ℕ} {p q c : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hqj : q < (j : ℝ) + 1) (hc : 0 < c) : StrictAnti (countPayoff j p q c) := by
  apply strictAnti_nat_of_succ_lt
  intro k
  rw [countPayoff_succ p c k hq hqj]
  exact mul_lt_of_lt_one_right (countPayoff_pos hp hq hqj hc)
    ((div_lt_one (by positivity)).mpr (sub_lt_self _ hq))

theorem countPayoff_mem_Ioc {j : ℕ} {p q c : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hqj : q < (j : ℝ) + 1) (hc : 0 < c) (k : ℕ) :
    countPayoff j p q c k ∈ Ioc 0 (mean j q c / p ^ q) := by
  refine ⟨countPayoff_pos hp hq hqj hc, ?_⟩
  rw [← countPayoff_zero]
  exact (countPayoff_strictAnti hp hq hqj hc).antitone (Nat.zero_le k)

/-- Consecutive support points bracket every positive value up to the zero-count endpoint. -/
theorem countPayoff_interval_cover {j : ℕ} {p q c x : ℝ} (hq : 0 < q) (hqj : q < (j : ℝ) + 1)
    (hx : x ∈ Ioc 0 (mean j q c / p ^ q)) :
    ∃ k, x ∈ Icc (countPayoff j p q c (k + 1)) (countPayoff j p q c k) := by
  classical
  let z := countPayoff j p q c
  have hz : x ≤ z 0 := by simpa only [z, countPayoff_zero] using hx.2
  have hex : ∃ n, z n < x :=
    ((countPayoff_tendsto_zero p c hq hqj).eventually_lt_const hx.1).exists
  have hlow := Nat.find_spec hex
  cases heq : Nat.find hex with
  | zero => rw [heq] at hlow; exact (not_lt_of_ge hz hlow).elim
  | succ k =>
    refine ⟨k, ?_, ?_⟩
    · simpa only [heq] using hlow.le
    · exact le_of_not_gt (Nat.find_min hex (show k < Nat.find hex by omega))

/-- The union of the consecutive closed support intervals has an open zero endpoint. -/
theorem iUnion_countPayoff_intervals {j : ℕ} {p q c : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hqj : q < (j : ℝ) + 1) (hc : 0 < c) :
    (⋃ k : ℕ, Icc (countPayoff j p q c (k + 1)) (countPayoff j p q c k)) =
      Ioc 0 (mean j q c / p ^ q) := by
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨k, hlo, hhi⟩
    exact ⟨(countPayoff_pos hp hq hqj hc).trans_le hlo,
      hhi.trans (countPayoff_mem_Ioc hp hq hqj hc k).2⟩
  · exact countPayoff_interval_cover hq hqj

/-- A supporting affine minorant touching every count payoff agrees with the loss on
the entire attainable interval, including its right endpoint. -/
theorem affine_on_Ioc_of_countPayoff_contact {j : ℕ} {p q c : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hqj : q < (j : ℝ) + 1) (hc : 0 < c) {L : ℝ → ℝ} (hL : ConvexOn ℝ (Ioi 0) L) {a b : ℝ}
    (hminor : ∀ x ∈ Ioi (0 : ℝ), a * x + b ≤ L x)
    (hcontact : ∀ k, L (countPayoff j p q c k) = a * countPayoff j p q c k + b) :
    ∀ x ∈ Ioc 0 (mean j q c / p ^ q), L x = a * x + b := by
  intro x hx
  refine le_antisymm ?_ (hminor x hx.1)
  obtain ⟨k, hk⟩ := countPayoff_interval_cover hq hqj hx
  obtain ⟨s, t, hs, ht, hst, hxst⟩ := (Convex.mem_Icc (hk.1.trans hk.2)).mp hk
  have hconv := hL.2 (x := countPayoff j p q c (k + 1)) (y := countPayoff j p q c k)
    (countPayoff_pos (k := k+1) hp hq hqj hc)
    (countPayoff_pos (k := k) hp hq hqj hc) hs ht hst
  simp only [smul_eq_mul, hxst, hcontact] at hconv
  calc
    L x ≤ s * (a * countPayoff j p q c (k + 1) + b) +
        t * (a * countPayoff j p q c k + b) := hconv
    _ = a*x+b := by rw [← hxst]; linear_combination b * hst

end Lemmarc.D001.V34A
