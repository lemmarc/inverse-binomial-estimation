import Lemmarc.D001.V34A.Support

open Filter Set Topology Real ProbabilityTheory

namespace Lemmarc.D001.V34A

private theorem histogram_index_atTop {x : ℝ} (hx : 0 < x) :
    Tendsto (fun p : ℝ ↦ ⌊x / p⌋₊) (𝓝[>] 0) atTop := by
  simpa only [Function.comp_def, div_eq_mul_inv] using
    tendsto_nat_floor_atTop.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop hx)

private theorem histogram_grid_tendsto {x : ℝ} (hx : 0 < x) :
    Tendsto (fun p : ℝ ↦ (⌊x / p⌋₊ : ℝ) * p) (𝓝[>] 0) (𝓝 x) := by
  simpa only [Function.comp_def, div_eq_mul_inv, inv_inv] using
    (tendsto_nat_floor_mul_div_atTop hx.le).comp tendsto_inv_nhdsGT_zero

/-- At a fixed positive location, the histogram payoff converges to the inverse Gamma payoff. -/
theorem histogram_payoff_tendsto {j : ℕ} {c q x : ℝ} (hx : 0 < x) (hq : 0 < q)
    (hqr : q < (j : ℝ) + 1) :
    Tendsto (fun p : ℝ ↦ countPayoff j p q c ⌊x / p⌋₊) (𝓝[>] 0) (𝓝 (gammaPayoff q c x)) := by
  have hindex := histogram_index_atTop hx
  have hnum := ((tendsto_scaled_estimatorRatio hqr).comp hindex).const_mul c
  have hden := (histogram_grid_tendsto hx).rpow_const (p := q) (Or.inr hq.le)
  have ht := hnum.div hden (rpow_pos_of_pos hx q).ne'
  rw [mul_one] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hindex.eventually (eventually_gt_atTop 0)] with p hp hk
  have hp' : 0 < p := hp
  have hk' : 0 < (⌊x / p⌋₊ : ℝ) := Nat.cast_pos.mpr hk
  simp only [Pi.div_apply, Function.comp_apply, mul_rpow hk'.le hp'.le, countPayoff]
  field_simp [(rpow_pos_of_pos hk' q).ne']

/-- The geometric factor in the failure-count mass has exponential limit on each positive grid ray. -/
private theorem histogram_geometric_tendsto {x : ℝ} (hx : 0 < x) :
    Tendsto (fun p : ℝ ↦ (1-p) ^ ⌊x / p⌋₊) (𝓝[>] 0) (𝓝 (exp (-x))) := by
  have hd : HasDerivAt (fun p : ℝ ↦ log (1-p)) (-1) 0 := by
    convert ((hasDerivAt_id (0 : ℝ)).const_sub 1).log (by norm_num) using 1 <;> norm_num
  have hl : Tendsto (fun p : ℝ ↦ p⁻¹ * log (1-p)) (𝓝[>] 0) (𝓝 (-1)) := by
    simpa using hd.tendsto_slope_zero_right
  have hm := (histogram_grid_tendsto hx).mul hl
  rw [mul_neg_one] at hm
  refine (continuous_exp.continuousAt.tendsto.comp hm).congr' ?_
  have hz : Tendsto (fun p : ℝ ↦ p) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hz.eventually_lt_const zero_lt_one] with p hp hp1
  have hp' : 0 < p := hp
  simp only [Function.comp_apply, mul_assoc, ← mul_assoc p p⁻¹, mul_inv_cancel₀ hp'.ne',
    one_mul, exp_nat_mul, exp_log (sub_pos.mpr hp1)]

private theorem histogram_ascFactorial_tendsto (j : ℕ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun p : ℝ ↦ (((⌊x / p⌋₊ + 1).ascFactorial j : ℕ) : ℝ) * p ^ j)
      (𝓝[>] 0) (𝓝 (x ^ j)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hz : Tendsto (fun p : ℝ ↦ p) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hadd := (histogram_grid_tendsto hx).add (hz.const_mul ((j : ℝ) + 1))
    rw [mul_zero, add_zero] at hadd
    rw [pow_succ]
    refine (ih.mul hadd).congr (fun p ↦ ?_)
    simp only [Nat.ascFactorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    ring

/-- The mass per unit grid width tends to the shape-rate Gamma density at each positive point. -/
theorem histogram_density_tendsto (j : ℕ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun p : ℝ ↦ V31.countWeight j p ⌊x / p⌋₊ / p) (𝓝[>] 0)
      (𝓝 (gammaPDFReal ((j : ℝ) + 1) 1 x)) := by
  have ht := ((histogram_ascFactorial_tendsto j hx).div_const (j.factorial : ℝ)).mul
    (histogram_geometric_tendsto hx)
  have hd : gammaPDFReal ((j : ℝ) + 1) 1 x = x ^ j / j.factorial * exp (-x) := by
    simp [gammaPDFReal, hx.le, Gamma_nat_eq_factorial, Real.rpow_natCast, div_eq_mul_inv, mul_comm]
  rw [hd]
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  have hp' : 0 < p := hp
  simp only [Nat.ascFactorial_eq_factorial_mul_choose, Nat.cast_mul, V31.countWeight, pow_succ]
  field_simp [hp'.ne', Nat.cast_ne_zero.mpr j.factorial_ne_zero]

end Lemmarc.D001.V34A
