import Lemmarc.D001.V32.ReciprocalMean

open MeasureTheory Set
open scoped ENNReal

namespace Lemmarc.D001.V34A

/-- Spread the mass of failure count k uniformly over [kp,(k+1)p).
Any nonnegative extended test retains its exact integral. -/
theorem histogram_lintegral (j : ℕ) {p : ℝ} (hp : 0 < p) (F : ℕ → ℝ≥0∞) :
    (∫⁻ k, F k ∂V31.countMeasure j p) =
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (V31.countWeight j p ⌊x / p⌋₊ / p) * F ⌊x / p⌋₊ := by
  let cell (k : ℕ) := Ico ((k : ℝ) * p) (((k : ℝ) + 1) * p)
  have hcell {k : ℕ} {x : ℝ} (hx : x ∈ cell k) : ⌊x / p⌋₊ = k := by
    have hx₀ : 0 ≤ x := (mul_nonneg (Nat.cast_nonneg k) hp.le).trans hx.1
    exact (Nat.floor_eq_iff (div_nonneg hx₀ hp.le)).2
      ⟨(le_div_iff₀ hp).2 hx.1, (div_lt_iff₀ hp).2 hx.2⟩
  have hcover : (⋃ k, cell k) = Ici 0 := by
    ext x
    constructor
    · intro hx
      obtain ⟨k, hk⟩ := mem_iUnion.mp hx
      exact (mul_nonneg (Nat.cast_nonneg k) hp.le).trans hk.1
    · intro hx
      exact mem_iUnion.mpr ⟨⌊x / p⌋₊, (le_div_iff₀ hp).1 (Nat.floor_le (div_nonneg hx hp.le)),
        (div_lt_iff₀ hp).1 (Nat.lt_floor_add_one _)⟩
  have hdisj : Pairwise (fun k n ↦ Disjoint (cell k) (cell n)) := by
    intro k n hkn
    exact disjoint_left.mpr fun _ hk hn ↦ hkn ((hcell hk).symm.trans (hcell hn))
  rw [lintegral_countMeasure, restrict_Ioi_eq_restrict_Ici, ← hcover,
    lintegral_iUnion (fun _ ↦ measurableSet_Ico) hdisj]
  refine tsum_congr fun k ↦ ?_
  let w := V31.countWeight j p k
  have hg : (∫⁻ x in cell k, ENNReal.ofReal (V31.countWeight j p ⌊x / p⌋₊ / p) * F ⌊x / p⌋₊) =
      ∫⁻ _ in cell k, ENNReal.ofReal (w / p) * F k :=
    setLIntegral_congr_fun measurableSet_Ico (fun x hx ↦ by rw [hcell hx])
  rw [hg, setLIntegral_const]
  dsimp only [cell]
  rw [Real.volume_Ico, show ((k : ℝ) + 1) * p - k * p = p by ring]
  rw [mul_right_comm, ← ENNReal.ofReal_mul' hp.le, div_mul_cancel₀ w hp.ne']

end Lemmarc.D001.V34A
