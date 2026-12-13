import Lemmarc.D001.V32.ReciprocalMean

open Filter Set Topology

namespace Lemmarc.D001

/-- The maximum occurs at zero failures. Here the success threshold is `j+1`. -/
theorem inverseCountPayoff_zero (j : ℕ) (p c : ℝ) :
    inverseCountPayoff j p c 0 = c / (p * j) := by
  simp [inverseCountPayoff]

theorem inverseCountPayoff_strictAnti {j : ℕ} (hj : 1 ≤ j) {p c : ℝ}
    (hp : 0 < p) (hc : 0 < c) : StrictAnti (inverseCountPayoff j p c) := by
  intro m n hmn
  have hj' : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hmn' : (m : ℝ) < n := by exact_mod_cast hmn
  exact div_lt_div_of_pos_left hc (by positivity : 0 < p * (j + (m : ℝ)))
    (mul_lt_mul_of_pos_left (add_lt_add_right hmn' _) hp)

theorem inverseCountPayoff_mem_Ioc {j : ℕ} (hj : 1 ≤ j) {p c : ℝ}
    (hp : 0 < p) (hc : 0 < c) (k : ℕ) :
    inverseCountPayoff j p c k ∈ Ioc 0 (c / (p * j)) := by
  refine ⟨inverseCountPayoff_pos hj hp hc, ?_⟩
  rw [← inverseCountPayoff_zero]
  exact (inverseCountPayoff_strictAnti hj hp hc).antitone (Nat.zero_le k)

theorem inverseCountPayoff_tendsto_zero (j : ℕ) (p c : ℝ) :
    Tendsto (inverseCountPayoff j p c) atTop (𝓝 0) := by
  have ht := (tendsto_const_div_atTop_nhds_zero_nat (c / p)).comp
    (tendsto_add_atTop_nat j)
  change Tendsto (fun k : ℕ ↦ c / (p * ((j : ℝ) + k))) atTop (𝓝 0)
  simpa [Function.comp_def, add_comm, div_div] using ht

/-- Consecutive support points bracket every positive value up to the zero-count endpoint. -/
theorem inverseCountPayoff_interval_cover {j : ℕ} {p c x : ℝ}
    (hx : x ∈ Ioc 0 (c / (p * j))) :
    ∃ k, x ∈ Icc (inverseCountPayoff j p c (k+1)) (inverseCountPayoff j p c k) := by
  classical
  let z := inverseCountPayoff j p c
  have hz : x ≤ z 0 := by simpa only [z, inverseCountPayoff_zero] using hx.2
  have hex : ∃ n, z n < x :=
    ((inverseCountPayoff_tendsto_zero j p c).eventually_lt_const hx.1).exists
  have hlow := Nat.find_spec hex
  cases heq : Nat.find hex with
  | zero => rw [heq] at hlow; exact (not_lt_of_ge hz hlow).elim
  | succ k =>
    refine ⟨k, ?_, ?_⟩
    · simpa only [heq] using hlow.le
    · exact le_of_not_gt (Nat.find_min hex (show k < Nat.find hex by omega))

/-- A supporting affine minorant touching every count payoff agrees with the loss on
the entire attainable interval, including its right endpoint. -/
theorem affine_on_Ioc_of_inverseCountPayoff_contact {j : ℕ} (hj : 1 ≤ j) {p c : ℝ}
    (hp : 0 < p) (hc : 0 < c) {L : ℝ → ℝ} (hL : ConvexOn ℝ (Ioi 0) L) {a b : ℝ}
    (hminor : ∀ x ∈ Ioi (0 : ℝ), a * x + b ≤ L x)
    (hcontact : ∀ k, L (inverseCountPayoff j p c k) = a * inverseCountPayoff j p c k + b) :
    ∀ x ∈ Ioc 0 (c / (p * j)), L x = a * x + b := by
  intro x hx
  refine le_antisymm ?_ (hminor x hx.1)
  obtain ⟨k, hk⟩ := inverseCountPayoff_interval_cover hx
  obtain ⟨s, t, hs, ht, hst, hxst⟩ := (Convex.mem_Icc (hk.1.trans hk.2)).mp hk
  have hconv := hL.2 (x := inverseCountPayoff j p c (k+1)) (y := inverseCountPayoff j p c k)
    (inverseCountPayoff_pos (k := k+1) hj hp hc)
    (inverseCountPayoff_pos (k := k) hj hp hc) hs ht hst
  simp only [smul_eq_mul, hxst, hcontact] at hconv
  calc
    L x ≤ s * (a * inverseCountPayoff j p c (k+1) + b) +
        t * (a * inverseCountPayoff j p c k + b) := hconv
    _ = a*x+b := by rw [← hxst]; linear_combination b * hst

end Lemmarc.D001
