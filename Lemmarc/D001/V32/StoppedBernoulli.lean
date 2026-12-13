import Lemmarc.D001.V31.CountMixture
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Data.Finset.Powerset

open MeasureTheory ProbabilityTheory Set Finset
open _root_.Lemmarc.D001.V31
open scoped ENNReal BigOperators unitInterval

namespace Lemmarc.D001

private def trialProbability (p : ℝ) : I :=
  ⟨max 0 (min p 1), le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

/-- The law of a single observation, with `true` denoting success. -/
noncomputable def bernoulliTrial (p : ℝ) : Measure Bool :=
  bernoulliMeasure true false (trialProbability p)

instance (p : ℝ) : IsProbabilityMeasure (bernoulliTrial p) := by
  unfold bernoulliTrial
  infer_instance

theorem bernoulliTrial_singleton {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    bernoulliTrial p {b} = ENNReal.ofReal (if b then p else 1 - p) := by
  cases b with
  | false =>
    rw [bernoulliTrial, bernoulliMeasure_apply_of_notMem_of_mem _
      (measurableSet_singleton _) (by simp) (by simp)]
    simp [trialProbability, min_eq_left hp1, max_eq_right hp, ENNReal.coe_nnreal_eq]
  | true =>
    rw [bernoulliTrial, bernoulliMeasure_apply_of_mem_of_notMem _
      (measurableSet_singleton _) (by simp) (by simp)]
    simp [trialProbability, min_eq_left hp1, max_eq_right hp, ENNReal.coe_nnreal_eq]

/-- The product law of the Bernoulli observations, with zero-based coordinates. -/
noncomputable def bernoulliPathMeasure (p : ℝ) : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ ↦ bernoulliTrial p

instance (p : ℝ) : IsProbabilityMeasure (bernoulliPathMeasure p) := by
  unfold bernoulliPathMeasure
  infer_instance

theorem bernoulliPath_coordinate (p : ℝ) (i : ℕ) :
    (bernoulliPathMeasure p).map (fun ω ↦ ω i) = bernoulliTrial p :=
  Measure.infinitePi_map_eval _ i

theorem bernoulliPath_independent (p : ℝ) :
    iIndepFun (fun (i : ℕ) (ω : ℕ → Bool) ↦ ω i) (bernoulliPathMeasure p) := by
  exact iIndepFun_infinitePi (X := fun _ (b : Bool) ↦ b) (fun _ ↦ measurable_id)

/-- Successful observations strictly before coordinate `n`. -/
def prefixSuccesses (ω : ℕ → Bool) (n : ℕ) : Finset ℕ :=
  (range n).filter (fun i ↦ ω i = true)

theorem prefixSuccesses_mono (ω : ℕ → Bool) :
    Monotone (prefixSuccesses ω) := by
  intro n m hnm i hi
  simp only [prefixSuccesses, mem_filter, Finset.mem_range] at hi ⊢
  exact ⟨hi.1.trans_le hnm, hi.2⟩

theorem card_prefixSuccesses_succ (ω : ℕ → Bool) (n : ℕ) :
    (prefixSuccesses ω (n + 1)).card =
      (prefixSuccesses ω n).card + (if ω n then 1 else 0) := by
  cases h : ω n <;> simp [prefixSuccesses, range_add_one, filter_insert, h]

/-- Stopping at the successful trial with zero-based index `j + k`, after
`j` earlier successes and `k` failures. -/
def stopsAfterFailures (j k : ℕ) : Set (ℕ → Bool) :=
  {ω | (prefixSuccesses ω (j + k)).card = j ∧ ω (j + k) = true}

/-- The `j+1`st success occurs at trial `n+1` exactly when the first `n`
trials have `j` successes and the last trial is successful. -/
theorem first_reaches_threshold_iff (ω : ℕ → Bool) (j n : ℕ) :
    ((∀ m ≤ n, (prefixSuccesses ω m).card < j + 1) ∧
      j + 1 ≤ (prefixSuccesses ω (n + 1)).card) ↔
    (prefixSuccesses ω n).card = j ∧ ω n = true := by
  rw [card_prefixSuccesses_succ]
  constructor
  · rintro ⟨hprior, hnow⟩
    have hn := hprior n le_rfl
    cases h : ω n <;> simp [h] at hnow ⊢ <;> omega
  · rintro ⟨hn, hs⟩
    exact ⟨fun m hm ↦ (Finset.card_le_card (prefixSuccesses_mono ω hm)).trans_lt
      (hn ▸ Nat.lt_succ_self j), by simp [hn, hs]⟩

theorem stopsAfterFailures_first (ω : ℕ → Bool) (j k : ℕ) :
    ω ∈ stopsAfterFailures j k ↔
      (∀ m ≤ j + k, (prefixSuccesses ω m).card < j + 1) ∧
        j + 1 ≤ (prefixSuccesses ω (j + k + 1)).card :=
  (first_reaches_threshold_iff ω j (j + k)).symm

theorem threshold_support (ω : ℕ → Bool) {j n : ℕ}
    (h : j + 1 ≤ (prefixSuccesses ω n).card) : j + 1 ≤ n :=
  h.trans (by simpa [prefixSuccesses] using
    Finset.card_filter_le (range n) (fun i ↦ ω i = true))

theorem stopsAfterFailures_disjoint (j : ℕ) :
    Pairwise (fun a b ↦ Disjoint (stopsAfterFailures j a) (stopsAfterFailures j b)) := by
  intro a b hab
  rw [Set.disjoint_left]
  intro ω ha hb
  have ha := (stopsAfterFailures_first ω j a).mp ha
  have hb := (stopsAfterFailures_first ω j b).mp hb
  rcases lt_or_gt_of_ne hab with h | h
  · exact (hb.1 (j + a + 1) (by omega)).not_ge ha.2
  · exact (ha.1 (j + b + 1) (by omega)).not_ge hb.2

private def histories (j k : ℕ) : Finset (Finset ℕ) :=
  (range (j + k)).powersetCard j

private def historyCylinder (n : ℕ) (s : Finset ℕ) : Set (ℕ → Bool) :=
  Set.pi (Finset.range (n + 1) : Finset ℕ) fun i ↦ {(decide (i ∈ insert n s) : Bool)}

private theorem measurableSet_historyCylinder (n : ℕ) (s : Finset ℕ) :
    MeasurableSet (historyCylinder n s) :=
  MeasurableSet.pi (range (n + 1)).countable_toSet (fun _ _ ↦ measurableSet_singleton _)

private theorem mem_historyCylinder_iff (ω : ℕ → Bool) (n : ℕ) {s : Finset ℕ}
    (hs : s ⊆ range n) :
    ω ∈ historyCylinder n s ↔ prefixSuccesses ω n = s ∧ ω n = true := by
  simp only [historyCylinder, Set.mem_pi, Finset.mem_coe, Finset.mem_range, mem_singleton_iff]
  constructor
  · intro h
    refine ⟨?_, by simpa using h n (by omega)⟩
    ext i
    simp only [prefixSuccesses, mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hi, hi'⟩
      have hh := h i (by omega)
      simpa [hi', Nat.ne_of_lt hi, eq_comm (a := true)] using hh
    · intro hi
      have hir := Finset.mem_range.mp (hs hi)
      exact ⟨hir, by simpa [hi] using h i (by omega)⟩
  · rintro ⟨heq, hn⟩ i hi
    by_cases hin : i = n
    · subst i
      simp [hn]
    have hil : i < n := by omega
    have he : i ∈ s ↔ ω i = true := by
      rw [← heq]
      simp [prefixSuccesses, hil]
    cases h : ω i <;> simp [hin, he, h]

private theorem stopsAfterFailures_iUnion (j k : ℕ) :
    stopsAfterFailures j k = ⋃ s : ↥(histories j k), historyCylinder (j + k) s := by
  ext ω
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨hc, hf⟩
    have hs : prefixSuccesses ω (j + k) ⊆ range (j + k) := filter_subset _ _
    refine ⟨⟨_, mem_powersetCard.mpr ⟨hs, hc⟩⟩, (mem_historyCylinder_iff ω _ hs).mpr ⟨rfl, hf⟩⟩
  · rintro ⟨s, h⟩
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp s.2
    obtain ⟨hp, hf⟩ := (mem_historyCylinder_iff ω _ hs).mp h
    exact ⟨hp ▸ hc, hf⟩

theorem measurableSet_stopsAfterFailures (j k : ℕ) :
    MeasurableSet (stopsAfterFailures j k) := by
  rw [stopsAfterFailures_iUnion]
  exact MeasurableSet.iUnion fun s ↦ measurableSet_historyCylinder _ s

private theorem historyCylinder_disjoint (j k : ℕ) :
    Pairwise (fun s t : ↥(histories j k) ↦
      Disjoint (historyCylinder (j + k) s) (historyCylinder (j + k) t)) := by
  intro s t hst
  rw [Set.disjoint_left]
  intro ω hs ht
  have hss := (mem_powersetCard.mp s.2).1
  have htt := (mem_powersetCard.mp t.2).1
  exact hst (Subtype.ext (((mem_historyCylinder_iff ω _ hss).mp hs).1.symm.trans
    ((mem_historyCylinder_iff ω _ htt).mp ht).1))

private theorem historyCylinder_measure (j k : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hp1 : p ≤ 1) {s : Finset ℕ} (hs : s ∈ histories j k) :
    bernoulliPathMeasure p (historyCylinder (j + k) s) =
      ENNReal.ofReal (p ^ (j + 1) * (1 - p) ^ k) := by
  let n := j + k
  let successes := insert n s
  obtain ⟨hsub, hc⟩ := mem_powersetCard.mp hs
  have hn : n ∉ s := fun h ↦ by simpa [n] using hsub h
  have hss : successes ⊆ range (n + 1) := by
    rw [range_add_one]
    exact Finset.insert_subset_insert n hsub
  have hcard : successes.card = j + 1 := by
    simp [successes, card_insert_of_notMem hn, hc]
  have hfilter : (range (n + 1)).filter (fun i ↦ i ∈ successes) = successes :=
    by rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hss]
  have hrest : ((range (n + 1)).filter (fun i ↦ i ∉ successes)).card = k := by
    rw [Finset.filter_notMem_eq_sdiff, Finset.card_sdiff_of_subset hss, card_range, hcard]
    dsimp [n]
    omega
  rw [bernoulliPathMeasure, historyCylinder, Measure.infinitePi_pi _
    (fun _ _ ↦ measurableSet_singleton _)]
  change (∏ i ∈ range (n + 1), bernoulliTrial p {decide (i ∈ successes)}) = _
  simp only [bernoulliTrial_singleton hp hp1]
  rw [← prod_filter_mul_prod_filter_not (p := fun i ↦ i ∈ successes)]
  have hsuccess :
      (∏ i ∈ (range (n + 1)).filter (fun i ↦ i ∈ successes),
        ENNReal.ofReal (if decide (i ∈ successes) then p else 1 - p)) =
          ENNReal.ofReal p ^ (j + 1) := by
    calc
      _ = ENNReal.ofReal p ^ ((range (n + 1)).filter (fun i ↦ i ∈ successes)).card :=
        prod_eq_pow_card fun i hi ↦ by simp [(mem_filter.mp hi).2]
      _ = _ := by rw [hfilter, hcard]
  have hfailure :
      (∏ i ∈ (range (n + 1)).filter (fun i ↦ i ∉ successes),
        ENNReal.ofReal (if decide (i ∈ successes) then p else 1 - p)) =
          ENNReal.ofReal (1 - p) ^ k := by
    rw [← hrest]
    exact prod_eq_pow_card fun i hi ↦ by simp [(mem_filter.mp hi).2]
  rw [hsuccess, hfailure, ← ENNReal.ofReal_pow hp, ← ENNReal.ofReal_pow (sub_nonneg.mpr hp1),
    ← ENNReal.ofReal_mul (pow_nonneg hp _)]

theorem stopsAfterFailures_measure (j k : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliPathMeasure p (stopsAfterFailures j k) = ENNReal.ofReal (countWeight j p k) := by
  rw [stopsAfterFailures_iUnion, measure_iUnion (historyCylinder_disjoint j k)
    (fun s ↦ measurableSet_historyCylinder _ s)]
  have hatom (s : ↥(histories j k)) :=
    historyCylinder_measure j k hp hp1 s.property
  simp_rw [hatom]
  rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe,
    histories, card_powersetCard, card_range, Nat.add_comm j k, countWeight]
  rw [mul_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

theorem stopsAfterFailures_ae (j : ℕ) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    ∀ᵐ ω ∂bernoulliPathMeasure p, ∃ k, ω ∈ stopsAfterFailures j k := by
  simp_rw [← Set.mem_iUnion]
  change (⋃ k, stopsAfterFailures j k) ∈ ae (bernoulliPathMeasure p)
  rw [mem_ae_iff_prob_eq_one (.iUnion (measurableSet_stopsAfterFailures j)),
    measure_iUnion (stopsAfterFailures_disjoint j) (measurableSet_stopsAfterFailures j)]
  simp_rw [stopsAfterFailures_measure j _ hp.le hp1.le]
  have hw := countWeight_hasSum j hp hp1
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ (countWeight_pos j k hp hp1).le) hw.summable,
    hw.tsum_eq, ENNReal.ofReal_one]

/-- The number of failures before the threshold success. On nonterminating
paths the function has the default value zero. Those paths have measure zero. -/
noncomputable def stoppedFailures (j : ℕ) (ω : ℕ → Bool) : ℕ := by
  classical
  exact if h : ∃ k, ω ∈ stopsAfterFailures j k then Nat.find h else 0

theorem stoppedFailures_eq_of_mem {j k : ℕ} {ω : ℕ → Bool}
    (h : ω ∈ stopsAfterFailures j k) : stoppedFailures j ω = k := by
  classical
  have hex : ∃ i, ω ∈ stopsAfterFailures j i := ⟨k, h⟩
  rw [stoppedFailures, dite_eq_left hex]
  by_contra hne
  exact Set.disjoint_left.mp (stopsAfterFailures_disjoint j hne) (Nat.find_spec hex) h

theorem stoppedFailures_ae (j : ℕ) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    ∀ᵐ ω ∂bernoulliPathMeasure p, ω ∈ stopsAfterFailures j (stoppedFailures j ω) :=
  (stopsAfterFailures_ae j hp hp1).mono fun _ ⟨_, h⟩ ↦ stoppedFailures_eq_of_mem h ▸ h

theorem measurable_stoppedFailures (j : ℕ) : Measurable (stoppedFailures j) := by
  classical
  refine measurable_to_countable' fun k ↦ ?_
  have heq : stoppedFailures j ⁻¹' {k} =
      stopsAfterFailures j k ∪ (if k = 0 then (⋃ i, stopsAfterFailures j i)ᶜ else ∅) := by
    ext ω
    by_cases h : ∃ i, ω ∈ stopsAfterFailures j i
    · obtain ⟨i, hi⟩ := h
      have hn : ¬∀ i, ω ∉ stopsAfterFailures j i := fun hall ↦ hall i hi
      have hiff : (i = k) ↔ ω ∈ stopsAfterFailures j k :=
        ⟨fun h ↦ h ▸ hi, fun hk ↦ (stoppedFailures_eq_of_mem hi).symm.trans
          (stoppedFailures_eq_of_mem hk)⟩
      by_cases hk0 : k = 0
      · rw [ite_eq_left hk0]
        simpa [stoppedFailures_eq_of_mem hi, hn] using hiff
      · simpa [stoppedFailures_eq_of_mem hi, hk0] using hiff
    · have hall (i : ℕ) : ω ∉ stopsAfterFailures j i := fun hi ↦ h ⟨i, hi⟩
      by_cases hk0 : k = 0 <;> simp [stoppedFailures, hall, hk0, eq_comm (a := 0)]
  rw [heq]
  apply MeasurableSet.union (measurableSet_stopsAfterFailures j k)
  split_ifs
  · exact (MeasurableSet.iUnion (measurableSet_stopsAfterFailures j)).compl
  · exact MeasurableSet.empty

theorem stoppedFailures_map (j : ℕ) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    (bernoulliPathMeasure p).map (stoppedFailures j) = countMeasure j p := by
  apply Measure.ext_of_singleton
  intro k
  rw [Measure.map_apply (measurable_stoppedFailures j) (measurableSet_singleton _),
    countMeasure_singleton, ← stopsAfterFailures_measure j k hp.le hp1.le]
  apply measure_congr
  filter_upwards [stoppedFailures_ae j hp hp1] with ω h
  exact ⟨fun he ↦ (Set.mem_singleton_iff.mp he) ▸ h, fun hk ↦
    Set.mem_singleton_iff.mpr (stoppedFailures_eq_of_mem hk)⟩

/-- The one-based trial index of the threshold success, almost surely. -/
noncomputable def stoppedTrials (j : ℕ) (ω : ℕ → Bool) : ℕ :=
  j + 1 + stoppedFailures j ω

theorem measurable_stoppedTrials (j : ℕ) : Measurable (stoppedTrials j) :=
  (measurable_of_countable (fun k : ℕ ↦ j + 1 + k)).comp (measurable_stoppedFailures j)

theorem stoppedTrials_support (j : ℕ) (ω : ℕ → Bool) : j + 1 ≤ stoppedTrials j ω := by
  simp [stoppedTrials]

theorem stoppedTrials_ae (j : ℕ) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    ∀ᵐ ω ∂bernoulliPathMeasure p,
      (∀ m < stoppedTrials j ω, (prefixSuccesses ω m).card < j + 1) ∧
        j + 1 ≤ (prefixSuccesses ω (stoppedTrials j ω)).card := by
  filter_upwards [stoppedFailures_ae j hp hp1] with ω h
  have he := (stopsAfterFailures_first ω j (stoppedFailures j ω)).mp h
  rw [stoppedTrials, show j + 1 + stoppedFailures j ω = j + stoppedFailures j ω + 1 by omega]
  exact ⟨fun m hm ↦ he.1 m (by omega), he.2⟩

theorem stoppedTrials_measure (j n : ℕ) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    bernoulliPathMeasure p {ω | stoppedTrials j ω = n} =
      if j + 1 ≤ n then
        ENNReal.ofReal (((n - 1).choose j : ℝ) * p ^ (j + 1) * (1 - p) ^ (n - (j + 1)))
      else 0 := by
  by_cases hn : j + 1 ≤ n
  · let k := n - (j + 1)
    have he : {ω | stoppedTrials j ω = n} = stoppedFailures j ⁻¹' {k} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, stoppedTrials]
      dsimp [k]
      omega
    rw [he, ← Measure.map_apply (measurable_stoppedFailures j) (measurableSet_singleton _),
      stoppedFailures_map j hp hp1, countMeasure_singleton, ite_eq_left hn, countWeight]
    rw [show k + j = n - 1 by dsimp [k]; omega]
  · rw [ite_eq_right hn, show {ω | stoppedTrials j ω = n} = ∅ by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h ↦ hn (h ▸ stoppedTrials_support j ω)]
    exact measure_empty

end Lemmarc.D001
