import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
open MeasureTheory Metric Set
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The part of K that exits K after one translation by v. -/
def exitLayer (K : Set E) (v : E) : Set E := K \ ((fun x => x + v) ⁻¹' K)

theorem exit_disjoint {K : Set E} (hc : Convex ℝ K) (v : E)
    {i j : ℕ} (hij : i < j) (x : E)
    (hi : x + (i:ℝ) • v ∈ exitLayer K v) (hj : x + (j:ℝ) • v ∈ K) : False := by
  have h : (i:ℝ) + 1 ≤ (j:ℝ) := by exact_mod_cast hij
  have hp : 0 < (j:ℝ) - i := by linarith
  have ht : 1 / ((j:ℝ)-i) ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_one hp).mpr (by linarith)⟩
  apply hi.2
  change x + (i:ℝ) • v + v ∈ K
  have hs := hc.add_smul_sub_mem hi.1 hj ht
  rw [add_sub_add_left_eq_sub, ← sub_smul, smul_smul, one_div,
    inv_mul_cancel₀ hp.ne', one_smul] at hs
  exact hs

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Packing translated copies controls boundary volume without differentiating
a conjugate or integrating along chords. -/
theorem exit_volume_scaled (μ : Measure E) [μ.IsAddHaarMeasure] {K : Set E} (hc : Convex ℝ K)
    (hm : MeasurableSet K) {R t : ℝ} (hb : K ⊆ closedBall 0 R)
    (ht : 0 < t) {L B : ℝ} (hL : 0 < L) (hB : 0 ≤ B) {v : E} (hv : ‖v‖ ≤ B*t) :
    L * μ.real (exitLayer K v) ≤ t * μ.real (closedBall (0:E) (R+B*L)) := by
  let S := exitLayer K v
  let N := ⌊L/t⌋₊ + 1
  let f (i : ℕ) := (fun x : E => x + (i:ℝ) • v) ⁻¹' S
  have hS : MeasurableSet S := hm.diff (hm.preimage (measurable_id.add_const v))
  have hdis : (Finset.range N : Set ℕ).PairwiseDisjoint f := by
    rw [pairwiseDisjoint_iff]
    rintro i _ j _ ⟨x,hi,hj⟩
    rcases lt_trichotomy i j with h|h|h
    · exact (exit_disjoint hc v h x hi hj.1).elim
    · exact h
    exact (exit_disjoint hc v h x hj hi.1).elim
  have hsub (i : ℕ) (hi : i ∈ Finset.range N) : f i ⊆ closedBall 0 (R+B*L) := by
    intro x hx
    have hle : (i:ℝ) ≤ L/t := by
      have hnat : i ≤ ⌊L/t⌋₊ := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le (by positivity))
    have hx' : x + (i:ℝ) • v ∈ K := hx.1
    have hn : ‖x + (i:ℝ) • v‖ ≤ R := by simpa using hb hx'
    have hstep : ‖(i:ℝ) • v‖ ≤ B*L := by
      rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
      nlinarith [mul_le_mul_of_nonneg_left ((le_div_iff₀ ht).mp hle) hB, mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg i)]
    rw [mem_closedBall, dist_zero_right]
    exact (by simpa using norm_sub_le (x + (i:ℝ) • v) ((i:ℝ) • v) :
      ‖x‖ ≤ ‖x + (i:ℝ) • v‖ + ‖(i:ℝ) • v‖).trans (add_le_add hn hstep)
  have hvol := measureReal_mono (μ := μ) (iUnion₂_subset hsub) measure_closedBall_lt_top.ne
  rw [measureReal_biUnion_finset hdis
    (fun i _ => hS.preimage (measurable_id.add_const _))
    (fun i hi => (measure_mono (hsub i hi) |>.trans_lt measure_closedBall_lt_top).ne)] at hvol
  have hval (i : ℕ) : μ.real (f i) = μ.real S := by
    simp only [f, measureReal_def, measure_preimage_add_right]
  simp only [hval, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hvol
  have hN : L/t ≤ (N:ℝ) := by simpa [N] using (Nat.lt_floor_add_one (L/t)).le
  have hNt := (div_le_iff₀ ht).mp hN
  change L * μ.real S ≤ _
  nlinarith [mul_le_mul_of_nonneg_left hvol ht.le,
    mul_le_mul_of_nonneg_right hNt (measureReal_nonneg (μ := μ) (s := S))]
theorem exit_volume (μ : Measure E) [μ.IsAddHaarMeasure] {K : Set E} (hc : Convex ℝ K)
    (hm : MeasurableSet K) {R t : ℝ} (hb : K ⊆ closedBall 0 R)
    (ht : 0 < t) {v : E} (hv : ‖v‖ ≤ 2*t) :
    μ.real (exitLayer K v) ≤ t * μ.real (closedBall (0:E) (R+2)) := by
  simpa using exit_volume_scaled μ hc hm hb ht (L:=1) (by norm_num) (by norm_num) hv
end P21481
