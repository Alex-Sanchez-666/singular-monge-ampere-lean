import P21481.ConePackedBall
import P21481.HeightLimit
import P21481.GapMassBound
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


omit [FiniteDimensional ℝ E] in
theorem packed_volume_le (μ : Measure E) [μ.IsAddHaarMeasure] {K : Set E}
    (hf : μ K ≠ ∞) (hc : Convex ℝ K) {z x : E} {r : ℝ}
    (hr : 0 < r) (hi : ball z r ⊆ K) (hx : x ∈ K) :
    ‖x-z‖ / (2*r) * μ.real (ball (0:E) (r/2)) ≤ μ.real K := by
  by_cases he : x = z
  · simp [he,measureReal_nonneg]
  have hp : 0 < ‖x-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  let u := (r / ‖x-z‖) • (x-z)
  have hu : ‖u‖ = r := by
    unfold u
    rw [norm_smul,Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ hp.ne']
  let N := ⌊‖x-z‖ / (2*r)⌋₊ + 1
  let f := fun i : ℕ => ball (z + (i:ℝ) • u) (r/2)
  have hd : Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ) f :=
    fun _ _ _ _ h => packed_ball_disjoint z u r hr hu h
  have hs (i : ℕ) (hi' : i ∈ Finset.range N) : f i ⊆ K := by
    have hn : (i:ℝ) ≤ ‖x-z‖ / (2*r) :=
      (Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hi'))).trans (Nat.floor_le (by positivity))
    unfold f u
    rw [smul_smul]
    apply cone_packed_ball hc hi (hi (mem_ball_self hr)) hx (by positivity)
    rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hp]
    linarith [(le_div_iff₀ (by positivity : 0 < 2*r)).mp hn]
  have hv := measureReal_mono (μ := μ) (iUnion₂_subset hs) hf
  rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_ball)
    (fun i hh => ne_top_of_le_ne_top hf (measure_mono (hs i hh)))] at hv
  have heq (i : ℕ) : μ.real (f i) = μ.real (ball (0:E) (r/2)) := by
    have he' : f i = (fun y => y + -(z + (i:ℝ) • u)) ⁻¹' ball (0:E) (r/2) := by
      ext y
      simp [f,mem_ball,dist_eq_norm,sub_eq_add_neg]
    rw [he',measureReal_def,measure_preimage_add_right,measureReal_def]
  simp only [heq,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hv
  exact (mul_le_mul_of_nonneg_right (show ‖x-z‖ / (2*r) ≤ (N:ℝ) by
    simpa [N] using (Nat.lt_floor_add_one (‖x-z‖ / (2*r))).le) measureReal_nonneg).trans hv

end P21481
