import P21481.GlobalTubeLower
import P21481.GlobalTubeUpper
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

variable [Nontrivial E] {u : E → ℝ} {θ : E}

/-- Dimension bound for a disk of zero rays of an entire convex limit. -/
theorem global_contact_dimension (K : Submodule ℝ E) (hd : 2 ≤ Module.finrank ℝ E)
    (hc : ConvexOn ℝ univ u) (hn : ∀ z, 0 ≤ u z) {a : ℝ} (ha : 0 < a)
    (hz : ∀ v : K, ‖v‖ ≤ 2*a → ∀ t : ℝ, 0 ≤ t → u (t • (θ + (v:E))) = 0)
    {m : ℝ} (hm : 0 < m) (hl : ∀ A : Set E, IsCompact A →
      ENNReal.ofReal m * singularRadialMeasure μ A ≤ μ (slopeImage univ u A)) :
    2 * Module.finrank ℝ K < Module.finrank ℝ E - 1 := by
  by_contra h
  have hj : Module.finrank ℝ K ≠ 0 := by omega
  let b := min a 1
  have hb : 0 < b := lt_min ha one_pos
  obtain ⟨c,hc0,H⟩ := global_tube_lower μ K θ hb (min_le_right _ _) hm hl
  obtain ⟨C,hC,G⟩ := global_tube_upper μ K hc hn ha hz (min_le_left a 1) (min_le_right _ _)
  have ht : Tendsto (fun ε : ℝ => C * ε ^ Module.finrank ℝ K) (𝓝[>] 0) (𝓝 0) := by
    simpa [hj] using ((show Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) from
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).pow (Module.finrank ℝ K)).const_mul C
  obtain ⟨ε,hε,he⟩ := ((show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε from self_mem_nhdsWithin).and (ht.eventually (gt_mem_nhds hc0))).exists
  obtain ⟨R,hr,hf,hu⟩ := ((eventually_ge_atTop (1:ℝ)).and (G ε hε)).exists
  exact he.not_ge (tube_comparison_error_lower_bound hr (le_of_lt hε) hC
    (le_of_not_gt h) (H R hr hf) hu)
end P21481
