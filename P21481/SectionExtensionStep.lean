import P21481.SectionUniformBounds
import P21481.PackedVolumeLe
import P21481.DepthTiltSlopes
import P21481.BoundaryNormal
import P21481.CompactModulusSubsequence
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u ρ : E → ℝ} {D : Set E} {x z p : E} {r R : ℝ}

variable [FiniteDimensional ℝ E]

theorem section_extension_step {M δ ε : ℝ} (hM : 0 < M) (hd : 0 < δ) (he : 0 < ε)
    (ho : IsOpen D) (hc : ConvexOn ℝ D u)
    (hb : ∀ x ∈ D, -M ≤ u x ∧ u x ≤ 0)
    (hi : ∀ x ∈ D, u x ≤ -ε → ball x δ ⊆ D)
    {x y : E} (hxy : dist x y < min (δ/2) (ε/(M/(δ/2)))) :
    D.indicator u y - D.indicator u x < ε := by
  have hn (w : E) : D.indicator u w ≤ 0 := by
    by_cases hw : w ∈ D
    · rw [indicator_of_mem hw]; exact (hb w hw).2
    rw [indicator_of_notMem hw]
  by_cases hx : x ∈ D
  · rw [indicator_of_mem hx]
    by_cases hu : u x ≤ -ε
    · have hs := hi x hx hu
      have hy : y ∈ D := hs (mem_ball.mpr (by rw [dist_comm]; linarith [(lt_min_iff.mp hxy).1]))
      rw [indicator_of_mem hy]
      obtain ⟨q,hq⟩ := slopes_nonempty ho hc hy
      have hyb : closedBall y (δ/2) ⊆ D := by
        intro t ht
        apply hs
        rw [mem_ball]
        linarith [mem_closedBall.mp ht,dist_triangle t y x,dist_comm x y,(lt_min_iff.mp hxy).1]
      have hq' := section_slope_depth (fun t ht => (hb t ht).2) (half_pos hd) hyb hq
      have hl : ‖q‖ ≤ M/(δ/2) := (le_div_iff₀ (half_pos hd)).mpr (by linarith [(hb y hy).1])
      have ht := (real_inner_le_norm q (y-x)).trans
        (mul_le_mul_of_nonneg_right hl (norm_nonneg _))
      rw [← dist_eq_norm,dist_comm,inner_sub_right] at ht
      have hu' := hq x hx
      rw [inner_sub_right] at hu'
      linarith [(lt_div_iff₀ (by positivity : 0 < M/(δ/2))).mp (lt_min_iff.mp hxy).2]
    linarith [hn y]
  rw [indicator_of_notMem hx]
  linarith [hn y]
end P21481
