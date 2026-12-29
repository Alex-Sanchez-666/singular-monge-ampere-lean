import P21481.Sections
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Correct the long coordinates of both ends of a chord using the
same point of the John ball. One endpoint must reach the target radius. -/
theorem fiber_chord {K : Set E} (F : Submodule ℝ E) (hc : Convex ℝ K)
    {a y z w : E} {D M : ℝ} (hd : 0 < D) (ha : ‖a‖ ≤ D) (hz : ‖z‖ ≤ D)
    (hi : closedBall a 1 ⊆ K) (hy : y ∈ K) (hy' : y+w ∈ K)
    (hf : y-z ∈ F) (hw : w ∈ F) (hm : 2*M*(1+2*D) ≤ ‖w‖) :
    ∃ x ∈ F, M ≤ ‖x‖ ∧ a+x ∈ K := by
  let p := a + (2*D)⁻¹ • (a-z)
  have hp : p ∈ K := by
    apply hi
    unfold p
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (by positivity)]
    apply (inv_mul_le_iff₀ (by positivity : 0 < 2*D)).mpr
    linarith [norm_sub_le a z]
  let t := (1+2*D)⁻¹
  have ht : 0 < t := by unfold t; positivity
  have he : t+t*(2*D) = 1 := by
    unfold t
    field_simp
  have hmem (u : E) (hu : u ∈ K) : a + t • (u-z) ∈ K := by
    have hh := hc hu hp ht.le (by positivity : 0 ≤ t*(2*D)) he
    unfold p at hh
    rw [smul_add,mul_smul t (2*D) ((2*D)⁻¹ • (a-z)),
      smul_inv_smul₀ (by positivity : 2*D ≠ 0),smul_sub] at hh
    have heq := congrArg (fun r : ℝ => r • a) he
    rw [add_smul,one_smul] at heq
    rw [smul_sub,show a + (t • u - t • z) =
      t • u + ((t*(2*D)) • a + (t • a - t • z)) by
        calc
          _ = (t • a + (t*(2*D)) • a) + (t • u - t • z) := by rw [heq]
          _ = _ := by abel]
    exact hh
  by_cases h : M ≤ ‖t • (y-z)‖
  · exact ⟨_,F.smul_mem t hf,h,hmem _ hy⟩
  have hw' : y+w-z ∈ F := by rw [add_sub_right_comm]; exact F.add_mem hf hw
  refine ⟨_,F.smul_mem t hw',?_,hmem _ hy'⟩
  have hb : 2*M ≤ ‖t • w‖ := by
    rw [norm_smul,Real.norm_of_nonneg ht.le]
    exact (le_inv_mul_iff₀ (by positivity : 0 < 1+2*D)).mpr (by linarith)
  have hh := norm_sub_le (t • (y+w-z)) (t • (y-z))
  rw [← smul_sub,show y+w-z-(y-z)=w by abel] at hh
  linarith
end P21481
