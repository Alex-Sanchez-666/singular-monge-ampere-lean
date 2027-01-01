import P21481.BoundaryNormal
import P21481.SectionPacking
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace


theorem packing_direction {S : Set E} (ho : IsOpen S) (hc : Convex ℝ S)
    (hz : (0:E) ∈ S) {e : E} {N : ℕ} (hn : 0 < N) {H : ℝ} (hh : 0 < H)
    (hout : (1+1/(2*(N:ℝ))) • e ∉ S) :
    ∃ v : E, ⟪v,-e-e⟫ = H ∧ ∀ z ∈ S, -(N:ℝ)*⟪v,z-e⟫ ≤ H/4 := by
  obtain ⟨f,hf⟩ := geometric_hahn_banach_point_open hc ho hout
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  have h0 := hf 0 hz
  rw [map_smul,smul_eq_mul,map_zero] at h0
  have he : f e < 0 := neg_of_mul_neg_right h0 (by positivity)
  let c := H / (-2 * f e)
  have hd : 0 < -2 * f e := by linarith
  have hcp : 0 < c := div_pos hh hd
  have heq : c * (-2 * f e) = H := div_mul_cancel₀ H hd.ne'
  refine ⟨c • (InnerProductSpace.toDual ℝ E).symm f,?_,?_⟩
  · rw [real_inner_smul_left,InnerProductSpace.toDual_symm_apply,map_sub,map_neg]
    linarith
  intro z hz'
  rw [real_inner_smul_left,InnerProductSpace.toDual_symm_apply,map_sub]
  have ht := hf z hz'
  rw [map_smul,smul_eq_mul,add_mul,one_mul,div_mul_eq_mul_div,one_mul] at ht
  have hs := (div_lt_iff₀ (by positivity : 0 < 2*(N:ℝ))).mp
    (show f e / (2*(N:ℝ)) < f z - f e by linarith)
  linarith [mul_lt_mul_of_pos_left hs hcp]

end P21481
