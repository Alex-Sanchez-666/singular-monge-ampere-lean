import P21481.ShortCoreRate
import P21481.TransverseAxis
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem balanced_fiber_bound (V : Submodule ℝ E) {K : Set E}
    (hk : Convex ℝ K) (hb : Bornology.IsBounded K) (h0 : (0:E) ∈ K)
    {x y : E} (hx : x ∈ K) (hy : y ∈ K) {c : ℝ} (hc : 0 < c)
    (he : V.starProjection y = -(c • V.starProjection x)) :
    c * ‖x - V.starProjection x‖ ≤
      (1+c)*diam (K ∩ (Vᗮ : Set E)) + ‖y - V.starProjection y‖ := by
  let z := (1+c)⁻¹ • (c • x + y)
  have hz : z ∈ K := by
    unfold z
    rw [smul_add,smul_smul]
    exact hk hx hy (by positivity) (by positivity) (by field_simp; ring)
  have hv : z ∈ Vᗮ := by
    have h := V.sub_starProjection_mem_orthogonal z
    have hp : V.starProjection z = 0 := by simp [z,he]
    rwa [hp,sub_zero] at h
  have h := dist_le_diam_of_mem (hb.subset (inter_subset_left (t := (Vᗮ : Set E))))
    ⟨hz,hv⟩ ⟨h0,Vᗮ.zero_mem⟩
  rw [dist_zero_right] at h
  have heq : c • (x - V.starProjection x) = (1+c) • z - (y - V.starProjection y) := by
    unfold z
    rw [smul_inv_smul₀ (by positivity : (1:ℝ)+c ≠ 0),he,smul_sub]
    abel
  conv_lhs => rw [← Real.norm_of_nonneg hc.le,← norm_smul,heq]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 1+c)]
  exact add_le_add (mul_le_mul_of_nonneg_left h (by positivity)) le_rfl

end P21481
