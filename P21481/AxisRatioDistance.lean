import P21481.TransverseAxis
import P21481.AxisOuterDiameter
import P21481.NormalDistanceBound
import P21481.LateCenteredProjection
import P21481.SectionPlaneLimit
import P21481.ConvexSupport
import P21481.SectionAxisDecay
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open TopologicalSpace
open scoped Pointwise
variable {d : ℕ} {L : E ≃ₗ[ℝ] E}

theorem axis_ratio_distance [NeZero d] (p : PrincipalFrame L d) (k : Fin d)
    {S : Set E} {a : E} {B : ℝ} (hb : 0 < B) (hi : closedBall a 1 ⊆ L ⁻¹' S)
    (ho : L ⁻¹' S ⊆ closedBall 0 B) (hd : 0 < diam S) {A K : NonemptyCompacts E}
    (ha : (A : Set E) = (diam S)⁻¹ • S) (W : Submodule ℝ E)
    (hw : Module.finrank ℝ W = k.val) (hs : (K : Set E) ⊆ W) :
    p.l k / p.l 0 ≤ 4*B*dist A K := by
  obtain ⟨x,hx,hz,hl⟩ := transverse_axis p k W hw
  have h (y : E) (hy : y ∈ closedBall a 1) :
      ‖Wᗮ.starProjection ((diam S)⁻¹ • L y)‖ ≤ dist A K := by
    apply normal_distance_bound W hs
    rw [ha]
    exact ⟨L y,hi hy,rfl⟩
  have ht := (norm_sub_le _ _).trans (add_le_add
    (h (a+x) (by simp [mem_closedBall,dist_eq_norm,hx])) (h a (by simp)))
  rw [← map_sub,← smul_sub,← map_sub,add_sub_cancel_left,map_smul,
    W.starProjection_orthogonal_val,hz,sub_zero,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hd).le,
    ← div_eq_inv_mul,div_le_iff₀ hd] at ht
  apply (div_le_iff₀ (p.pos 0)).mpr
  calc
    _ ≤ _ := hl.trans ht
    _ ≤ (dist A K + dist A K)*(2*B*p.l 0) :=
      mul_le_mul_of_nonneg_left (axis_outer_diameter p hb ho) (by positivity)
    _ = _ := by ring

end P21481
