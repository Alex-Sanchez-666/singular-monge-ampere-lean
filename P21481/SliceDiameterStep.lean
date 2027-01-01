import P21481.ShortCoreRate
import P21481.TransverseAxis
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem slice_diameter_step (V : Submodule ℝ E) (L : E ≃ₗ[ℝ] E)
    {K J : Set E} (hc : Convex ℝ J) (hk : Bornology.IsBounded K) (hsub : K ⊆ J)
    {z : Vᗮ} {r b : ℝ} (hi : closedBall (L.symm z) r ⊆ L ⁻¹' K)
    (hb : b ∈ Ioo (0:ℝ) 1)
    (hcore : ∀ x : Vᗮ, closedBall (L.symm x) (b*r) ⊆ L ⁻¹' J → (x:E) ∈ K) :
    (1-b)*diam (J ∩ (Vᗮ : Set E)) ≤ diam (K ∩ (Vᗮ : Set E)) := by
  have hpos := sub_pos.mpr hb.2
  have hmix (y : E) (hy : y ∈ J ∩ (Vᗮ : Set E)) :
      (1-b) • y + b • (z:E) ∈ K ∩ (Vᗮ : Set E) := by
    have hm := Vᗮ.add_mem (Vᗮ.smul_mem (1-b) hy.2) (Vᗮ.smul_mem b z.property)
    refine ⟨hcore ⟨_,hm⟩ ?_,hm⟩
    have hy' : L.symm y ∈ L ⁻¹' J := by simpa using hy.1
    have hu : closedBall (L.symm z) r ⊆ L ⁻¹' J := hi.trans (preimage_mono hsub)
    have hh := convex_ball_mix (hc.linear_preimage L.toLinearMap) hu hy' hb.1 hpos.le (by ring)
    change closedBall (L.symm ((1-b) • y + b • (z:E))) _ ⊆ _
    rw [map_add,map_smul,map_smul,add_comm]
    exact hh
  rw [mul_comm,← le_div_iff₀ hpos]
  apply diam_le_of_forall_dist_le (div_nonneg diam_nonneg hpos.le)
  intro x hx y hy
  have h := dist_le_diam_of_mem (hk.subset inter_subset_left) (hmix x hx) (hmix y hy)
  rw [dist_add_right,dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg hpos.le] at h
  rw [le_div_iff₀ hpos,mul_comm,dist_eq_norm]
  exact h

end P21481
