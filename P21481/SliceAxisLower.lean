import P21481.ShortCoreRate
import P21481.TransverseAxis
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem slice_axis_lower {d : ℕ} {L : E ≃ₗ[ℝ] E} (p : PrincipalFrame L d)
    (k : Fin d) (V : Submodule ℝ E) (hv : Module.finrank ℝ V = k.val)
    {K : Set E} (hk : Bornology.IsBounded K) {z : Vᗮ} {r : ℝ} (hr : 0 < r)
    (hi : closedBall (L.symm z) r ⊆ L ⁻¹' K) :
    r * p.l k ≤ diam (K ∩ (Vᗮ : Set E)) := by
  obtain ⟨x,hx,h0,hl⟩ := transverse_axis p k V hv
  have hm := V.sub_starProjection_mem_orthogonal (L x)
  rw [h0,sub_zero] at hm
  have hz : (z:E) ∈ K := by
    simpa using (show L (L.symm z) ∈ K from hi (mem_closedBall_self hr.le))
  have hy : (z:E) + r • L x ∈ K := by
    have h : L.symm z + r • x ∈ closedBall (L.symm z) r := by
      rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,hx,Real.norm_of_nonneg hr.le,mul_one]
    simpa using (show L (L.symm z + r • x) ∈ K from hi h)
  have h := dist_le_diam_of_mem (hk.subset (inter_subset_left (t := (Vᗮ : Set E))))
    ⟨hy,Vᗮ.add_mem z.property (Vᗮ.smul_mem r hm)⟩ ⟨hz,z.property⟩
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hr.le] at h
  exact (mul_le_mul_of_nonneg_left hl hr.le).trans h

end P21481
