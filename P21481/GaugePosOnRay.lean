import P21481.DyadicGauge
open TopologicalSpace Metric Set Filter Topology
open scoped Pointwise RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Only a single ray must meet the body. The origin may be on the boundary. -/
theorem gauge_pos_on_ray {K : Set E} (hk : IsCompact K)
    {y : E} (hy : y ≠ 0) (hm : ∃ t : ℝ, 0 < t ∧ y ∈ t • K) :
    0 < gauge K y := by
  obtain ⟨R,hR,hb⟩ := hk.isBounded.subset_closedBall_lt 0 (0:E)
  have hl : 0 < ‖y‖ / R := div_pos (norm_pos_iff.mpr hy) hR
  apply hl.trans_le
  unfold gauge
  apply le_csInf hm
  rintro t ⟨ht,hy'⟩
  obtain ⟨z,hz,rfl⟩ := hy'
  rw [div_le_iff₀ hR,norm_smul,Real.norm_of_nonneg ht.le]
  exact mul_le_mul_of_nonneg_left (by simpa using mem_closedBall.mp (hb hz)) ht.le

end P21481
