import P21481.ConstantBoundaryExtension
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace


structure UnitCrossing (D : Set E) (u : E → ℝ) (e : E) (r : ℝ) : Prop where
  pos : 0 < r
  mem : r • e ∈ D
  level : u (r • e) = 1

omit [FiniteDimensional ℝ E] in
theorem ray_below_one {D : Set E} {u : E → ℝ} {e : E} {s t : ℝ}
    (hc : ConvexOn ℝ D u) (hz : (0:E) ∈ D) (h0 : u 0 = 0)
    (hs : 0 ≤ s) (hst : s < t) (ht : t • e ∈ D) (hu : u (t • e) ≤ 1) :
    s • e ∈ D ∧ u (s • e) < 1 := by
  have hp := hs.trans_lt hst
  have h1 := div_nonneg hs hp.le
  have h2 := (div_lt_one hp).mpr hst
  have h3 : s/t + (1-s/t) = 1 := by ring
  have h4 := hc.1 ht hz h1 (sub_nonneg.mpr h2.le) h3
  have h5 := hc.2 ht hz h1 (sub_nonneg.mpr h2.le) h3
  rw [smul_zero,add_zero,smul_smul,div_mul_cancel₀ _ hp.ne'] at h4 h5
  rw [h0,smul_zero,add_zero,smul_eq_mul] at h5
  exact ⟨h4,h5.trans_lt ((mul_le_of_le_one_right h1 hu).trans_lt h2)⟩

omit [FiniteDimensional ℝ E] in
theorem UnitCrossing.upper {D : Set E} {u : E → ℝ} {e : E} {r t : ℝ}
    (hr : UnitCrossing D u e r) (hc : ConvexOn ℝ D u) (hz : (0:E) ∈ D)
    (h0 : u 0 = 0) (ht : t • e ∈ D) (hu : u (t • e) ≤ 1) : t ≤ r :=
  le_of_not_gt fun h => hr.level.not_lt (ray_below_one hc hz h0 hr.pos.le h ht hu).2

omit [FiniteDimensional ℝ E] in
theorem unique_unit_crossing {D : Set E} {u : E → ℝ} {H : ℝ}
    (hb : Bornology.IsBounded D) (hc : ConvexOn ℝ D u) (hu : ContinuousOn u (closure D))
    (hz : (0:E) ∈ D) (h0 : u 0 = 0) (hn : ∀ x ∈ D, 0 ≤ u x)
    (hf : ∀ x ∈ frontier D, u x = H) (hh : 1 < H) {e : E} (he : ‖e‖ = 1) :
    ∃! r : ℝ, UnitCrossing D u e r := by
  obtain ⟨F,hF,_,heq,hout⟩ := constant_boundary_extension hu hn (by linarith : 0 ≤ H) hf
  obtain ⟨B,hB,hi⟩ := hb.subset_closedBall_lt 0 (0:E)
  have hnot : (B+1) • e ∉ D := by
    intro h
    have h' := mem_closedBall.mp (hi h)
    rw [dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),he,mul_one] at h'
    linarith
  have ht : Continuous (fun t : ℝ => F (t • e)) :=
    hF.comp (continuous_id.smul continuous_const)
  obtain ⟨r,hr,hl⟩ := intermediate_value_Icc (by linarith : 0 ≤ B+1) ht.continuousOn
    (show (1:ℝ) ∈ Icc (F ((0:ℝ) • e)) (F ((B+1) • e)) by
      rw [zero_smul,heq hz,h0,hout _ hnot]; exact ⟨zero_le_one,hh.le⟩)
  change F (r • e) = 1 at hl
  have hm : r • e ∈ D := by
    by_contra h
    rw [hout _ h] at hl
    linarith
  rw [heq hm] at hl
  have hp : 0 < r := hr.1.lt_of_ne (by
    intro h
    rw [← h,zero_smul,h0] at hl
    norm_num at hl)
  have h : UnitCrossing D u e r := ⟨hp,hm,hl⟩
  exact ⟨r,h,fun t ht => le_antisymm (h.upper hc hz h0 ht.mem ht.level.le)
    (ht.upper hc hz h0 h.mem h.level.le)⟩

end P21481
