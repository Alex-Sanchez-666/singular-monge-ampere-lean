import P21481.SectionCone
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {e x y : E} {W : Set V}

theorem sectionCone_open (e : E) (hw : IsOpen W) : IsOpen (sectionCone e W) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hb : ContinuousAt (fun y => ⟪e,y⟫) z := (innerSL ℝ e).continuous.continuousAt
  have hf : ContinuousAt (sectionAngle V e) z :=
    (hb.inv₀ hz.1.ne').smul V.orthogonalProjectionOnto.continuous.continuousAt
  exact inter_mem (hb.eventually (lt_mem_nhds hz.1)) (hf (hw.mem_nhds hz.2))

theorem sectionCone_convex (e : E) (hw : Convex ℝ W) : Convex ℝ (sectionCone e W) := by
  intro u hu v hv s t hs ht hst
  let b := ⟪e,s • u + t • v⟫
  have he : b = s*⟪e,u⟫ + t*⟪e,v⟫ := by
    simp only [b,inner_add_right,real_inner_smul_right]
  have h1 := hu.1
  have h2 := hv.1
  have hb : 0 < b := by
    rw [he]
    rcases hs.eq_or_lt with h|h
    · have : 0 < t := by linarith
      positivity
    exact add_pos_of_pos_of_nonneg (mul_pos h h1) (by positivity)
  refine ⟨hb,?_⟩
  have hl := hw hu.2 hv.2 (by positivity : 0 ≤ s*⟪e,u⟫/b)
    (by positivity : 0 ≤ t*⟪e,v⟫/b) (by rw [← add_div,← he,div_self hb.ne'])
  unfold sectionAngle at hl ⊢
  rw [map_add,map_smul,map_smul,smul_add,smul_smul,smul_smul]
  rw [smul_smul,smul_smul,show s*⟪e,u⟫/b * ⟪e,u⟫⁻¹ = b⁻¹*s by field_simp,
    show t*⟪e,v⟫/b * ⟪e,v⟫⁻¹ = b⁻¹*t by field_simp] at hl
  exact hl
end P21481
