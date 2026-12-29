import P21481.SectionConvex
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {e x y : E} {W : Set V}
variable {l a : ℕ} {f : V → ℝ} {D : V → V}

noncomputable def liftedHeight (e : E) (f : V → ℝ) (y : E) :=
  ⟪e,y⟫ * f (sectionAngle V e y)

theorem liftedHeight_concave (e : E) (hf : ConcaveOn ℝ W f) :
    ConcaveOn ℝ (sectionCone e W) (liftedHeight e f) := by
  refine ⟨sectionCone_convex e hf.1,?_⟩
  intro u hu v hv s t hs ht hst
  let b := ⟪e,s • u + t • v⟫
  have he : b = s*⟪e,u⟫ + t*⟪e,v⟫ := by
    simp only [b,inner_add_right,real_inner_smul_right]
  have h1 := hu.1
  have h2 := hv.1
  have hb : 0 < b := (sectionCone_convex e hf.1 hu hv hs ht hst).1
  have hl := hf.2 hu.2 hv.2 (by positivity : 0 ≤ s*⟪e,u⟫/b)
    (by positivity : 0 ≤ t*⟪e,v⟫/b) (by rw [← add_div,← he,div_self hb.ne'])
  have hangle : sectionAngle V e (s • u+t • v) =
      (s*⟪e,u⟫/b) • sectionAngle V e u + (t*⟪e,v⟫/b) • sectionAngle V e v := by
    unfold sectionAngle
    rw [map_add,map_smul,map_smul,smul_add,smul_smul,smul_smul,
      smul_smul,smul_smul,show s*⟪e,u⟫/b * ⟪e,u⟫⁻¹ = b⁻¹*s by field_simp,
      show t*⟪e,v⟫/b * ⟪e,v⟫⁻¹ = b⁻¹*t by field_simp]
  rw [← hangle,smul_eq_mul,smul_eq_mul] at hl
  simp only [liftedHeight,smul_eq_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_left hl hb.le)
  field_simp
  linarith
end P21481
