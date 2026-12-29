import P21481.SectionCone
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {e x y : E} {W : Set V}

omit [FiniteDimensional ℝ E] in
theorem sectionPolar_span (e : E) (hb : Bornology.IsBounded W) :
    Submodule.span ℝ (sectionPolar e W) = V ⊔ Submodule.span ℝ {e} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨t,ξ,rfl,_⟩
    exact Submodule.add_mem _ (Submodule.smul_mem _ t
      (Submodule.mem_sup_right (Submodule.subset_span (mem_singleton e))))
      (Submodule.mem_sup_left ξ.property)
  have he : e ∈ Submodule.span ℝ (sectionPolar e W) := by
    have hn : -e ∈ sectionPolar e W :=
      ⟨-1,0,by simp,fun _ _ => by simp⟩
    simpa using (Submodule.span ℝ (sectionPolar e W)).neg_mem (Submodule.subset_span hn)
  refine sup_le ?_ (Submodule.span_le.mpr (singleton_subset_iff.mpr he))
  intro x hx
  obtain ⟨M,_,hM⟩ := hb.exists_pos_norm_le
  let t := -(‖x‖*M)
  have hm : t • e + x ∈ sectionPolar e W := by
    refine ⟨t,⟨x,hx⟩,rfl,fun w hw => ?_⟩
    have h := ((real_inner_le_norm (⟨x,hx⟩ : V) w).trans
      (mul_le_mul_of_nonneg_left (hM w hw) (norm_nonneg _)))
    change ⟪(⟨x,hx⟩ : V),w⟫ ≤ ‖x‖ * M at h
    unfold t
    linarith
  have hs := (Submodule.span ℝ (sectionPolar e W)).sub_mem
    (Submodule.subset_span hm) (Submodule.smul_mem _ t he)
  simpa using hs

theorem sectionPolar_dimension (he : ‖e‖ = 1) (ho : e ∈ Vᗮ) (hb : Bornology.IsBounded W) :
    Module.finrank ℝ (Submodule.span ℝ (sectionPolar e W)) = Module.finrank ℝ V + 1 := by
  have hn : e ∉ V := by
    intro h
    have hz := Submodule.inner_right_of_mem_orthogonal h ho
    simp [he] at hz
  rw [sectionPolar_span e hb,Submodule.finrank_sup_span_singleton hn]
end P21481
