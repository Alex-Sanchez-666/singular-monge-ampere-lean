import P21481.HeightGain
open Set Metric Filter Topology TopologicalSpace
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def bodyGain (K : NonemptyCompacts E) (x : E) (v : ℝ) : ℝ :=
  sSup ((fun y : E => ⟪y,x⟫ - v) '' (K : Set E))

theorem bodyGain_greatest (K : NonemptyCompacts E) (x : E) (v : ℝ) :
    IsGreatest ((fun y : E => ⟪y,x⟫ - v) '' (K : Set E)) (bodyGain K x v) := by
  have hc : Continuous (fun y : E => ⟪y,x⟫ - v) := by fun_prop
  obtain ⟨y,hy,hm⟩ := K.isCompact.exists_isMaxOn K.nonempty hc.continuousOn
  have h : IsGreatest ((fun z : E => ⟪z,x⟫ - v) '' (K : Set E)) (⟪y,x⟫ - v) :=
    ⟨⟨y,hy,rfl⟩,by rintro _ ⟨z,hz,rfl⟩; exact hm hz⟩
  unfold bodyGain
  rw [h.csSup_eq]
  exact h

theorem bodyGain_le_dist (K L : NonemptyCompacts E) (x : E) (v : ℝ) :
    bodyGain K x v ≤ bodyGain L x v + dist K L * ‖x‖ := by
  obtain ⟨y,hy,he⟩ := (bodyGain_greatest K x v).1
  obtain ⟨z,hz,hd⟩ := L.isCompact.exists_infDist_eq_dist L.nonempty y
  have h : dist y z ≤ dist K L := by
    rw [← hd,TopologicalSpace.NonemptyCompacts.dist_eq]
    exact infDist_le_hausdorffDist_of_mem hy (edist_ne_top K L)
  have hl : ⟪z,x⟫ - v ≤ bodyGain L x v := (bodyGain_greatest L x v).2 ⟨z,hz,rfl⟩
  have hi := (real_inner_le_norm (y-z) x).trans
    (mul_le_mul_of_nonneg_right (by rw [← dist_eq_norm]; exact h : ‖y-z‖ ≤ dist K L) (norm_nonneg x))
  rw [inner_sub_left] at hi
  change ⟪y,x⟫ - v = _ at he
  linarith

end P21481
