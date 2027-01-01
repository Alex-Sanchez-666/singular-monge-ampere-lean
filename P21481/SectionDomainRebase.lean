import P21481.SectionDomain
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open TopologicalSpace
open scoped Pointwise

omit [FiniteDimensional ℝ E] in
theorem sectionDomain_rebase {C B : C(Ioi (0:ℝ), NonemptyCompacts E)}
    (h : Ioi (0:ℝ)) {r : ℝ} (hr : 0 < r)
    (he : ∀ v : Ioi (0:ℝ), (B v : Set E) =
      r⁻¹ • (C ⟨h.val*v.val,mul_pos (show 0 < h.val from h.property) (show 0 < v.val from v.property)⟩ : Set E)) :
    sectionDomain B = r⁻¹ • sectionDomain C := by
  let f : E ≃ₜ E := Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne')
  have hi : (⋃ v, (B v : Set E)) = f '' (⋃ v, (C v : Set E)) := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨v,hv⟩ := mem_iUnion.mp hx
      rw [he] at hv
      obtain ⟨y,hy,rfl⟩ := hv
      exact ⟨y,mem_iUnion.mpr ⟨_,hy⟩,rfl⟩
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨v,hv⟩ := mem_iUnion.mp hy
    let u : Ioi (0:ℝ) := ⟨v.val/h.val,div_pos (show 0 < v.val from v.property) (show 0 < h.val from h.property)⟩
    have hu : (⟨h.val*u.val,mul_pos (show 0 < h.val from h.property) (show 0 < u.val from u.property)⟩ : Ioi (0:ℝ)) = v :=
      Subtype.ext (mul_div_cancel₀ _ (show h.val ≠ 0 from (show 0 < h.val from h.property).ne'))
    refine mem_iUnion.mpr ⟨u,?_⟩
    rw [he,hu]
    exact ⟨y,hv,rfl⟩
  unfold sectionDomain
  rw [hi,← f.image_closure]
  rfl

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem sectionDomain_large_diam {C : C(Ioi (0:ℝ), NonemptyCompacts E)}
    (hu : ¬ Bornology.IsBounded (sectionDomain C))
    (hz : ∀ v, (0:E) ∈ (C v : Set E)) (t : ℝ) :
    ∃ v, t ≤ diam (C v : Set E) := by
  by_contra! h
  apply hu
  apply (show Bornology.IsBounded (closedBall (0:E) t) from isBounded_closedBall).subset
  apply (sectionDomain_subset_iff isClosed_closedBall).mpr
  intro v x hx
  exact mem_closedBall.mpr ((dist_le_diam_of_mem (C v).isCompact.isBounded hx (hz v)).trans
    (h v).le)

end P21481
