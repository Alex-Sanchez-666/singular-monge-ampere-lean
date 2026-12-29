import P21481.Sections
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E]

/-- Minimize the height over a sphere in the short-axis fiber by
compactness of the truncated epigraph. -/
theorem fiber_minimum (F : Submodule ℝ E) {D : Set E} {u : E → ℝ} {a : E}
    {M : ℝ} (hf : ∃ e : E, e ∈ F ∧ ‖e‖ = 1)
    (hk : IsCompact D) (hn : ∀ z ∈ D, 0 ≤ u z) :
    ∃ (v : ℝ) (e : E), 1 ≤ v ∧ e ∈ F ∧ ‖e‖ = 1 ∧ a + M • e ∈ sectionAt D u v ∧
      ∀ h ≥ (1:ℝ), ∀ w ∈ F, ‖w‖ = 1 → a + M • w ∈ sectionAt D u h → v ≤ h := by
  obtain ⟨e,he,he1⟩ := hf
  obtain ⟨R,_,hR⟩ := hk.isBounded.subset_closedBall_lt 0 (0:E)
  let B := max 1 (‖a + M • e‖*R)
  let P := {p : ℝ × E | a + M • p.2 ∈ sectionAt D u p.1}
  have hP : IsClosed P := by
    change IsClosed {p : ℝ × E | ∀ z ∈ D, ⟪a + M • p.2,z⟫ - u z ≤ p.1}
    simp only [ofPred_forall]
    apply isClosed_iInter
    intro z
    apply isClosed_iInter
    intro hz
    exact isClosed_le (by fun_prop) continuous_fst
  let K := Icc 1 B ×ˢ (sphere (0:E) 1 ∩ (F:Set E))
  have hK : IsCompact K :=
    isCompact_Icc.prod ((isCompact_sphere _ _).inter_right F.closed_of_finiteDimensional)
  have heB : (B,e) ∈ K ∩ P := by
    refine ⟨⟨⟨le_max_left _ _,le_rfl⟩,by simpa using he1,he⟩,?_⟩
    intro z hz
    have hz' : ‖z‖ ≤ R := by simpa using hR hz
    exact (sub_le_self _ (hn _ hz)).trans ((real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left hz' (norm_nonneg _)).trans (le_max_right _ _)))
  obtain ⟨⟨v,w⟩,hw,H⟩ := (hK.inter_right hP).exists_isMinOn ⟨_,heB⟩
    (continuous_fst.continuousOn : ContinuousOn (Prod.fst : ℝ × E → ℝ) _)
  refine ⟨v,w,hw.1.1.1,hw.1.2.2,by simpa using hw.1.2.1,hw.2,?_⟩
  intro h hh y hy hy1 hmem
  rcases le_total h B with hle|hle
  · exact H (show (h,y) ∈ K ∩ P from ⟨⟨⟨hh,hle⟩,by simpa using hy1,hy⟩,hmem⟩)
  exact hw.1.1.2.trans hle
end P21481
