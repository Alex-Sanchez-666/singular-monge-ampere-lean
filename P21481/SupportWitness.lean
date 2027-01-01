import P21481.BaseSupport
import P21481.DualCylinder
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem support_witness [FiniteDimensional ℝ E] (F : Submodule ℝ E) (f : E → ℝ) (hn : ∀ x, 0 ≤ f x)
    (z : F) {ε : ℝ} (he : 0 < ε) :
    let J := closure (F.orthogonalProjectionOnto '' dualEffective f)
    ∃ p ∈ dualEffective f, baseSupport J z - ε < ⟪F.orthogonalProjectionOnto p,z⟫ := by
  intro J
  have h0 : (0:E) ∈ dualEffective f := by
    refine ⟨1,one_pos,?_⟩
    intro w _
    rw [inner_zero_left]
    linarith [hn w]
  have hj : J.Nonempty := ⟨_,subset_closure (mem_image_of_mem _ h0)⟩
  by_contra! h
  have hu : J ⊆ {y : F | ⟪y,z⟫ ≤ baseSupport J z - ε} := by
    apply closure_minimal _ (isClosed_le (continuous_id.inner continuous_const) continuous_const)
    rintro _ ⟨p,hp,rfl⟩
    exact h p hp
  have hbad : baseSupport J z ≤ baseSupport J z - ε := by
    apply csSup_le (hj.image _)
    rintro _ ⟨p,hp,rfl⟩
    exact hu hp
  linarith

end P21481
