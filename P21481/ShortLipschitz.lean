import P21481.ShortIncrement
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

theorem short_lipschitz (F : Submodule ℝ E) {f : E → ℝ} (hc : ConvexOn ℝ univ f)
    (hn : ∀ x, 0 ≤ f x)
    (hj : IsCompact (closure (F.orthogonalProjectionOnto '' dualEffective f))) :
    ∃ B > (0:ℝ), ∀ (x : E) (z : F), |f (x+(z:E)) - f x| ≤ B*‖z‖ := by
  obtain ⟨B,hB,hb⟩ := hj.isBounded.exists_pos_norm_le
  have h (x : E) (z : F) : f (x+(z:E)) ≤ f x + B*‖z‖ := by
    obtain ⟨y,hy,he⟩ := short_increment F hc hn x z one_pos
    rw [one_smul,one_mul] at he
    have hnorm := hb _ (subset_closure (mem_image_of_mem F.orthogonalProjectionOnto hy))
    exact he.trans (add_le_add le_rfl ((real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))))
  refine ⟨B,hB,?_⟩
  intro x z
  have hr := h (x+(z:E)) (-z)
  simp only [Submodule.coe_neg,add_neg_cancel_right,norm_neg] at hr
  rw [abs_le]
  constructor <;> linarith [h x z]

end P21481
