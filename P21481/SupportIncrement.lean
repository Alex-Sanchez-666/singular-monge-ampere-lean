import P21481.BaseSupport
import P21481.ShortIncrement
import P21481.DualCylinder
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

theorem support_increment (F : Submodule ℝ E) {f : E → ℝ} (hc : ConvexOn ℝ univ f)
    (hn : ∀ x, 0 ≤ f x) (hk : IsCompact (closure (F.orthogonalProjectionOnto '' dualEffective f)))
    (x : E) (z : F) {t : ℝ} (ht : 0 < t) :
    f (x + t • (z:E)) / t ≤ f x / t +
      baseSupport (closure (F.orthogonalProjectionOnto '' dualEffective f)) z := by
  obtain ⟨p,hp,h⟩ := short_increment F hc hn x z ht
  have hl := le_baseSupport hk (subset_closure (mem_image_of_mem F.orthogonalProjectionOnto hp)) z
  refine (div_le_div_of_nonneg_right h ht.le).trans ?_
  rw [add_div,mul_div_cancel_left₀ _ ht.ne']
  exact add_le_add le_rfl hl

end P21481
