import P21481.FlatExponent
import P21481.FlatProjection
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {X : Set E} {m y z x : E} {s a r : ℝ}


theorem no_stronger_flatness (K : Submodule ℝ E) {q t : ℝ}
    (hl : ∀ y ∈ X, ‖y‖ ^ q ≤ ‖K.orthogonalProjectionOnto y‖)
    (ht : q < t) (C : ℝ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ y ∈ X, ‖y‖ = r → C * r^t < ‖K.orthogonalProjectionOnto y‖ := by
  filter_upwards [self_mem_nhdsWithin,flat_power_small (A := C) (sub_pos.mpr ht) one_pos]
    with r hr hs
  change 0 < r at hr
  intro y hy he
  apply lt_of_lt_of_le _ (hl y hy)
  rw [he]
  have h := mul_lt_mul_of_pos_right hs (Real.rpow_pos_of_pos hr q)
  rwa [mul_assoc,← Real.rpow_add hr,sub_add_cancel,one_mul] at h
end P21481
