import P21481.LocalSlopeSelectionDerivative
import P21481.SingletonPoint
import P21481.SectionScaledLimit
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D A : Set E} {u f : E → ℝ} {x z p : E} {h r s R a b : ℝ}


theorem section_gradient_derivative {U : Set E} {P : E →L[ℝ] E}
    (ho : IsOpen D) (hc : ConvexOn ℝ D u) (hU : IsOpen U) (hi : U ⊆ D)
    (he : ∀ y ∈ U, ∀ q ∈ slopes D u y, ∃ Q, SecondExpansion u y q Q)
    (hx : x ∈ U) (hp : p ∈ slopes D u x) (hs : SecondExpansion u x p P) :
    DifferentiableAt ℝ u x ∧ gradient u x = p ∧ HasFDerivAt (gradient u) P x := by
  have hdiff (y : E) (hy : y ∈ U) (q : E) (hq : q ∈ slopes D u y) :
      DifferentiableAt ℝ u y ∧ gradient u y = q := by
    obtain ⟨Q,hQ⟩ := he y hy q hq
    have hsing : slopes D u y = {q} := by
      ext w
      exact ⟨fun hw => hQ.slope_eq ho (hi hy) hw,fun hw => (mem_singleton_iff.mp hw).symm ▸ hq⟩
    have h := singleton_at_point ho hc (hi hy) hsing
    exact ⟨h.1,h.2.1⟩
  refine ⟨(hdiff x hx p hp).1,(hdiff x hx p hp).2,
    local_slope_selection_derivative ho (hi hx) hs ?_⟩
  filter_upwards [hU.mem_nhds hx] with y hy
  obtain ⟨q,hq⟩ := slopes_nonempty ho hc (hi hy)
  rwa [(hdiff y hy q hq).2]
end P21481
