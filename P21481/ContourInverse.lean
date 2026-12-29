import P21481.RangeTopology
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {X : Set E} {u : E → ℝ} {a b : ℝ}

theorem quantile_inverse_on {S : Set E} (h : QuantileHomeomorphism u S X) :
    (∀ x ∈ S, gradient u x ∈ X ∧ gradient (dualBall u) (gradient u x) = x) ∧
    ∀ y ∈ X, gradient (dualBall u) y ∈ S ∧ gradient u (gradient (dualBall u) y) = y := by
  obtain ⟨H,hq,hf⟩ := h
  constructor
  · intro x hx
    let z : S := ⟨x,hx⟩
    rw [← show (H z:E) = gradient u x from hq z]
    exact ⟨(H z).property,by rw [← hf,H.symm_apply_apply]⟩
  intro y hy
  let z : X := ⟨y,hy⟩
  rw [← show (H.symm z:E) = gradient (dualBall u) y from hf z]
  exact ⟨(H.symm z).property,by rw [← hq,H.apply_symm_apply]⟩

theorem contour_inverse (h : RangeTopology u X) (ho : IsOpen X)
    (hm : gradient u 0 ∈ closure X) :
    (∀ x ∈ ball (0:E) 1, gradient u x ∈ closure X ∧
      (gradient u x ∈ X → gradient (dualBall u) (gradient u x) = x)) ∧
    ∀ y ∈ X, gradient u (gradient (dualBall u) y) = y := by
  by_cases hi : gradient u 0 ∈ X
  · obtain ⟨h1,h2⟩ := quantile_inverse_on (h.2.2.2.1 hi)
    exact ⟨fun x hx => ⟨subset_closure (h1 x hx).1,fun _ => (h1 x hx).2⟩,fun y hy => (h2 y hy).2⟩
  have hb : gradient u 0 ∈ frontier X := by rw [frontier,ho.interior_eq]; exact ⟨hm,hi⟩
  obtain ⟨h1,h2⟩ := quantile_inverse_on (h.2.2.2.2 hb).1
  refine ⟨?_,fun y hy => (h2 y hy).2⟩
  intro x hx
  by_cases hn : x ∈ outerNormals X (gradient u 0)
  · have hh : x ∈ ball (0:E) 1 ∩ outerNormals X (gradient u 0) := ⟨hx,hn⟩
    rw [← h.2.2.1] at hh
    rw [hh.2]
    exact ⟨hm,fun h' => (hi h').elim⟩
  exact ⟨subset_closure (h1 x ⟨hx,hn⟩).1,fun _ => (h1 x ⟨hx,hn⟩).2⟩
end P21481
