import P21481.RadialDirichlet
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem zero_dirichlet_nonpos (μ : Measure E) [μ.IsAddHaarMeasure]
    (hp : AlexandrovZeroComparison μ)
    {S : Set E} (ho : IsOpen S) (hb : Bornology.IsBounded S)
    {v : E → ℝ} (hv : ZeroBoundaryConvex S v) :
    ∀ x ∈ S, v x ≤ 0 := by
  intro x hx
  have hc : ConvexOn ℝ (univ : Set E) (fun _ => (0:ℝ)) := convexOn_const _ convex_univ
  have hz : ZeroBoundaryConvex S (fun _ => 0) :=
    ⟨hc.subset (subset_univ _) hv.1.1,continuousOn_const,fun _ _ => rfl⟩
  apply hp S ho hb ⟨x,hx⟩ hv.1.1 _ _ hz hv _ x hx
  intro A ha _
  rw [slopeImage_restrict hc (subset_univ _) (by rwa [ho.interior_eq])]
  have hs : slopeImage univ (fun _ : E => (0:ℝ)) A ⊆ ({0} : Set E) := by
    rintro p ⟨y,_,hy⟩
    have h := hy (p+y) (mem_univ _)
    rw [add_sub_cancel_right,zero_add,real_inner_self_eq_norm_sq] at h
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg p])
  exact (measure_mono hs).trans (by rw [measure_singleton]; exact bot_le)

end P21481
