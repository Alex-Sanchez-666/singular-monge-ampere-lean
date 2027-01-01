import P21481.ProjectedDomainUnbounded
import P21481.SectionDomainProjection
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open TopologicalSpace
open scoped ENNReal

/-- The data needed from each member when comparing domains in ambient space. -/
def LongDomain (k : ℕ) (D : Set E) : Prop :=
  Convex ℝ D ∧ ¬ Bornology.IsBounded D ∧
  ∃ W : Submodule ℝ E, Module.finrank ℝ W = k ∧ D ⊆ (W : Set E) ∧
    ((∀ t : ℝ, 0 < t → ∀ z ∈ D, t • z ∈ D) → (W : Set E) ⊆ D)

theorem longDomain_of_projected (W : Submodule ℝ E) [Nontrivial W]
    [MeasurableSpace W] [BorelSpace W]
    (μ : Measure W) [μ.IsAddHaarMeasure]
    {O : Set W} (ho : IsOpen O) (hne : O.Nonempty)
    {G : W → ℝ} (hc : ConvexOn ℝ O G) (hfin : FiniteConjugate O G)
    {w : W → ℝ≥0∞} {n : ℕ} (hn : 0 < n) (hm : Measurable w)
    (hw : ∀ z ∈ O, 0 < w z ∧ w z ≠ ∞)
    (hr : ConcaveOn ℝ O (fun z => (w z).toReal ^ (n:ℝ)⁻¹))
    {d : ℝ≥0∞} (hd : 0 < d) (hd' : d ≠ ∞) :
    let F := openConjugate O G
    F 0 = 0 → (∀ x, 0 ≤ F x) → slopes univ F 0 = {0} →
    slopeImage univ F univ ⊆ closure O →
    (∀ A, MeasurableSet A → (∫⁻ z in slopeImage univ F A ∩ O, w z ∂μ) =
        d * singularRadialMeasure μ A) →
    LongDomain (Module.finrank ℝ W) (closure (W.subtype '' O)) := by
  intro F h0 hpos hz hi hmass
  have he : closure (W.subtype '' O) = W.subtype '' closure O :=
    W.closed_of_finiteDimensional.isClosedEmbedding_subtypeVal.closure_image_eq O
  rw [he]
  refine ⟨hc.1.closure.linear_image W.subtype,?_,W,rfl,?_,?_⟩
  · intro hb
    obtain ⟨R,_,hb'⟩ := hb.subset_closedBall_lt 0 (0:E)
    apply projected_domain_unbounded μ ho hne hw (log_concave_of_root hn hw hr) hd hd' hmass
    apply (show Bornology.IsBounded (closedBall (0:W) R) from isBounded_closedBall).subset
    intro y hy
    have h := hb' (show W.subtype y ∈ W.subtype '' closure O from ⟨y,subset_closure hy,rfl⟩)
    rw [mem_closedBall_zero_iff] at h ⊢
    exact h
  · rintro _ ⟨y,_,rfl⟩
    exact y.property
  intro hs
  have hs' (t : ℝ) (ht : 0 < t) (y : W) (hy : y ∈ closure O) : t • y ∈ closure O := by
    obtain ⟨z,hz',heq⟩ := hs t ht (W.subtype y) ⟨y,hy,rfl⟩
    have hzy : z = t • y := Subtype.ext heq
    rwa [← hzy]
  have hu := cone_reflection μ ho hne hc hfin hs' (by positivity : 0 < (n:ℝ)⁻¹)
    hm hr (fun z h => (hw z h).2) hd hd' h0 hpos hz hi hmass
  intro x hx
  exact ⟨⟨x,hx⟩,subset_closure (by rw [hu]; trivial),rfl⟩

end P21481
