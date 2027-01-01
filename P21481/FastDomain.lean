import P21481.EllipsoidDirichletOrder
import P21481.UniformFastContraction
import P21481.UnitCrossing
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

/-- Normalized finite-domain data. The domain admits moves on each
sphere that decrease the first projection length. -/
structure FastDomain (μ : Measure E) (V : Submodule ℝ E) (D : Set E) (u : E → ℝ)
    (H : ℝ) : Prop where
  opened : IsOpen D
  bounded : Bornology.IsBounded D
  convex : ConvexOn ℝ D u
  cont : ContinuousOn u (closure D)
  center : (0:E) ∈ D
  zero : u 0 = 0
  bounds : ∀ x ∈ D, 0 ≤ u x ∧ u x ≤ H
  boundary : ∀ x ∈ frontier D, u x = H
  mass : ∀ A ⊆ D, MeasurableSet A → μ (slopeImage D u A) = singularRadialMeasure μ A
  order : ∀ x ∈ D, ∀ y, ‖y‖ = ‖x‖ → ‖V.starProjection y‖ ≤ ‖V.starProjection x‖ →
    y ∈ D ∧ u y ≤ u x

theorem ellipsoid_fast_domain (μ : Measure E) [μ.IsAddHaarMeasure]
    (hd : AlexandrovDirichlet μ) (hp : AlexandrovZeroComparison μ)
    (V : Submodule ℝ E) {R L : ℝ} (hr : 0 < R) (hl : R ≤ L) :
    ∃ u H, FastDomain μ V (blockEllipsoid V R L) u H := by
  obtain ⟨ho,hb,hc,hz,hs⟩ := block_ellipsoid_data V hr hl
  have hn (x : E) : -x ∈ blockEllipsoid V R L ↔ x ∈ blockEllipsoid V R L := by
    simp [blockEllipsoid]
  obtain ⟨u,H,_,hv,hu,h0,hm,hf,hr',he⟩ := centered_radial_dirichlet μ hd hp ho hb hc hz hn
  refine ⟨u,H,ho,hb,hv,hu,hz,h0,hm,hf,he,?_⟩
  intro x hx y hy hle
  exact ⟨hs x hx y hy hle,block_projection_order μ V ho hb hv hu
    (fun z hz => (hm z hz).2) hf he hs hr' hx hy hle⟩

variable {μ : Measure E} {V : Submodule ℝ E} {D : Set E} {u : E → ℝ} {H : ℝ}

omit [Nontrivial E] [BorelSpace E] in
theorem FastDomain.even (f : FastDomain μ V D u H) :
    ∀ x ∈ D, -x ∈ D ∧ u (-x) = u x := by
  intro x hx
  obtain ⟨h1,h2⟩ := f.order x hx (-x) (norm_neg _) (by simp)
  exact ⟨h1,h2.antisymm (f.order _ h1 x (norm_neg _).symm (by simp)).2⟩

omit [Nontrivial E] [BorelSpace E] in
theorem FastDomain.crossing (f : FastDomain μ V D u H) (hh : 1 < H)
    {e : E} (he : ‖e‖ = 1) : ∃! r, UnitCrossing D u e r :=
  unique_unit_crossing f.bounded f.convex f.cont f.center f.zero (fun x hx => (f.bounds x hx).1)
    f.boundary hh he

end P21481
