import P21481.FastDomain
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
variable {μ : Measure E} [μ.IsAddHaarMeasure] {V : Submodule ℝ E} {D : Set E} {u : E → ℝ}
  {H : ℝ}

omit [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem FastDomain.unshift (f : FastDomain μ V D u H) :
    ZeroBoundaryConvex D (fun x => u x - H) ∧
    ∀ A ⊆ D, MeasurableSet A →
      μ (slopeImage D (fun x => u x - H) A) = singularRadialMeasure μ A := by
  refine ⟨⟨⟨f.convex.1,?_⟩,f.cont.sub continuousOn_const,fun x hx => sub_eq_zero.mpr
    (f.boundary x hx)⟩,?_⟩
  · intro x hx y hy a b ha hb he
    have h := f.convex.2 hx hy ha hb he
    simp only [smul_eq_mul] at h ⊢
    linarith [congrArg (fun t => t*H) he]
  intro A ha hA
  rw [← f.mass A ha hA]
  congr 1
  ext p
  constructor <;> rintro ⟨x,hx,hp⟩ <;> refine ⟨x,hx,?_⟩ <;> intro z hz <;>
    linarith [hp z hz]

omit [Nontrivial E] in
theorem round_crossings_equal (hp : AlexandrovZeroComparison μ)
    {R : ℝ} (hr : 0 < R) (f : FastDomain μ V (blockEllipsoid V R R) u H)
    {e g : E} (he : ‖e‖ = 1) (hg : ‖g‖ = 1) {r s : ℝ}
    (h1 : UnitCrossing (blockEllipsoid V R R) u e r)
    (h2 : UnitCrossing (blockEllipsoid V R R) u g s) : r = s := by
  let T := (Submodule.span ℝ {e-g})ᗮ.reflection
  have hT : T e = g := Submodule.reflection_sub (he.trans hg.symm)
  have hi : T ⁻¹' blockEllipsoid V R R = blockEllipsoid V R R := by
    ext x
    simp [blockEllipsoid,div_self hr.ne']
  have h := radial_dirichlet_symmetry μ hp f.opened f.bounded f.unshift.1 f.unshift.2
    T hi _ h1.mem
  simp only [map_smul,hT] at h
  have hm : r • g ∈ blockEllipsoid V R R := by
    have ht : r • e ∈ T ⁻¹' blockEllipsoid V R R := hi.symm ▸ h1.mem
    simpa only [mem_preimage,map_smul,hT] using ht
  have h3 : UnitCrossing (blockEllipsoid V R R) u g r :=
    ⟨h1.pos,hm,by linarith [h1.level]⟩
  exact le_antisymm (h2.upper f.convex f.center f.zero hm h3.level.le)
    (h3.upper f.convex f.center f.zero h2.mem h2.level.le)

end P21481
