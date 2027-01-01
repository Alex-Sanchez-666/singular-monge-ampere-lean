import P21481.RadialDirichletSymmetry
import P21481.ZeroDirichletNonpos
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem centered_radial_dirichlet (μ : Measure E) [μ.IsAddHaarMeasure]
    (hd : AlexandrovDirichlet μ) (hp : AlexandrovZeroComparison μ)
    {S : Set E} (ho : IsOpen S) (hb : Bornology.IsBounded S) (hc : Convex ℝ S)
    (hz : (0:E) ∈ S) (he : ∀ x, -x ∈ S ↔ x ∈ S) :
    ∃ (u : E → ℝ) (H : ℝ), 0 ≤ H ∧ ConvexOn ℝ S u ∧ ContinuousOn u (closure S) ∧
      u 0 = 0 ∧ (∀ x ∈ S, 0 ≤ u x ∧ u x ≤ H) ∧ (∀ x ∈ frontier S, u x = H) ∧
      (∀ R : E ≃ₗᵢ[ℝ] E, R ⁻¹' S = S → ∀ x ∈ S, u (R x) = u x) ∧
      ∀ A ⊆ S, MeasurableSet A → μ (slopeImage S u A) = singularRadialMeasure μ A := by
  obtain ⟨v,hv,hm⟩ := radial_dirichlet μ hd ho hb ⟨0,hz⟩ hc
  have hn := zero_dirichlet_nonpos μ hp ho hb hv
  have hr := radial_dirichlet_symmetry μ hp ho hb hv hm
  have hneg : ∀ x ∈ S, v (-x) = v x :=
    hr (LinearIsometryEquiv.neg ℝ (E:=E)) (Set.ext he)
  let u := fun x => v x - v 0
  refine ⟨u,-v 0,neg_nonneg.mpr (hn 0 hz),⟨hc,?_⟩,hv.2.1.sub continuousOn_const,
    sub_self _,?_,?_,?_,?_⟩
  · intro x hx y hy a b ha hbb hab
    have h := hv.1.2 hx hy ha hbb hab
    simp only [u,smul_eq_mul] at h ⊢
    linarith [congrArg (fun t => t * v 0) hab]
  · intro x hx
    have h := hv.1.2 hx ((he x).mpr hx) (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    rw [smul_neg,add_neg_cancel,hneg x hx,smul_eq_mul] at h
    unfold u
    constructor <;> linarith [hn x hx]
  · intro x hx
    simp [u,hv.2.2 x hx]
  · intro R hR x hx
    simp only [u,hr R hR x hx]
  intro A ha hA
  rw [← hm A ha hA]
  have h : slopeImage S u A = slopeImage S v A := by
    ext p
    constructor <;> rintro ⟨x,hx,h⟩ <;> refine ⟨x,hx,?_⟩ <;> intro z hz'
    · have h' := h z hz'
      unfold u at h'
      linarith
    unfold u
    linarith [h z hz']
  rw [h]

end P21481
