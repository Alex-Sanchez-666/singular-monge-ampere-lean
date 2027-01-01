import P21481.RotatedRadialEquation
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable [MeasurableSpace E] [BorelSpace E]

theorem radial_dirichlet_symmetry (μ : Measure E) [μ.IsAddHaarMeasure]
    (hp : AlexandrovZeroComparison μ)
    {S : Set E} (ho : IsOpen S) (hb : Bornology.IsBounded S)
    {v : E → ℝ} (hv : ZeroBoundaryConvex S v)
    (hm : ∀ A ⊆ S, MeasurableSet A →
      μ (slopeImage S v A) = singularRadialMeasure μ A)
    (R : E ≃ₗᵢ[ℝ] E) (hr : R ⁻¹' S = S) :
    ∀ x ∈ S, v (R x) = v x := by
  have hs (x : E) : R x ∈ S ↔ x ∈ S := by
    change x ∈ R ⁻¹' S ↔ _
    rw [hr]
  have hcl : MapsTo R (closure S) (closure S) :=
    MapsTo.closure (fun x hx => (hs x).mpr hx) R.continuous
  have hw : ZeroBoundaryConvex S (v ∘ R) := by
    refine ⟨⟨hv.1.1,?_⟩,hv.2.1.comp R.continuous.continuousOn hcl,?_⟩
    · intro x hx y hy a b ha hbb he
      simp only [Function.comp_apply,map_add,map_smul]
      exact hv.1.2 ((hs x).mpr hx) ((hs y).mpr hy) ha hbb he
    intro x hx
    apply hv.2.2
    rw [frontier,ho.interior_eq] at hx ⊢
    exact ⟨hcl hx.1,fun h => hx.2 ((hs x).mp h)⟩
  have ht := rotated_radial_equation μ R hm
  rw [hr] at ht
  intro x hx
  have hc := hp S ho hb ⟨x,hx⟩ hv.1.1
  exact le_antisymm
    (hc _ _ hv hw (fun A hA ha => ((hm A hA ha).trans (ht A hA ha).symm).le) x hx)
    (hc _ _ hw hv (fun A hA ha => ((ht A hA ha).trans (hm A hA ha).symm).le) x hx)

end P21481
