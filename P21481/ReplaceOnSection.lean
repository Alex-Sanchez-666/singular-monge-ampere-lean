import P21481.RemovePlane
import P21481.ReplacementDomain
import P21481.DirichletReplacementBound
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem replace_on_section (μ : Measure E) [μ.IsAddHaarMeasure]
    (dir : AlexandrovDirichlet μ) (cmp : AlexandrovZeroComparison μ)
    {D : Set E} (hd : IsOpen D) {U W : E → ℝ}
    (hc : ConvexOn ℝ D U) (hw : ConvexOn ℝ D W)
    {ε B : ℝ} (he : 0 ≤ ε) (hs : ε ≤ 1/2)
    (hm : ∀ A ⊆ D, MeasurableSet A →
      ENNReal.ofReal (1-ε) * μ (slopeImage D W A) ≤ μ (slopeImage D U A) ∧
      μ (slopeImage D U A) ≤ ENNReal.ofReal (1+ε) * μ (slopeImage D W A))
    (m : E) (b : ℝ) {S : Set E} (hS : S = {x ∈ D | removePlane U m b x < 0})
    (hi : closure S ⊆ D) (hb : Bornology.IsBounded S) (hn : S.Nonempty)
    (hB : 0 ≤ B) (hlo : ∀ x ∈ S, -B ≤ removePlane U m b x) :
    ∃ v : E → ℝ, ZeroBoundaryConvex S v ∧
      (∀ A ⊆ S, MeasurableSet A → μ (slopeImage S v A) = μ (slopeImage D W A)) ∧
      ∀ x ∈ S, |removePlane U m b x - v x| ≤ 2*ε*B := by
  subst S
  have hr := remove_plane_convex hc m b
  obtain ⟨ho,hcv,hu⟩ := replacement_domain hd hr hi
  obtain ⟨v,hv,hv'⟩ := dir _ ho hb hn hcv D hd hi W hw
  refine ⟨v,hv,hv',dirichlet_replacement_bound μ cmp ho hb hn hu hv he hs hB hlo ?_⟩
  intro A hA hme
  have hsub := subset_closure.trans hi
  have hint := hA.trans ho.interior_eq.ge
  rw [hv' A hA hme,slopeImage_restrict hr hsub hint,remove_plane_mass]
  exact hm A (hA.trans hsub) hme

end P21481
