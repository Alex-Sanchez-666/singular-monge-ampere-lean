import P21481.RadialModelOrigin
import P21481.RadialModelConvex
import P21481.ZeroBoundaryConvex
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem radial_model_all_mass (μ : Measure E) [μ.IsAddHaarMeasure] {d : ℕ}
    (hd : 0 < d) (he : Module.finrank ℝ E = d) {A : Set E} (ha : MeasurableSet A) :
    μ (slopeImage univ (modelRadial d (μ.real (ball (0:E) 1))) A) =
      singularRadialMeasure μ A := by
  let f : E → ℝ := modelRadial d (μ.real (ball (0:E) 1))
  have hz : singularRadialMeasure μ {0} = 0 :=
    (show singularRadialMeasure μ ≪ μ from withDensity_absolutelyContinuous _ _) (measure_singleton _)
  have hm : μ (slopeImage univ f (A \ {0})) = singularRadialMeasure μ A := by
    unfold f
    rw [model_radial_mass μ hd he isOpen_univ (subset_univ _)
      (ha.diff (measurableSet_singleton _)) (by simp),measure_sdiff_null hz]
  change μ (slopeImage univ f A) = _
  rw [← hm]
  apply le_antisymm
  · rw [← measure_sdiff_null (measure_singleton (μ:=μ) (0:E))]
    apply measure_mono
    rintro p ⟨⟨x,hx,hp⟩,hn⟩
    refine ⟨x,⟨hx,?_⟩,hp⟩
    rintro (rfl : x = 0)
    exact hn (radial_model_origin hd _ hp)
  apply measure_mono
  rintro p ⟨x,hx,hp⟩
  exact ⟨x,hx.1,hp⟩

theorem radial_dirichlet (μ : Measure E) [μ.IsAddHaarMeasure] (hd : AlexandrovDirichlet μ)
    {S : Set E} (ho : IsOpen S) (hb : Bornology.IsBounded S) (hn : S.Nonempty)
    (hc : Convex ℝ S) :
    ∃ v : E → ℝ, ZeroBoundaryConvex S v ∧
      ∀ A ⊆ S, MeasurableSet A → μ (slopeImage S v A) = singularRadialMeasure μ A := by
  have hw : 0 < μ.real (ball (0:E) 1) := inv_pos.mp (ball_density_pos μ)
  obtain ⟨v,hv,hm⟩ := hd S ho hb hn hc univ isOpen_univ (subset_univ _)
    _ (radial_model_convex (E:=E) (Module.finrank ℝ E) hw)
  exact ⟨v,hv,fun A ha h => (hm A ha h).trans (radial_model_all_mass μ
    Module.finrank_pos rfl h)⟩

end P21481
