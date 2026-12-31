import P21481.HeightSlicing
import P21481.ProjectionCoordinates
import P21481.FiberWeightMeasurable
import P21481.GapMassBound
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open scoped InnerProductSpace
theorem projected_weight (μ : Measure E) [μ.IsAddHaarMeasure]
    (W : Submodule ℝ E) (T : W ≃ₗ[ℝ] W) (ν : Measure W) [ν.IsAddHaarMeasure]
    (κ : Measure Wᗮ) [κ.IsAddHaarMeasure] {B : ℝ → NonemptyCompacts E}
    (hm : MonotoneOn (fun t => (B t : Set E)) (Ioi 0))
    {G : W → ℝ} (hg : ∀ x ∈ heightDomain B, limitHeight B x = G (T (W.orthogonalProjectionOnto x))) :
    ∃ w : W → ℝ≥0∞, Measurable w ∧
      (∀ z ∈ (T ∘ W.orthogonalProjectionOnto) '' heightDomain B, 0 < w z ∧ w z ≠ ∞) ∧
      (∀ z ∉ (T ∘ W.orthogonalProjectionOnto) '' heightDomain B, w z = 0) ∧
      ∀ v > 0, Tendsto B (𝓝[>] v) (𝓝 (B v)) → Convex ℝ (B v : Set E) →
        μ (B v : Set E) = ∫⁻ z, {z | G z ≤ v}.indicator w z ∂ν := by
  obtain ⟨e,he⟩ := projection_coordinates W T
  have hh (z : W) (q : Wᗮ) (hx : e (z,q) ∈ heightDomain B) :
      limitHeight B (e (z,q)) = G z := by rw [hg _ hx,he]
  obtain ⟨c,hc,hf,hs⟩ := height_slicing μ ν κ e hm hh
  refine ⟨_,fiber_weight_measurable κ e (heightDomain_open B).measurableSet c,?_,?_,hs⟩
  · rintro _ ⟨x,hx,rfl⟩
    apply height_weight_pos_finite κ e hm hh hc hf
    obtain ⟨⟨z,q⟩,rfl⟩ := e.surjective x
    exact ⟨q,by rwa [Function.comp_apply,he]⟩
  intro z hz
  have hem : {q : Wᗮ | e (z,q) ∈ heightDomain B} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    exact fun q hq => hz ⟨e (z,q),hq,he z q⟩
  rw [fiberWeight,hem,measure_empty,mul_zero]

end P21481
