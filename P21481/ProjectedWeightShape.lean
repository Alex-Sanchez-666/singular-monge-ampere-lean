import P21481.FiberDensityMap
import P21481.FiberWeightConcave
import P21481.FiberWeightZeroDim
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
theorem projected_weight_shape (μ : Measure E) [μ.IsAddHaarMeasure]
    (W : Submodule ℝ E) (T : W ≃ₗ[ℝ] W) (ν : Measure W) [ν.IsAddHaarMeasure]
    (κ : Measure Wᗮ) [κ.IsAddHaarMeasure] {B : ℝ → NonemptyCompacts E}
    (hm : MonotoneOn (fun t => (B t : Set E)) (Ioi 0))
    (hcD : Convex ℝ (heightDomain B))
    {G : W → ℝ} (hg : ∀ x ∈ heightDomain B, limitHeight B x = G (T (W.orthogonalProjectionOnto x))) :
    ∃ w : W → ℝ≥0∞, Measurable w ∧
      (μ.restrict (heightDomain B)).map (T ∘ W.orthogonalProjectionOnto) = ν.withDensity w ∧
      (∀ z ∈ (T ∘ W.orthogonalProjectionOnto) '' heightDomain B, 0 < w z ∧ w z ≠ ∞) ∧
      (∀ z ∉ (T ∘ W.orthogonalProjectionOnto) '' heightDomain B, w z = 0) ∧
      (Module.finrank ℝ W < Module.finrank ℝ E → OpenBrunnMinkowski κ →
        ConcaveOn ℝ ((T ∘ W.orthogonalProjectionOnto) '' heightDomain B)
          (fun z => (w z).toReal ^ ((Module.finrank ℝ E - Module.finrank ℝ W : ℕ) : ℝ)⁻¹)) ∧
      (Module.finrank ℝ W = Module.finrank ℝ E →
        ∃ r, ∀ z ∈ (T ∘ W.orthogonalProjectionOnto) '' heightDomain B, w z = r) ∧
      ∀ v > 0, Tendsto B (𝓝[>] v) (𝓝 (B v)) → Convex ℝ (B v : Set E) →
        μ (B v : Set E) = ∫⁻ z, {z | G z ≤ v}.indicator w z ∂ν := by
  obtain ⟨e,he⟩ := projection_coordinates W T
  have hh (z : W) (q : Wᗮ) (hx : e (z,q) ∈ heightDomain B) :
      limitHeight B (e (z,q)) = G z := by rw [hg _ hx,he]
  obtain ⟨c,hc,hf,hslice,hs⟩ := height_slicing_data μ ν κ e hm hh
  let O := (T ∘ W.orthogonalProjectionOnto) '' heightDomain B
  have hn : ∀ z ∈ O, ∃ q, e (z,q) ∈ heightDomain B := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨⟨z,q⟩,rfl⟩ := e.surjective x
    exact ⟨q,by rwa [Function.comp_apply,he]⟩
  have hd := W.finrank_add_finrank_orthogonal
  refine ⟨_,fiber_weight_measurable κ e (heightDomain_open B).measurableSet c,
    fiber_density_map μ ν κ e hslice (T ∘ W.orthogonalProjectionOnto)
      (T.toLinearMap.continuous_of_finiteDimensional.comp W.orthogonalProjectionOnto.continuous).measurable
      he (heightDomain_open B).measurableSet,?_,?_,?_,?_,hs⟩
  · exact fun z hz => height_weight_pos_finite κ e hm hh hc hf (hn z hz)
  · intro z hz
    have hem : {q : Wᗮ | e (z,q) ∈ heightDomain B} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      exact fun q hq => hz ⟨e (z,q),hq,he z q⟩
    rw [fiberWeight,hem,measure_empty,mul_zero]
  · intro hlt bm
    have ho : Convex ℝ O :=
      hcD.linear_image (T.toLinearMap.comp W.orthogonalProjectionOnto.toLinearMap)
    have hfin (z : W) (hz : z ∈ O) : κ {q : Wᗮ | e (z,q) ∈ heightDomain B} ≠ ∞ := by
      simpa only [fiberWeight,one_mul] using
        (height_weight_pos_finite κ e hm hh (c := 1) zero_lt_one ENNReal.one_ne_top (hn z hz)).2
    rw [show Module.finrank ℝ E - Module.finrank ℝ W = Module.finrank ℝ Wᗮ by omega]
    exact fiber_weight_concave κ bm e (heightDomain_open B) hcD ho hn hfin c (by omega)
  intro heq
  exact ⟨c * κ univ,fun z hz => fiber_weight_zero_dim κ e _ c (by omega) (hn z hz)⟩

end P21481
