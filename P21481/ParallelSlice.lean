import P21481.AxisSplitting
import P21481.FiberHaar
import P21481.ProjectedBallBetween
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def parallelSlice (V : Submodule ℝ E) (K : Set E) (z : V) : Set Vᗮ :=
  {y | (z:E) + (y:E) ∈ K}

omit [MeasurableSpace E] [BorelSpace E] in
theorem slice_witness {V : Submodule ℝ E} {K : Set E} {z : V}
    (hz : z ∈ V.orthogonalProjectionOnto '' K) : (parallelSlice V K z).Nonempty := by
  obtain ⟨x,hx,rfl⟩ := hz
  refine ⟨⟨x - V.starProjection x,V.sub_starProjection_mem_orthogonal x⟩,?_⟩
  change V.starProjection x + (x - V.starProjection x) ∈ K
  rwa [add_comm,sub_add_cancel]

omit [MeasurableSpace E] [BorelSpace E] in
theorem slice_base {V : Submodule ℝ E} {K : Set E} {z : V}
    (hz : (parallelSlice V K z).Nonempty) : z ∈ V.orthogonalProjectionOnto '' K := by
  obtain ⟨y,hy⟩ := hz
  refine ⟨(z:E)+(y:E),hy,?_⟩
  rw [map_add,V.orthogonalProjectionOnto_mem_subspace_eq_self,
    V.orthogonalProjectionOnto_apply_of_mem_orthogonal y.property,add_zero]

theorem slice_mass_mix (V : Submodule ℝ E) (κ : Measure Vᗮ) [κ.IsAddHaarMeasure]
    {K : Set E} (hc : Convex ℝ K) (z w : V) (hw : w ∈ V.orthogonalProjectionOnto '' K)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    ENNReal.ofReal (a^Module.finrank ℝ Vᗮ) * κ (parallelSlice V K z) ≤
      κ (parallelSlice V K (a • z + b • w)) := by
  obtain ⟨y,hy⟩ := slice_witness hw
  have hs : a • parallelSlice V K z ⊆
      (fun q : Vᗮ => q + b • y) ⁻¹' parallelSlice V K (a • z + b • w) := by
    rintro _ ⟨x,hx,rfl⟩
    change (a • (z:E) + b • (w:E)) + (a • (x:E) + b • (y:E)) ∈ K
    have h := hc (show (z:E)+(x:E) ∈ K from hx) (show (w:E)+(y:E) ∈ K from hy) ha hb hab
    rwa [smul_add,smul_add,add_add_add_comm] at h
  have h := measure_mono (μ:=κ) hs
  rw [measure_preimage_add_right,κ.addHaar_smul_of_nonneg ha] at h
  exact h

end P21481
