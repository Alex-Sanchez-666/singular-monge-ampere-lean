import P21481.ScaledDualCylinder
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

omit [FiniteDimensional ℝ E] in
theorem rescale_slope_cylinder (V : Submodule ℝ E) (f : E → ℝ)
    {b : ℝ} (hb : 0 < b) {J : Set Vᗮ}
    (hj : IsCompact J) (hc : Convex ℝ J) (hi : (interior J).Nonempty)
    (he : closure (slopeImage univ f univ) = (V : Set E) + Vᗮ.subtype '' J) :
    ∃ K : Set Vᗮ, IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧
      closure (slopeImage univ (b • f) univ) = (V : Set E) + Vᗮ.subtype '' K := by
  refine ⟨b • J,hj.image (show Continuous (fun x : Vᗮ => b • x) by fun_prop),hc.smul b,?_,?_⟩
  · rw [interior_smul₀ hb.ne']
    obtain ⟨x,hx⟩ := hi
    exact ⟨b • x,x,hx,rfl⟩
  rw [scaled_support_image hb,closure_smul₀,he]
  ext x
  constructor
  · intro hx
    obtain ⟨_,⟨y,hy,_,⟨z,hz,rfl⟩,rfl⟩,rfl⟩ := mem_smul_set.mp hx
    exact ⟨b • y,V.smul_mem _ hy,_,⟨b • z,⟨z,hz,rfl⟩,rfl⟩,(smul_add b y (z:E)).symm⟩
  rintro ⟨y,hy,_,⟨z,hz,rfl⟩,rfl⟩
  obtain ⟨w,hw,rfl⟩ := mem_smul_set.mp hz
  refine ⟨b⁻¹ • y + (w:E),⟨_,V.smul_mem _ hy,_,⟨w,hw,rfl⟩,rfl⟩,?_⟩
  change b • (b⁻¹ • y + (w:E)) = y + b • (w:E)
  rw [smul_add,smul_inv_smul₀ hb.ne']

end P21481
