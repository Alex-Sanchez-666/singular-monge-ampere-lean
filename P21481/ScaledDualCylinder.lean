import P21481.DualCylinder
import P21481.NormalizeDensity
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

omit [FiniteDimensional ℝ E] in
theorem scaled_effective {b : ℝ} (hb : 0 < b) (f : E → ℝ) :
    dualEffective (b • f) = b • dualEffective f := by
  ext y
  constructor
  · rintro ⟨t,ht,hy⟩
    rw [scaled_section hb] at hy
    obtain ⟨z,hz,rfl⟩ := mem_smul_set.mp hy
    exact ⟨z,⟨t/b,div_pos ht hb,hz⟩,rfl⟩
  intro hy
  obtain ⟨z,⟨t,ht,hz⟩,rfl⟩ := mem_smul_set.mp hy
  refine ⟨t*b,mul_pos ht hb,?_⟩
  rw [scaled_section hb,mul_div_cancel_right₀ _ hb.ne']
  exact ⟨z,hz,rfl⟩

theorem scaled_dual_cylinder (V : Submodule ℝ E) (f : E → ℝ)
    {b : ℝ} (hb : 0 < b) :
    let J := closure (Vᗮ.orthogonalProjectionOnto '' dualEffective f)
    let K := closure (Vᗮ.orthogonalProjectionOnto '' dualEffective (b • f))
    IsCompact J → Convex ℝ J → (interior J).Nonempty →
    closure (dualEffective f) = (V : Set E) + Vᗮ.subtype '' J →
    IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧
    closure (dualEffective (b • f)) = (V : Set E) + Vᗮ.subtype '' K := by
  intro J K hj hc hi he
  have hK : K = b • J := by
    unfold K J
    rw [scaled_effective hb,← closure_smul₀]
    congr 1
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨z,hz,rfl⟩ := mem_smul_set.mp hx
      exact ⟨_,mem_image_of_mem _ hz,map_smul _ _ _ |>.symm⟩
    intro hy
    obtain ⟨_,⟨x,hx,rfl⟩,rfl⟩ := mem_smul_set.mp hy
    exact ⟨b • x,⟨x,hx,rfl⟩,map_smul _ _ _⟩
  rw [hK,scaled_effective hb,closure_smul₀,he,interior_smul₀ hb.ne']
  refine ⟨hj.image (show Continuous (fun x : Vᗮ => b • x) by fun_prop),hc.smul b,?_,?_⟩
  · obtain ⟨x,hx⟩ := hi
    exact ⟨b • x,x,hx,rfl⟩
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
