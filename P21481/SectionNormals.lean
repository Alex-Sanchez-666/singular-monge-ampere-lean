import P21481.SectionPolar
import P21481.SectionSpan
import P21481.RankSublevel
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {e x y : E} {W : Set V}

theorem sectionCone_normals (he : ‖e‖ = 1) (ho : e ∈ Vᗮ) (h0 : 0 ∈ W) :
    outerNormals (sectionCone e W) 0 = sectionPolar e W := by
  ext x
  constructor
  · intro hx
    apply sectionPolar_of_nonpos he ho h0
    intro y hy
    simpa using hx y hy
  intro hx y hy
  rw [sub_zero]
  exact sectionPolar_nonpos hx hy

theorem sectionSublevel_normals (he : ‖e‖ = 1) (ho : e ∈ Vᗮ) (h0 : 0 ∈ W)
    (hb : Bornology.IsBounded W) {F : E → E} {d : ℕ} (hd : 0 < d)
    (hF : ∀ z ∈ sectionCone e W, ∀ r : ℝ, 0 < r → F (r • z) = r^d • F z) :
    let X := rankSublevel (sectionCone e W) F
    outerNormals X 0 = sectionPolar e W ∧
      Module.finrank ℝ (Submodule.span ℝ (outerNormals X 0)) = Module.finrank ℝ V + 1 ∧
      (0:E) ∈ frontier X := by
  intro X
  have hc : ∀ z ∈ sectionCone e W, ∀ r : ℝ, 0 < r → r • z ∈ sectionCone e W :=
    fun _ hz _ hr => sectionCone_smul hz hr
  have hn : outerNormals X 0 = sectionPolar e W :=
    (rankSublevel_normals hd hc hF).trans (sectionCone_normals he ho h0)
  refine ⟨hn,by rw [hn,sectionPolar_dimension he ho hb],?_,?_⟩
  · have hm : e ∈ sectionCone e W := by simpa using sectionCone_vector he ho h0
    have ht : Tendsto (fun r : ℝ => r • e) (𝓝[>] 0) (𝓝 (0:E)) := by
      have hh : Continuous (fun r : ℝ => r • e) := by fun_prop
      have hl := hh.continuousWithinAt (s:=Ioi 0) (x:=(0:ℝ))
      change Tendsto (fun r : ℝ => r • e) (𝓝[>] 0) (𝓝 ((0:ℝ) • e)) at hl
      rwa [zero_smul] at hl
    exact mem_closure_of_tendsto ht (rankSublevel_short hd hc hF hm)
  intro h
  have := (show (0:E) ∈ X from interior_subset h).1.1
  simp at this
end P21481
