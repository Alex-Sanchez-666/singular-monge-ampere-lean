import P21481.ConeShape
import P21481.GradientHessian
import P21481.AngularGradientValue
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {e y : E} {W : Set V}

theorem cone_jacobian_form {l : ℕ} (a : ℕ) (τ : ℝ) (hl : 0 < l)
    (hw : IsOpen W) (hk : IsCompact (closure W)) (hc : Convex ℝ W) (h0 : 0 ∈ W)
    (hgeom : Module.finrank ℝ V = 1 ∨ PositiveBoundaryCurvature W)
    (hy : y ∈ sectionCone e W) :
    let k := coneKernel (l:ℝ)⁻¹ (gaugeSq W)
    let f := coneFactor a τ k
    let F := angularRank e l a f (coneFactorD a τ k)
    (fderiv ℝ F y).toLinearMap.IsSymmetric ∧
      ∀ v, ⟪fderiv ℝ F y v,v⟫ = lineSecond (angularPotential e l a f) y v := by
  intro k f F
  obtain ⟨hs,_,_,_,_,_⟩ := gaugeSq_bounds hc (hw.mem_nhds h0)
    (hk.isBounded.subset subset_closure) (curved_of_geometry hw hc h0 hgeom)
  have ht : Continuous (gaugeSq W) := (continuous_gauge hc (hw.mem_nhds h0)).pow 2
  have hne (z : V) (h : 0 < gaugeSq W z) : z ≠ 0 := by intro he; simp [he,gaugeSq] at h
  have hker : ContDiffOn ℝ ∞ k W :=
    fun z h => (coneKernel_smooth ht (by positivity : 0 < (l:ℝ)⁻¹)
      (fun y hy => hs y (hne y hy)) ((gaugeSq_sublevel hw hc h0 z).mp h)).contDiffWithinAt
  have hf := coneFactor_smooth a τ hw hc h0 hker
  have hu := (sectionCone_open e hw).mem_nhds hy
  have he : F =ᶠ[𝓝 y] gradient (angularPotential e l a f) := by
    filter_upwards [hu] with z hz
    have h : HasGradientAt (angularPotential e l a f) (F z) z :=
      angularPotential_deriv l a hz.1 (coneFactor_deriv a τ hz.2 hw hc h0 hker)
    exact h.gradient.symm
  rw [he.fderiv_eq]
  exact gradient_hessian_form ((angularPotential_smooth e l a hw hf).contDiffAt hu)
end P21481
