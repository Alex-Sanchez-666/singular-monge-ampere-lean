import P21481.EllipticOfDensity
import P21481.ModelHessianDet
import P21481.AnnularHessianReplacement
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem elliptic_annular_replacement (μ : Measure E) [μ.IsAddHaarMeasure]
    (dir : AlexandrovDirichlet μ) (cmp : AlexandrovZeroComparison μ)
    (reg : AlexandrovInteriorHalf μ) (hd : 1 < Module.finrank ℝ E) :
    let W := modelRadial (E := E) (Module.finrank ℝ E) (μ.real (ball (0:E) 1))
    ∃ m > (0:ℝ), ∃ B > (0:ℝ), ∃ M > (0:ℝ), ∃ c > (0:ℝ), ∃ A > (0:ℝ),
    ∀ x : E, ∀ r > (0:ℝ), (∀ y ∈ ball x r, ‖y‖ ∈ Ioo (1/2:ℝ) 2) →
    ∀ (U : E → ℝ) (ε : ℝ), ConvexOn ℝ (ball x r) U → 0 ≤ ε → ε ≤ 1/2 →
    (∀ y ∈ ball x r, |U y - W y| ≤ A*r^2/8) →
    (∀ D ⊆ ball x r, MeasurableSet D →
      ENNReal.ofReal (1-ε) * μ (slopeImage (ball x r) W D) ≤ μ (slopeImage (ball x r) U D) ∧
      μ (slopeImage (ball x r) U D) ≤ ENNReal.ofReal (1+ε) * μ (slopeImage (ball x r) W D)) →
    ∃ V : E → ℝ,
      let D := ball x (c*r)
      let H := fderiv ℝ (gradient V)
      D ⊆ ball x r ∧ ConvexOn ℝ D V ∧
      (∀ F ⊆ D, MeasurableSet F → μ (slopeImage D V F) = singularRadialMeasure μ F) ∧
      ∀ y ∈ D, |U y - V y| ≤ 4*A*ε*r^2 ∧ ContDiffAt ℝ 2 V y ∧ ‖H y‖ ≤ B ∧
        (H y).det = (fderiv ℝ (gradient W) y).det ∧ (H y).toLinearMap.IsSymmetric ∧
        (∀ w, m*‖w‖^2 ≤ ⟪H y w,w⟫ ∧ ⟪H y w,w⟫ ≤ B*‖w‖^2) ∧
        ∀ z ∈ D, ‖H y - H z‖ ≤ M * Real.sqrt (‖y-z‖/r) := by
  intro W
  let d := Module.finrank ℝ E
  let ω := μ.real (ball (0:E) 1)
  have hω : 0 < ω := inv_pos.mp (ball_density_pos μ)
  have hd' : (1:ℝ) < d := by exact_mod_cast hd
  let f := fun y : E => ((d:ℝ)*ω)⁻¹ * ‖y‖^(1-(d:ℝ))
  obtain ⟨a,ha,_,_,_,_,hlo,_⟩ := annular_density_bounds
    (K := ((d:ℝ)*ω)⁻¹) (p := 1-(d:ℝ)) (by positivity) (by linarith)
  obtain ⟨B,hB,M,hM,c,hc,A,hA,h⟩ := annular_hessian_replacement μ dir cmp reg hd
  refine ⟨a/B^(d-1),by positivity,B,hB,M,hM,c,hc,A,hA,?_⟩
  intro x r hr hr' U ε hu he hs hu' hm
  obtain ⟨V,hi,hcv,hma,hest⟩ := h x r hr hr' U ε hu he hs hu' hm
  refine ⟨V,hi,hcv,hma,?_⟩
  intro y hy
  have hnorm := hr' y (hi hy)
  have hn : y ≠ 0 := by
    intro hz
    have := hnorm.1
    rw [hz,norm_zero] at this
    norm_num at this
  have hf : ContinuousAt f y := continuousAt_const.mul
    (continuousAt_id.norm.rpow_const (Or.inl (norm_ne_zero_iff.mpr hn)))
  obtain ⟨herr,h2,hb,hh⟩ := hest y hy
  obtain ⟨hdet,hsym,hform⟩ := elliptic_of_density μ isOpen_ball hcv
    (fun z hz => (hest z hz).2.1) (by
      intro F hF hf'
      rw [hma F hF hf',singularRadialMeasure,withDensity_apply _ hf'])
    hy hf ha (hlo _ (Ioo_subset_Icc_self hnorm)).1 hB hb
  exact ⟨herr,h2,hb,hdet.trans (model_hessian_det (by omega) rfl hω hn).symm,hsym,hform,hh⟩

end P21481
