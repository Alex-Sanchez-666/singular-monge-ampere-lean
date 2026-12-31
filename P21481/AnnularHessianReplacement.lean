import P21481.RegularAnnularReplacement
import P21481.SectionHessianBounds
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem annular_hessian_replacement (μ : Measure E) [μ.IsAddHaarMeasure]
    (dir : AlexandrovDirichlet μ) (cmp : AlexandrovZeroComparison μ)
    (reg : AlexandrovInteriorHalf μ) (hd : 1 < Module.finrank ℝ E) :
    let W := modelRadial (E := E) (Module.finrank ℝ E) (μ.real (ball (0:E) 1))
    ∃ B > (0:ℝ), ∃ M > (0:ℝ), ∃ c > (0:ℝ), ∃ A > (0:ℝ),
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
        ∀ z ∈ D, ‖H y - H z‖ ≤ M * Real.sqrt (‖y-z‖/r) := by
  intro W
  obtain ⟨C,hC,c,hc,a,ha,b,hb,A,hA,h⟩ := regular_annular_replacement μ dir cmp reg hd
  obtain ⟨B,hB,M,hM,hbound⟩ := section_hessian_bounds μ (by omega) ha hb hA hC
  refine ⟨B,hB,M,hM,c,hc,A,hA,?_⟩
  intro x r hr hr' U ε hu he hs hu' hm
  obtain ⟨S,L,g,k,v,_,hi,hv,herr,hma,hl,h1,_,hsmall,hreg⟩ :=
    h x r hr hr' U ε hu he hs hu' hm
  let V := fun w => v w + (k + ⟪g,w⟫)
  have heq : V = removePlane v (-g) (-k) := by
    funext w
    simp only [V,removePlane,inner_neg_left]
    ring
  have hcv : ConvexOn ℝ S V := heq.symm ▸ remove_plane_convex hv.1 (-g) (-k)
  have hsub : ball x (c*r) ⊆ S := by
    intro y hy
    obtain ⟨w,hw,hw'⟩ := h1 (ball_subset_ball (by norm_num : (1/2:ℝ) ≤ 1) (hsmall y hy))
    have hew : w = y := sub_left_inj.mp (L.injective hw')
    rwa [← hew]
  have hi' := hsub.trans (subset_closure.trans hi)
  refine ⟨V,hi',hcv.subset hsub (convex_ball _ _),?_,?_⟩
  · intro F hF hf
    have hz : (0:E) ∉ F := by
      intro h0
      have hh := (hr' 0 (hi' (hF h0))).1
      norm_num at hh
    rw [slopeImage_restrict hcv hsub (by rwa [isOpen_ball.interior_eq]),heq,
      remove_plane_mass,hma F (hF.trans hsub) hf]
    exact model_radial_mass μ (by omega) rfl isOpen_ball (hF.trans hi') hf hz
  intro y hy
  obtain ⟨h2,h3,h4⟩ := hbound r hr L v x g k hl hreg y (hsmall y hy)
  refine ⟨?_,h2,h3,fun z hz => h4 z (hsmall z hz)⟩
  rw [show U y - V y = removePlane U g k y - v y by unfold V removePlane; ring]
  exact herr y (hsub hy)

end P21481
