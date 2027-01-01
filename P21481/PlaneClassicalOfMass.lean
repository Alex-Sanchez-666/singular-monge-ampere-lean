import P21481.PlaneInteriorDet
import P21481.PlaneFrameDet
import P21481.PlaneFrameNorm
import P21481.PlaneGradientJet
import P21481.PlaneFormSign
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem plane_classical_of_mass [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (reg : StrictInteriorTwo μ) (hd : Module.finrank ℝ E = 2)
    (u : EntirePotential μ) {D : ℝ} (hD : 0 < D)
    (hu : u.ν = ENNReal.ofReal D • singularRadialMeasure μ)
    (hs : StrictConvexOn ℝ univ u.f) (h0 : DifferentiableAt ℝ u.f 0)
    {e w : E} (he : ‖e‖ = 1) (hw : ‖w‖ = 1) (ho : ⟪e,w⟫ = 0) :
    Differentiable ℝ u.f ∧ PlaneClassical u.f e w (D/(2*μ.real (ball (0:E) 1))) := by
  have hr := fun {x : E} (hx : x ≠ 0) => plane_interior_det μ reg hd u hD hu hs hx
  have hf : Differentiable ℝ u.f := by
    intro x
    by_cases hx : x = 0
    · rwa [hx]
    exact (hr hx).1.differentiableAt (by norm_num)
  have hn (x y : ℝ) (hy : y ≠ 0) : planeChart e w (x,y) ≠ 0 := by
    apply norm_pos_iff.mp
    rw [plane_frame_norm he hw ho]
    positivity
  refine ⟨hf,?_,fun x y hy => (plane_gradient_jet e w e (x,y) (hr (hn x y hy)).1).2⟩
  intro x y hy
  let z := planeChart e w (x,y)
  let A := fderiv ℝ (gradient u.f) z
  obtain ⟨hc,ha⟩ := hr (hn x y hy)
  have sym := local_hessian_symm hc
  have hdet := plane_frame_det hd he hw ho A sym
  have hv : 0 < μ.real (ball (0:E) 1) := inv_pos.mp (ball_density_pos μ)
  have hp : 0 < |A.det| := by
    apply lt_of_lt_of_eq _ ha.symm
    have hz' := norm_pos_iff.mpr (hn x y hy)
    positivity
  obtain ⟨ha',hp'⟩ := plane_form_sign A sym (entire_hessian_nonneg_at u.convex hf hc) e w
    (hdet ▸ abs_pos.mp hp)
  have hb : ⟪A w,e⟫ = ⟪A e,w⟫ := (real_inner_comm _ _).trans (sym e w).symm
  refine ⟨⟪A e,e⟫,⟪A e,w⟫,⟪A w,w⟫,ha',?_,(plane_gradient_jet e w w (x,y) hc).1,?_⟩
  · rw [← hb]
    exact (plane_gradient_jet e w e (x,y) hc).1
  · rw [← hdet,← abs_of_pos (hdet.symm ▸ hp' : 0 < A.det),← plane_frame_norm he hw ho]
    exact ha

end
end P21481
