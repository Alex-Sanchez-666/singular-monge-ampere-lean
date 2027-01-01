import P21481.PlaneCommonGreen
import P21481.PlaneReferenceLow
import P21481.PlaneNearProfile
open MeasureTheory Set Filter
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {f : E → ℝ}

theorem plane_reference_profile {V : Submodule ℝ E} (h : PlaneGrowthData f V)
    (hc : ConvexOn ℝ univ f) (hd : Differentiable ℝ f)
    (hz : f 0 = 0) (hn : ∀ z, 0 ≤ f z)
    (e : V) (he : ‖e‖ = 1) (w : Vᗮ) (hw : ‖w‖ = 1)
    {c : ℝ} (hc' : 0 < c)
    (hg : ∀ P : ℝ, 1 < P → PlaneGreenIdentity (f ∘ planeChart (e:E) (w:E))
      (planeGradient f (e:E) (w:E) (e:E)) (planeGradient f (e:E) (w:E) (w:E)) c P) :
    ∃ T, PlaneCoordinates (f ∘ planeChart (e:E) (w:E))
      (planeGradient f (e:E) (w:E) (e:E)) (planeGradient f (e:E) (w:E) (w:E)) T ∧
      Integrable (planeFluxKernel c 1 T) ((volume.restrict (Ioc (0:ℝ) 1)).prod volume) ∧
      ∀ P : ℝ, 1 < P →
        let μ := (volume.restrict (Ioi (0:ℝ))).prod (volume : Measure ℝ)
        let g := planeFluxKernel c P T - planeFluxKernel c 1 T
        Integrable g μ ∧ (∫ z, g z ∂μ) = 0 := by
  obtain ⟨T,ht,hg'⟩ := plane_common_green hc' hg
  obtain ⟨_,_,hN⟩ := plane_near_profile h hc hd hz hn e he w hw ht hc' _ rfl
  obtain ⟨P,hP,hL⟩ := ((eventually_gt_atTop 1).and hN).exists
  exact ⟨T,ht,plane_reference_low hc' hP.le (hg' P hP).1 hL.1,hg'⟩
end P21481
