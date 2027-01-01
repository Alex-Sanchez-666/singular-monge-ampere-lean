import P21481.PlaneGreenDifference
open MeasureTheory Set Filter
namespace P21481

theorem plane_row_fubini {f g : ℝ × ℝ → ℝ}
    (hf : ∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)), Integrable (fun p => f (y,p)))
    (hg : ∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)), Integrable (fun p => g (y,p)))
    (hi : Integrable (f-g) ((volume.restrict (Ioi (0:ℝ))).prod volume))
    (he : (∫ z, (f-g) z ∂((volume.restrict (Ioi (0:ℝ))).prod volume)) = 0) :
    let d := (fun y => ∫ p, f (y,p)) - (fun y => ∫ p, g (y,p))
    IntegrableOn d (Ioi 0) ∧ (∫ y in Ioi 0, d y) = 0 := by
  intro d
  have ha : (fun y => ∫ p, (f-g) (y,p)) =ᵐ[volume.restrict (Ioi (0:ℝ))] d := by
    filter_upwards [hf,hg] with y h1 h2
    exact integral_sub h1 h2
  rw [integral_prod _ hi] at he
  exact ⟨hi.integral_prod_left.congr ha,(integral_congr_ae ha.symm).trans he⟩
end P21481
