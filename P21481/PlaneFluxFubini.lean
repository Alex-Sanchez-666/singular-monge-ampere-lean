import P21481.PlaneLinearSlice
import P21481.PlaneGreenDifference
open MeasureTheory Set Filter
namespace P21481
noncomputable section

def planeFluxRow (c P : ℝ) (T : ℝ → ℝ → ℝ) (y : ℝ) :=
  ∫ p, planeFluxKernel c P T (y,p)

def planeMomentRow (c P : ℝ) (T : ℝ → ℝ → ℝ) (y : ℝ) :=
  planeSmoothedMoment c P y (fun p => T p 0)/y

def planeFluxError (c P : ℝ) (T : ℝ → ℝ → ℝ) (z : ℝ × ℝ) :=
  deriv (fun x => planePhi c P x z.1) z.2 * (planeNearFlux T z.1 z.2 - T z.2 0/z.1)

theorem plane_flux_fubini {c P H D M : ℝ} {T : ℝ → ℝ → ℝ}
    (hc : 0 < c) (hp : 1 ≤ P) (hh : 0 < H) (hm : 0 < M)
    (hq : Continuous (fun p => T p 0)) (hg : ∀ p, |T p 0| ≤ M*(1+|p|)^2)
    (hl : Integrable (planeFluxKernel c P T) ((volume.restrict (Ioc (0:ℝ) H)).prod volume))
    (hi : Integrable (planeFluxError c P T) ((volume.restrict (Ioi H)).prod volume))
    (hd : (∫ z, |planeFluxError c P T z| ∂((volume.restrict (Ioi H)).prod volume)) ≤ D) :
    (∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)), Integrable (fun p => planeFluxKernel c P T (y,p))) ∧
    IntegrableOn (planeFluxRow c P T) (Ioc 0 H) ∧
    IntegrableOn (planeFluxRow c P T + planeMomentRow c P T) (Ioi H) ∧
    |∫ y in Ioi H, (planeFluxRow c P T + planeMomentRow c P T) y| ≤ D := by
  have he : ∀ᵐ y ∂volume.restrict (Ioi H),
      Integrable (fun p => planeFluxKernel c P T (y,p)) ∧
      (∫ p, planeFluxError c P T (y,p)) = (planeFluxRow c P T + planeMomentRow c P T) y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,hi.prod_right_ae] with y hy h1
    let l := fun p => deriv (fun x => planePhi c P x y) p * (T p 0/y)
    obtain ⟨h2,h3⟩ := plane_linear_slice hc hp (hh.trans hy) hm hq hg
    have eq : (fun p => planeFluxKernel c P T (y,p)) =
        (fun p => planeFluxError c P T (y,p)) + l := by
      funext p
      simp only [planeFluxKernel,planeFluxError,l,Pi.add_apply,mul_sub,sub_add_cancel]
    constructor
    · rw [eq]
      exact h1.add h2
    rw [Pi.add_apply,planeFluxRow,eq,integral_add' h1 (show Integrable l from h2)]
    change (∫ p, l p) = -planeMomentRow c P T y at h3
    rw [h3]
    ring
  have ha : (fun y => ∫ p, planeFluxError c P T (y,p)) =ᵐ[volume.restrict (Ioi H)]
      planeFluxRow c P T + planeMomentRow c P T := he.mono fun _ h => h.2
  refine ⟨?_,hl.integral_prod_left,hi.integral_prod_left.congr ha,?_⟩
  · rw [← Ioc_union_Ioi_eq_Ioi hh.le,ae_restrict_union_iff]
    exact ⟨hl.prod_right_ae,he.mono fun _ h => h.1⟩
  rw [← integral_congr_ae ha,← integral_prod _ hi,← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  simpa only [Real.norm_eq_abs] using hd
end
end P21481
