import P21481.PlaneSourceNear
open MeasureTheory Set Filter
namespace P21481
noncomputable def planeFluxKernel (c P : ℝ) (T : ℝ → ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  deriv (fun x => planePhi c P x z.1) z.2 * planeNearFlux T z.1 z.2

theorem plane_green_difference {U X Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    (h : PlaneCoordinates U X Y T) {c P : ℝ} (hc : 0 < c) (hp : 1 < P)
    (hi : Integrable (Function.uncurry (planeSource c P (planeAverage (planeLegendre U T)) (planeQ T)))
      ((volume.restrict (Ioi 0)).prod volume))
    (he : (∫ y in Ioi (0:ℝ), ∫ p, deriv (planeRow c P y) p * planeNearFlux T y p) = 0) :
    let μ := (volume.restrict (Ioi (0:ℝ))).prod (volume : Measure ℝ)
    let g := planeFluxKernel c P T - planeFluxKernel c 1 T
    Integrable g μ ∧ (∫ z, g z ∂μ) = 0 := by
  intro μ g
  have hd (y p : ℝ) (hy : 0 < y) :
      g (y,p) = deriv (planeRow c P y) p * planeNearFlux T y p := by
    have hh : deriv (planeRow c P y) p = _ :=
      deriv_sub (planePhi_dp hc hy (zero_lt_one.trans hp) p) (planePhi_dp hc hy one_pos p)
    simp only [g,Pi.sub_apply,planeFluxKernel,hh,sub_mul]
  have hg : Integrable g μ := by
    apply hi.congr
    have ha : ∀ᵐ z : ℝ × ℝ ∂μ, z.1 ∈ Ioi (0:ℝ) :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [ha] with z hz
    exact (plane_transformed_source h hz z.2).trans (hd z.1 z.2 hz).symm
  refine ⟨hg,?_⟩
  rw [integral_prod _ hg]
  refine Eq.trans ?_ he
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  exact integral_congr_ae (Eventually.of_forall fun p => hd y p hy)
end P21481
