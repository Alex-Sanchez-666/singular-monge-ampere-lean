import P21481.PlaneLowFluxSlice
import P21481.PlaneHeightBudget
import P21481.PlaneNearJoint
open MeasureTheory Set
namespace P21481

theorem plane_low_flux_error {U X Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    (h : PlaneCoordinates U X Y T) {c P H A C : ℝ}
    (hc : 0 < c) (hp : 0 < P) (hh : 0 < H) (ha : 0 < A) (hC : 0 ≤ C)
    (hs : Real.sqrt (4*c*H) ≤ P) (hl : Real.sqrt H ≤ P)
    (hn : ∀ t : ℝ, 1 ≤ t → ∀ p : ℝ, |p| ≤ 2*(t*P) → |T p 0| ≤ C*P*A*t^2)
    (hm : ∀ t : ℝ, 1 ≤ t → ∀ p v : ℝ, |p| ≤ 2*(t*P) → |v| ≤ H →
      |Y (T p v,v)| ≤ C*(A*P/Real.sqrt H)*t) :
    let μ := (volume.restrict (Ioc (0:ℝ) H)).prod (volume : Measure ℝ)
    let f := fun z : ℝ × ℝ => deriv (fun x => planePhi c P x z.1) z.2 *
      (planeNearFlux T z.1 z.2 - Real.arsinh (T z.2 0/z.1))
    Integrable f μ ∧ |∫ z, f z ∂μ| ≤ 4988928*C*A := by
  intro μ f
  have hr := Real.sqrt_pos.mpr hh
  have ht : Continuous (fun z : ℝ × ℝ => T z.2 0) :=
    h.continuous.comp (continuous_snd.prodMk continuous_const)
  have hmeas : AEStronglyMeasurable f μ := by
    have hcont : ContinuousOn f (Ioc 0 H ×ˢ (univ : Set ℝ)) := by
      intro z hz
      exact ((plane_phi_joint1 hc hz.1.1 hp z.2).mul ((plane_near_joint h z.1 hz.1.1 z.2).sub
        (Real.continuous_arsinh.continuousAt.comp (ht.continuousAt.div continuousAt_fst
          hz.1.1.ne')))).continuousWithinAt
    unfold μ
    nth_rw 2 [← Measure.restrict_univ (μ := (volume : Measure ℝ))]
    rw [Measure.prod_restrict]
    exact hcont.aestronglyMeasurable (measurableSet_Ioc.prod MeasurableSet.univ)
  have ha' : A ≤ A*P/Real.sqrt H :=
    (le_div_iff₀ hr).mpr (mul_le_mul_of_nonneg_left hl ha.le)
  rw [show 4988928*C*A = 2494464*C*(A*P/Real.sqrt H)/P*(2*Real.sqrt H) by
    field_simp; ring]
  apply plane_height_budget hh hmeas
  intro y hy
  have hs' := (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hy.2
    (by positivity : 0 ≤ 4*c))).trans hs
  apply plane_low_flux_slice h hc hp hy.1 (ha.trans_le ha') hC hs'
    ((Real.sqrt_le_sqrt hy.2).trans hl)
  · intro t ht' p hp'
    exact (hn t ht' p hp').trans (by gcongr)
  exact fun t ht' p v hp' hv => hm t ht' p v hp' (hv.trans hy.2)
end P21481
