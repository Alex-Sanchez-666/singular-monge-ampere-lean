import P21481.PlaneLowFluxError
import P21481.PlaneLowSlopeWindow
import P21481.PlaneLowConvolved
open MeasureTheory Set
namespace P21481

/-- Low-height term of the logarithmic balance, with explicit slope hypotheses. -/
theorem plane_near_flux_balance {U X Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    (h : PlaneCoordinates U X Y T) {c P H A C : ℝ}
    (hc : 0 < c) (hp : 0 < P) (hC : 1 ≤ C)
    (he : A = planeA (fun p => T p 0) P) (ha : 0 < A)
    (hy : P*A ≤ H) (hs : Real.sqrt (4*c*H) ≤ P) (hl : Real.sqrt H ≤ P)
    (hg : ∀ p, |T p 0|/(P*A) ≤ C*((P+|p|)/P)*Real.sqrt ((P+|p|)/P))
    (hm : ∀ t : ℝ, 1 ≤ t → ∀ p v : ℝ, |p| ≤ 2*(t*P) → |v| ≤ H →
      |Y (T p v,v)| ≤ C*(A*P/Real.sqrt H)*t) :
    Integrable (fun z : ℝ × ℝ => deriv (fun x => planePhi c P x z.1) z.2 *
        planeNearFlux T z.1 z.2) ((volume.restrict (Ioc 0 H)).prod volume) ∧
    |-(∫ y in Ioc 0 H, ∫ p, deriv (fun x => planePhi c P x y) p * planeNearFlux T y p) -
      A * Real.log (H/(P*A))| ≤ (96*(1+C*(C+8))+44939136*C)*A := by
  let μ := (volume.restrict (Ioc (0:ℝ) H)).prod (volume : Measure ℝ)
  let f := fun z : ℝ × ℝ => deriv (fun x => planePhi c P x z.1) z.2 * planeNearFlux T z.1 z.2
  let g := fun z : ℝ × ℝ => deriv (fun x => planePhi c P x z.1) z.2 * Real.arsinh (T z.2 0/z.1)
  have hq : Continuous (fun p => T p 0) := h.continuous.comp (continuous_id'.prodMk continuous_const)
  have hmodel := plane_low_convolved hc hp hC hq.measurable
    (he ▸ ha) (he ▸ hy) hs (he ▸ hg)
  rw [← he] at hmodel
  obtain ⟨hi,hb⟩ := hmodel
  have hv : (∫ z, g z ∂μ) = ∫ y in Ioc 0 H, ∫ p, deriv (fun x => planePhi c P x y) p *
      Real.arsinh (T p 0/y) := integral_prod g hi
  rw [← hv] at hb
  have hc' := zero_le_one.trans hC
  have hd := plane_low_flux_error h hc hp ((mul_pos hp ha).trans_le hy) ha
    (by positivity : 0 ≤ 9*C) hs hl (plane_low_slope_window hp ha hc' hg)
    (fun t ht p v h1 h2 => (hm t ht p v h1 h2).trans (by
      have ht' := zero_le_one.trans ht
      gcongr
      linarith))
  dsimp only at hd
  simp_rw [mul_sub] at hd
  obtain ⟨hf,hh⟩ := plane_integral_perturbation (f := f) (g := g) hi hd.1 hb hd.2
  refine ⟨hf,?_⟩
  rw [integral_prod f hf] at hh
  exact hh.trans_eq (by ring)
end P21481
