import P21481.PlaneLowPoint
import P21481.PlanePhiLowMeasurable
import P21481.PlaneProductError
open MeasureTheory Set
namespace P21481

theorem plane_low_kernel {c P Y C A : ℝ} (hc : 0 < c) (hp : 0 < P) (hy : 0 < Y)
    (hs : Real.sqrt (4*c*Y) ≤ P) (hC : 0 ≤ C) (ha : 0 < A)
    {q : ℝ → ℝ} (hq : Measurable q)
    (hg : ∀ p, |q p|/(P*A) ≤ C*((P+|p|)/P)*Real.sqrt ((P+|p|)/P)) :
    let μ := (volume.restrict (Ioc (0:ℝ) Y)).prod (volume : Measure ℝ)
    let f := fun z : ℝ × ℝ =>
      (deriv (fun x => planePhi c P x z.1) z.2 - deriv (planeK (P^2)) z.2) *
        Real.arsinh (q z.2/z.1)
    Integrable f μ ∧ |∫ z, f z ∂μ| ≤ 38784*C*A := by
  intro μ f
  have hb (y : ℝ) (h : y ∈ Ioc 0 Y) (p : ℝ) :
      ‖f (y,p)‖ ≤ (9696*C*A*Real.sqrt (4*c)/P^2 / Real.sqrt y) * planeWeight P p := by
    have hs' := (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h.2
      (by positivity : 0 ≤ 4*c))).trans hs
    exact plane_low_point hc hp h.1 hs' hC ha p _ (hg p)
  obtain ⟨hi,he⟩ := plane_product_error hy hp _ (plane_phi_low_measurable hc hp hq) hb
  refine ⟨hi,he.trans ?_⟩
  rw [Real.sqrt_mul (by positivity : 0 ≤ 4*c)] at hs
  calc
    _ = 38784*C*A*(Real.sqrt (4*c)*Real.sqrt Y)/P := by field_simp; ring
    _ ≤ _ := (div_le_iff₀ hp).mpr (mul_le_mul_of_nonneg_left hs (by positivity))
end P21481
