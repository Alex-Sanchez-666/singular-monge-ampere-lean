import P21481.PlaneLowKernel
import P21481.PlaneIntegralPerturbation
import P21481.PlaneLowModel
open MeasureTheory Set
namespace P21481

theorem plane_low_convolved {c P Y C : ℝ} (hc : 0 < c) (hp : 0 < P) (hC : 1 ≤ C)
    {q : ℝ → ℝ} (hq : Measurable q) (ha : 0 < planeA q P)
    (hy : P * planeA q P ≤ Y) (hs : Real.sqrt (4*c*Y) ≤ P)
    (hg : ∀ p, |q p|/(P*planeA q P) ≤ C*((P+|p|)/P)*Real.sqrt ((P+|p|)/P)) :
    Integrable (fun z : ℝ × ℝ => deriv (fun x => planePhi c P x z.1) z.2 *
        Real.arsinh (q z.2/z.1)) ((volume.restrict (Ioc 0 Y)).prod volume) ∧
    |-(∫ y in Ioc 0 Y, ∫ p, deriv (fun x => planePhi c P x y) p * Real.arsinh (q p/y)) -
      planeA q P * Real.log (Y/(P*planeA q P))| ≤
        (96*(1+C*(C+8))+38784*C)*planeA q P := by
  let μ := (volume.restrict (Ioc (0:ℝ) Y)).prod (volume : Measure ℝ)
  let f := fun z : ℝ × ℝ => deriv (fun x => planePhi c P x z.1) z.2 * Real.arsinh (q z.2/z.1)
  let g := fun z : ℝ × ℝ => deriv (planeK (P^2)) z.2 * Real.arsinh (q z.2/z.1)
  obtain ⟨hi,hb⟩ := plane_low_model hp hC hq ha hy hg
  have hi' : Integrable g μ := hi.swap
  have hv : (∫ z, g z ∂μ) = ∫ y in Ioc 0 Y, ∫ p, deriv (planeK (P^2)) p *
      Real.arsinh (q p/y) := integral_prod g hi'
  rw [← hv] at hb
  have hd := plane_low_kernel hc hp ((mul_pos hp ha).trans_le hy) hs
    (zero_le_one.trans hC) ha hq hg
  dsimp only at hd
  simp_rw [sub_mul] at hd
  obtain ⟨hf,he⟩ := plane_integral_perturbation (f := f) hi' hd.1 hb hd.2
  refine ⟨hf,?_⟩
  rw [integral_prod f hf] at he
  rw [add_mul]
  exact he
end P21481
