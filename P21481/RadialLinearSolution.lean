import P21481.AngularLaplacianPair
import P21481.ProjectedModeVanish
open Metric Set
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Classical polar form of the linearized equation, multiplied by d r².
The two radial derivatives are pointwise in direction and continuous
in radius with the uniform norm on the compact unit sphere. -/
def RadialLinearSolution (Z : E → ℝ) : Prop :=
  let d := (Module.finrank ℝ E:ℝ)
  ∃ F G H V : ℝ → C(sphere (0:E) 1,ℝ),
    (∀ r > 0, ∀ θ : sphere (0:E) 1, F r θ = Z (r • (θ:E))) ∧
    ContinuousOn G (Ioi 0) ∧ ContinuousOn H (Ioi 0) ∧
    (∀ r > 0, ∀ θ, HasDerivAt (fun t => F t θ) (G r θ) r) ∧
    (∀ r > 0, ∀ θ, HasDerivAt (fun t => G t θ) (H r θ) r) ∧
    (∀ r > 0, AngularLaplacianPair (F r) (V r)) ∧
    ∀ r > 0, ∀ θ, d*r^2*H r θ + (d-1)*r*G r θ + V r θ = 0

theorem radial_trace_bound {Z : E → ℝ} {F : ℝ → C(sphere (0:E) 1,ℝ)}
    (hf : ∀ r > 0, ∀ θ : sphere (0:E) 1, F r θ = Z (r • (θ:E)))
    {C κ : ℝ} (hc : 0 ≤ C) (hz : ∀ x ≠ (0:E), |Z x| ≤ C*‖x‖^κ) :
    ∀ r > 0, ‖F r‖ ≤ C*r^κ := by
  intro r hr
  apply (ContinuousMap.norm_le _ (by positivity : 0 ≤ C*r^κ)).mpr
  intro θ
  have hn : ‖(θ:E)‖ = 1 := by simp
  have he : ‖r • (θ:E)‖ = r := by rw [norm_smul,Real.norm_of_nonneg hr.le,hn,mul_one]
  rw [hf r hr,Real.norm_eq_abs]
  have hp : r • (θ:E) ≠ 0 := norm_pos_iff.mp (by rw [he]; exact hr)
  simpa only [he] using hz _ hp

end P21481
