import P21481.AngleAcceleration
import P21481.WeightedSecond
import P21481.RayMonoSecond
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {e y : E} {W : Set V}

theorem angularPotential_second {f : V → ℝ} (l a : ℕ) (hb : 0 < ⟪e,y⟫)
    (hf : ContDiffAt ℝ ∞ f (sectionAngle V e y)) (v : E) :
    let w := sectionAngle V e y
    let u := angleDerivative V e y v
    lineSecond (angularPotential e l a f) y v =
      rayMono e l a y * (f w * radialRatio e l a y v +
        2*(rayLog e l a y v - ⟪e,v⟫/⟪e,y⟫)*lineFirst f w u + lineSecond f w u) := by
  intro w u
  have h := weighted_composition_second (rayMono_smooth_at hb l a)
    (sectionAngle_smooth V hb) hf v
  rw [rayMono_second hb,(sectionAngle_deriv V hb).fderiv,sectionAngle_second V hb] at h
  unfold lineFirst at h
  rw [(rayMono_deriv hb l a).fderiv,smul_apply,smul_eq_mul,
    map_smul,smul_eq_mul] at h
  unfold angularPotential w u lineFirst
  rw [h]
  ring
end P21481
