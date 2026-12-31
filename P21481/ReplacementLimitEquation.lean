import P21481.HessianSmulOn
import P21481.DeterminantLimitKernel
open Set Filter Topology
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem replacement_limit_equation {D : Set E} (ho : IsOpen D) {x : E} (hx : x ∈ D)
    {W Z : E → ℝ} {V : ℕ → E → ℝ} {a : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 0)) (hp : ∀ i, 0 < a i)
    (hw : ∀ y ∈ D, ContDiffAt ℝ 2 W y)
    (hv : ∀ᶠ i in atTop, ∀ y ∈ D, ContDiffAt ℝ 2 (V i) y ∧
      (fderiv ℝ (gradient (V i)) y).det = (fderiv ℝ (gradient W) y).det)
    (ht : Tendsto (fun i => fderiv ℝ (gradient ((a i)⁻¹ • (V i - W))) x)
      atTop (𝓝 (fderiv ℝ (gradient Z) x))) :
    fderiv ℝ (fun T : E →L[ℝ] E => T.det) (fderiv ℝ (gradient W) x)
      (fderiv ℝ (gradient Z) x) = 0 := by
  apply determinant_limit_kernel (V := fun i => fderiv ℝ (gradient (V i)) x) ha hp
  · exact hv.mono fun _ hi => (hi x hx).2
  apply ht.congr'
  filter_upwards [hv] with i hi
  have hV : ∀ y ∈ D, ContDiffAt ℝ 2 (V i) y := fun y hy => (hi y hy).1
  rw [hessian_smul_on ho (U := V i - W) (fun y hy => (hV y hy).sub (hw y hy)) hx,
    hessian_sub_on ho hV hw hx]

end P21481
