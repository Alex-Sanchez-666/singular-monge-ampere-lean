import P21481.AngularPotential
import P21481.RayScale
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {e x y : E} {W : Set V}
variable {l a : ℕ} {f : V → ℝ} {D : V → V}

theorem angularRank_scale {d : ℕ} (hd : 2*l = d+a+1) (f : V → ℝ) (D : V → V)
    (e y : E) {r : ℝ} (hr : 0 < r) :
    angularRank e l a f D (r • y) = r^d • angularRank e l a f D y := by
  have hw : angularWeight e l a (r • y) = r^d * angularWeight e l a y := by
    rw [angularWeight,angularWeight,rayMono_scale _ _ hr,real_inner_smul_right,
      hd,pow_succ,pow_add]
    simp only [div_eq_mul_inv,mul_inv]
    field_simp
  simp only [angularRank,sectionAngle_smul V e y hr,hw,real_inner_smul_right,
    norm_smul,Real.norm_of_nonneg hr.le,smul_smul]
  congr 3
  simp only [div_eq_mul_inv,mul_pow,mul_inv]
  field_simp
end P21481
