import P21481.AngularTraceAE
import Mathlib.Analysis.InnerProductSpace.Trace
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


theorem angular_square_split {x y : E} (m : E) {h : ℝ}
    (hx : ‖x‖ = 1) (hy : ⟪x,y⟫ = h) (hp : 0 < h) :
    ‖y - m‖^2 / h = h - 2 * ⟪x,m⟫ + ‖y - h • x - m‖^2 / h := by
  rw [sub_right_comm y (h • x) m,norm_sub_sq_real (y-m),real_inner_smul_right,
    real_inner_comm x (y-m),inner_sub_right,hy,norm_smul,Real.norm_of_nonneg hp.le,hx]
  field_simp
  ring

theorem angular_dimension_eq {d k : ℕ} {I V A : ℝ}
    (hd : 1 < d) (hk : k ≤ d) (hi : 0 < I) (hv : I ≤ V)
    (hl : ((d:ℝ)-1) * V ≤ A) (hu : A ≤ ((k:ℝ)-1) * I) :
    k = d ∧ V = I := by
  have hd' : (1:ℝ) < d := by exact_mod_cast hd
  have hk' : (k:ℝ) ≤ d := by exact_mod_cast hk
  have he := (mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hd'.le)).trans (hl.trans hu)
  have hkd := le_of_mul_le_mul_right he hi
  have h : (k:ℝ) = d := by linarith
  rw [h] at hu
  exact ⟨by exact_mod_cast h,le_antisymm
    (le_of_mul_le_mul_left (hl.trans hu) (sub_pos.mpr hd')) hv⟩

end P21481
