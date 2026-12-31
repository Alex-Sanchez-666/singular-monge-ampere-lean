import P21481.DualRadius
import P21481.SupportHessianSphere
import P21481.BallSupport
open TopologicalSpace Set Metric Filter Topology
open scoped RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem angular_normalization {d : ℕ} (hn : 0 < d) {r h ρ : ℝ} (hr : 0 < r)
    (hh : 0 < h) (hp : 0 < ρ) (he : r = (d+1:ℝ) * ρ^d / h)
    (Y : E) (A B : E →L[ℝ] E)
    (hi : ∀ v, B v = dualRadius d (r*h) • A v +
      (dualRadius d (r*h) / ((d:ℝ) * (r*h)) * ⟪Y,v⟫) • Y) :
    ∀ v, B v = (ρ/r) • ((r • A) v + ((1 / ((d:ℝ)*h)) * ⟪Y,v⟫) • Y) := by
  have ha : dualRadius d (r*h) = ρ := by
    unfold dualRadius
    rw [he,div_mul_cancel₀ _ hh.ne',mul_div_cancel_left₀ _ (by positivity),
      Real.pow_rpow_inv_natCast hp.le hn.ne']
  intro v
  rw [hi,ha,smul_apply,smul_add,smul_smul,div_mul_cancel₀ _ hr.ne',smul_smul]
  congr 2
  field_simp

end P21481
