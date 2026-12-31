import P21481.DyadicGauge
open TopologicalSpace Metric Set Filter Topology
open scoped Pointwise RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem gauge_radial_scalar {r t h : ℝ} {d : ℕ}
    (hr : 0 < r) (ht : 0 < t)
    (he : r * (t * h) = (d+1:ℝ) * t^(d+1)) :
    0 < h ∧ r = (d+1:ℝ) * t^d / h := by
  have hh : r * h = (d+1:ℝ) * t^d := by
    apply mul_right_cancel₀ ht.ne'
    rw [pow_succ] at he
    linarith
  have hp : 0 < h := pos_of_mul_pos_right (hh.symm ▸ (by positivity : 0 < (d+1:ℝ) * t^d)) hr.le
  exact ⟨hp,(eq_div_iff hp.ne').mpr hh⟩

end P21481
