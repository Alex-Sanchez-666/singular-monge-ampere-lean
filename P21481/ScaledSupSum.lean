import P21481.EllipticAnnularReplacement
import P21481.DeterminantLinearization
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem scaled_sup_sum {D : Set E} (hne : D.Nonempty) {r J : ℝ} (hr : 0 < r)
    {f : E → ℝ}
    (h : ∀ y ∈ D, |f y| + r*‖gradient f y‖ + r^2*‖fderiv ℝ (gradient f) y‖ ≤ J) :
    sSup ((fun y => |f y|) '' D) + r*sSup ((fun y => ‖gradient f y‖) '' D) +
      r^2*sSup ((fun y => ‖fderiv ℝ (gradient f) y‖) '' D) ≤ 3*J := by
  have hu (g : E → ℝ) (a : ℝ) (ha : 0 < a) (hg : ∀ y ∈ D, a*g y ≤ J) :
      a*sSup (g '' D) ≤ J := by
    rw [mul_comm,← le_div_iff₀ ha]
    apply csSup_le (hne.image g)
    rintro _ ⟨y,hy,rfl⟩
    rw [le_div_iff₀ ha,mul_comm]
    exact hg y hy
  have h0 := hu (fun y => |f y|) 1 one_pos (by
    intro y hy
    linarith [h y hy,mul_nonneg hr.le (norm_nonneg (gradient f y)),
      mul_nonneg (sq_nonneg r) (norm_nonneg (fderiv ℝ (gradient f) y))])
  have h1 := hu (fun y => ‖gradient f y‖) r hr (by
    intro y hy
    linarith [h y hy,abs_nonneg (f y),
      mul_nonneg (sq_nonneg r) (norm_nonneg (fderiv ℝ (gradient f) y))])
  have h2 := hu (fun y => ‖fderiv ℝ (gradient f) y‖) (r^2) (by positivity) (by
    intro y hy
    linarith [h y hy,abs_nonneg (f y),mul_nonneg hr.le (norm_nonneg (gradient f y))])
  linarith

end P21481
