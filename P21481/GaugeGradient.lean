import P21481.ScaledSmooth
open scoped RealInnerProductSpace
open Set Metric Filter Topology MeasureTheory
open scoped ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {W : Set E} {k : E → ℝ} {w : E}

theorem gauge_gradient_ne {q : E → ℝ} (hq : DifferentiableAt ℝ q w)
    (hr : ∀ r : ℝ, 0 < r → q (r • w) = r^2*q w) (hw : q w = 1) :
    gradient q w ≠ 0 := by
  have hd := (hasDerivAt_id' (1:ℝ)).smul_const w
  have he := hq.hasGradientAt.hasFDerivAt.comp_hasDerivAt_of_eq 1 hd (by simp)
  have hh := (((hasDerivAt_id' (1:ℝ)).pow 2).mul_const (q w))
  have ht := he.unique (hh.congr_of_eventuallyEq
    ((eventually_gt_nhds (by norm_num : (0:ℝ) < 1)).mono fun r h => hr r h))
  intro hz
  simp [hz,hw] at ht

theorem radial_cut {m : ℝ} (hm : m < 1) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ m < s^2 := by
  let t := max 0 m
  have h1 : 0 ≤ t := le_max_left _ _
  have h2 : t < 1 := max_lt zero_lt_one hm
  refine ⟨(t+3)/4,by positivity,by linarith,?_⟩
  exact (le_max_right 0 m).trans_lt (show t < ((t+3)/4)^2 by nlinarith [sq_nonneg (t-1)])
end P21481
