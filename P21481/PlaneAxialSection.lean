import P21481.PlaneChartSlope
open MeasureTheory Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {f : E → ℝ}

theorem plane_axial_section (hc : ConvexOn ℝ univ f) (hd : Differentiable ℝ f)
    (hn : ∀ x, 0 ≤ f x) {e : E} (he : ‖e‖ = 1) {w : E}
    {T : ℝ → ℝ → ℝ} {Y : ℝ × ℝ → ℝ}
    (ht : PlaneCoordinates (f ∘ planeChart e w) (planeGradient f e w e) Y T)
    {P : ℝ} (hp : 0 < P) (hq : 0 < T P 0) :
    P ≤ diam (sectionAt univ f (P*T P 0)) := by
  let x := T P 0 • e
  let z := gradient f x
  have hz : z ∈ slopes univ f x := gradient_slope isOpen_univ hc (mem_univ x) (hd x)
  have hi : ⟪z,e⟫ = P := by simpa [planeGradient,planeChart,z,x] using ht.inverse P 0
  have hm : z ∈ sectionAt univ f (P*T P 0) := by
    intro v hv
    have h := hz v hv
    rw [inner_sub_right,show ⟪z,x⟫ = T P 0*P by unfold x; rw [real_inner_smul_right,hi]] at h
    linarith [hn x]
  have h0 : (0:E) ∈ sectionAt univ f (P*T P 0) := by
    intro v _
    rw [inner_zero_left]
    exact (sub_nonpos.mpr (hn v)).trans (mul_pos hp hq).le
  have hcomp : IsCompact (sectionAt univ f (P*T P 0)) :=
    sectionAt_isCompact one_pos (mul_pos hp hq).le (subset_univ _)
      ((hc.continuousOn isOpen_univ).mono (subset_univ _))
  have hu := real_inner_le_norm z e
  rw [hi,he,mul_one] at hu
  exact hu.trans (by simpa using dist_le_diam_of_mem hcomp.isBounded hm h0)
end P21481
