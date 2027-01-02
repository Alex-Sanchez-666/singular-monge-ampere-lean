import P21481.ConvexRegions
import P21481.Normalize
open MeasureTheory Metric Set Filter Topology
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem shared_slope_bound {u : ℕ → E → ℝ} {f : E → ℝ} {D : Set E} {r R : ℝ}
    (hr : r < R) (hD : closedBall (0:E) R ⊆ D)
    (hc : ContinuousOn f (closedBall 0 R))
    (ht : TendstoUniformlyOn u f atTop (closedBall 0 R)) :
    ∃ M : ℝ, slopeImage D f (ball (0:E) r) ⊆ closedBall 0 M ∧
      ∀ᶠ i in atTop, slopeImage D (u i) (ball (0:E) r) ⊆ closedBall 0 M := by
  let K := closedBall (0:E) R
  have hk : IsCompact K := isCompact_closedBall _ _
  obtain ⟨B,hB,hb⟩ := (hk.image_of_continuousOn hc).isBounded.exists_pos_norm_le
  have aux (v : E → ℝ) (hv : ∀ x ∈ K, dist (f x) (v x) < 1) :
      slopeImage D v (ball (0:E) r) ⊆ closedBall 0 (2*(B+1)/(R-r)) := by
    have hbound (x : E) (hx : x ∈ K) : |v x| ≤ B+1 := by
      have h := hb (f x) (mem_image_of_mem f hx)
      rw [Real.norm_eq_abs] at h
      have he := hv x hx
      rw [Real.dist_eq] at he
      rw [abs_le] at h ⊢
      rw [abs_lt] at he
      constructor <;> linarith
    rintro y ⟨x,hx,hy⟩
    have hsub : closedBall x (R-r) ⊆ K := by
      intro z hz
      rw [mem_closedBall] at hz ⊢
      rw [mem_ball] at hx
      linarith [dist_triangle z x 0]
    rw [mem_closedBall_zero_iff]
    apply slope_norm_le_osc_div (sub_pos.mpr hr) (by positivity) (hsub.trans hD) _ hy
    intro z hz
    linarith [hbound z (hsub hz), hbound x (hsub (mem_closedBall_self (sub_nonneg.mpr hr.le))),
      le_abs_self (v z),neg_abs_le (v x)]
  refine ⟨_,aux f (by simp),?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht 1 one_pos] with i hi
  exact aux _ hi
end P21481
