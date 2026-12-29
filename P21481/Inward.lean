import P21481.NormalCollapse
import P21481.ExposedTest
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ} {X : Set E} {x y : E}

omit [FiniteDimensional ℝ E] in
theorem strict_inward (ho : IsOpen X) (hx : x ∈ X)
    {n : E} (hn : n ∈ outerNormals X y) (hne : n ≠ 0) : ⟪x-y,n⟫ < 0 := by
  obtain ⟨r,hr,h⟩ := Metric.isOpen_iff.mp ho x hx
  let t := r / (2 * ‖n‖)
  have hpos := norm_pos_iff.mpr hne
  have ht : 0 < t := by unfold t; positivity
  have hw : x+t • n ∈ ball x r := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.le]
    have he : t * (2 * ‖n‖) = r := div_mul_cancel₀ _ (by positivity)
    nlinarith
  have hb := hn _ (h hw)
  rw [add_sub_right_comm,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq] at hb
  rw [real_inner_comm]
  linarith [mul_pos ht (pow_pos hpos 2)]

omit [FiniteDimensional ℝ E] in
theorem expose_sum {K C : Set E} (ho : IsOpen X) {e p : E}
    (hex : ExposesAt K e p) (hp : y+p ∈ X)
    (hs : ∀ z ∈ C, ∃ w ∈ K, ∃ n ∈ outerNormals X y, z = w+n) :
    ExposesAt C e p := by
  intro z hz hne
  obtain ⟨w,hw,n,hn,rfl⟩ := hs z hz
  by_cases hn0 : n = 0
  · rw [hn0,add_zero] at hne ⊢
    exact hex w hw hne
  have ht := strict_inward ho hp hn hn0
  rw [add_sub_cancel_left] at ht
  rw [add_sub_right_comm,inner_add_right]
  by_cases hw0 : w = e
  · simpa [hw0] using ht
  exact add_neg (hex _ hw hw0) ht
end P21481
