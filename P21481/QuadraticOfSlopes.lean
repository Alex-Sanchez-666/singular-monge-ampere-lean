import P21481.MeshSecantError
import P21481.SingletonPoint
import Mathlib.Analysis.InnerProductSpace.Adjoint
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem symmetric_quadratic_part (A : E →L[ℝ] E) :
    ∃ B : E →L[ℝ] E, B.toLinearMap.IsSymmetric ∧ ∀ v, ⟪B v,v⟫ = ⟪A v,v⟫ := by
  let L := A.toLinearMap
  let B := (1/2:ℝ) • (L + L.adjoint)
  refine ⟨B.toContinuousLinearMap,?_,?_⟩
  · intro x y
    change ⟪B x,y⟫ = ⟪x,B y⟫
    simp only [B,LinearMap.smul_apply,LinearMap.add_apply,real_inner_smul_left,
      real_inner_smul_right,inner_add_left,inner_add_right,
      LinearMap.adjoint_inner_left,LinearMap.adjoint_inner_right]
    ring
  intro v
  change ⟪B v,v⟫ = ⟪L v,v⟫
  simp only [B,LinearMap.smul_apply,LinearMap.add_apply,real_inner_smul_left,
    inner_add_left,LinearMap.adjoint_inner_left]
  rw [real_inner_comm (L v) v]
  ring

/-- Integrate a first-order expansion of supporting slopes along the segment.
The nearby function need not be differentiable along the segment. -/
theorem second_of_slope_expansion {D : Set E} {f : E → ℝ} {x p : E} {A : E →L[ℝ] E}
    (ho : IsOpen D) (hc : ConvexOn ℝ D f) (hx : x ∈ D) (ha : SlopeExpansion D f x p A) :
    ∃ B, SecondExpansion f x p B := by
  obtain ⟨B,hB,hq⟩ := symmetric_quadratic_part A
  refine ⟨B,hB,?_⟩
  intro ε hε
  have hx' : ∀ᶠ v in 𝓝 (0:E), x+v ∈ D :=
    (show Continuous (fun v => x+v) by fun_prop).continuousAt.eventually
      (ho.mem_nhds (by simpa using hx))
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (hx'.and (ha (ε/2) (half_pos hε)))
  filter_upwards [ball_mem_nhds (0:E) hr] with v hv
  by_cases hv0 : v = 0
  · simp [hv0]
  let G := fun t : ℝ => f (x+t • v) - t*⟪p,v⟫ - t^2*⟪A v,v⟫/2
  have hnorm (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖t • v‖ ≤ ‖v‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have hmem (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : t • v ∈ ball (0:E) r :=
    mem_ball_zero_iff.mpr ((hnorm t ht).trans_lt (mem_ball_zero_iff.mp hv))
  have hmes : |G 1 - G 0| ≤ 2*(ε/2*‖v‖^2) := by
    apply mesh_secant_error (by positivity) (abs_nonneg ⟪A v,v⟫)
    intro s hs t ht
    obtain ⟨q,h⟩ := slopes_nonempty ho hc (hb (hmem t ht)).1
    have he := (hb (hmem t ht)).2 q h
    have hu := h _ (hb (hmem s hs)).1
    rw [add_sub_add_left_eq_sub,← sub_smul,real_inner_smul_right] at hu
    have herr : (t-s) * ⟪q-p-A (t • v),v⟫ ≤ |t-s| * (ε/2*‖v‖^2) := by
      apply (le_abs_self _).trans
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply (abs_real_inner_le_norm _ _).trans
      rw [sq,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (he.trans
        (mul_le_mul_of_nonneg_left (hnorm t ht) (by positivity))) (norm_nonneg _)
    rw [map_smul,inner_sub_left,inner_sub_left,real_inner_smul_left] at herr
    have hquad := mul_le_mul_of_nonneg_left (le_abs_self ⟪A v,v⟫) (sq_nonneg (t-s))
    dsimp [G]
    linarith only [hu,herr,hquad,mul_nonneg (sq_nonneg (t-s)) (abs_nonneg ⟪A v,v⟫)]
  simp only [G,one_smul,zero_smul,add_zero,one_mul,zero_mul,one_pow,zero_pow (by decide : 2 ≠ 0),
    zero_div,sub_zero] at hmes
  rw [hq,show f (x+v)-f x-⟪p,v⟫-⟪A v,v⟫/2 = f (x+v)-⟪p,v⟫-⟪A v,v⟫/2-f x by ring]
  exact hmes.trans (by linarith)
end P21481
