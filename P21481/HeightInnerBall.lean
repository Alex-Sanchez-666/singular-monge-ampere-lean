import P21481.BodyLimit
import P21481.SectionHeight
open Set Metric Filter Topology TopologicalSpace
open scoped RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u : E → ℝ} {D : Set E} {v w R : ℝ}

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem body_limit_ball {K : ℕ → NonemptyCompacts E} {S : NonemptyCompacts E}
    (ht : Tendsto K atTop (𝓝 S)) {a : ℕ → E} {b : E}
    (ha : Tendsto a atTop (𝓝 b)) (hi : ∀ i, closedBall (a i) R ⊆ (K i : Set E)) :
    closedBall b R ⊆ (S : Set E) := by
  intro x hx
  have hh : Tendsto (fun i => x-b+a i) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x-b)).add ha
  apply body_limit_mem ht hh
  intro i
  apply hi i
  simpa [mem_closedBall,dist_eq_norm] using hx

omit [FiniteDimensional ℝ E] in
theorem height_inner_ball (hu : ∀ z ∈ D, 0 ≤ u z) {a : E}
    (hi : closedBall a 1 ⊆ sectionAt D u 1) (hv : 0 < v) :
    closedBall (min v 1 • a) (min v 1) ⊆ sectionAt D u v := by
  let r := min v 1
  have hr : 0 < r := lt_min hv one_pos
  intro y hy
  have hn : r⁻¹ • y ∈ closedBall a 1 := by
    rw [mem_closedBall,dist_eq_norm,← inv_smul_smul₀ hr.ne' a,← smul_sub,
      norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),inv_mul_le_iff₀ hr,mul_one]
    exact (mem_closedBall.mp hy : dist y (r • a) ≤ r) |> fun h => by rwa [dist_eq_norm] at h
  have hh := section_height_contract hu hr (min_le_right v 1) (hi hn)
  rw [div_one,smul_inv_smul₀ hr.ne'] at hh
  exact sectionAt_mono (min_le_left v 1) hh
end P21481
