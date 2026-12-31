import P21481.PatchPacking
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]


omit [FiniteDimensional ℝ E] in
theorem patch_step_bounds {S : Set E} {e v : E} {H : ℝ} {N i : ℕ}
    (hH : 0 < H) (hstep : ∀ z ∈ S, -(N:ℝ)*⟪v,z-e⟫ ≤ H/4)
    (hi : i ∈ Finset.range N) {z : E} (hz : z ∈ S) :
    -(i:ℝ)*⟪v,z-e⟫ ≤ H/4 ∧ -(32/31*(i:ℝ))*⟪v,z-e⟫ ≤ H/2 := by
  have hiN : (i:ℝ) ≤ N := Nat.cast_le.mpr (Finset.mem_range.mp hi).le
  have h : -(i:ℝ)*⟪v,z-e⟫ ≤ H/4 := by
    rcases le_total 0 ⟪v,z-e⟫ with h|h
    · linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) h]
    · linarith [hstep z hz,mul_le_mul_of_nonpos_right hiN h]
  exact ⟨h,by linarith⟩

end P21481
