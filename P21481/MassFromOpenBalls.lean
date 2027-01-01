import P21481.AlexandrovWeakContinuity
import P21481.Restriction
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
theorem mass_from_open_balls {μ ν : Measure E} {u : E → ℝ}
    (hc : ConvexOn ℝ univ u)
    (h : ∀ R : ℝ, 0 < R → ∀ A, MeasurableSet A → A ⊆ ball (0:E) R →
      ν A = μ (slopeImage (ball 0 R) u A)) :
    ∀ A, MeasurableSet A → ν A = μ (slopeImage univ u A) := by
  intro A hA
  let S (n : ℕ) := A ∩ ball (0:E) ((n:ℝ)+1)
  have hs : Monotone S := by
    intro i j hij
    exact fun _ hx => ⟨hx.1,ball_subset_ball (by gcongr) hx.2⟩
  have ht : Monotone (fun n => slopeImage univ u (S n)) := by
    intro i j hij p hp
    obtain ⟨x,hx,hy⟩ := hp
    exact ⟨x,hs hij hx,hy⟩
  have hu : (⋃ n, S n) = A := by
    refine Subset.antisymm (iUnion_subset (fun _ => inter_subset_left)) ?_
    intro x hx
    obtain ⟨n,hn⟩ := exists_nat_gt ‖x‖
    exact mem_iUnion.mpr ⟨n,hx,mem_ball.mpr (by rw [dist_zero_right]; linarith)⟩
  have hv : (⋃ n, slopeImage univ u (S n)) = slopeImage univ u A := by
    ext p
    simp only [mem_iUnion,slopeImage,mem_ofPred_eq]
    rw [← hu]
    simp only [mem_iUnion]
    aesop
  rw [← hv,← hu,hs.measure_iUnion,ht.measure_iUnion]
  refine iSup_congr fun n => ?_
  have he := h (n+1) (by positivity) (S n) (hA.inter measurableSet_ball) inter_subset_right
  rw [slopeImage_restrict hc (subset_univ _) (by rw [isOpen_ball.interior_eq]; exact inter_subset_right)] at he
  exact he

end P21481
