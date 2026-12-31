import P21481.WeightedVarianceBound
import P21481.ClipCenter
import P21481.PositionFatou
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]


def innerCore (D : Set E) (n : ℕ) : Set E :=
  closedBall (0:E) n ∩ {x | ball x (1 / (n+1:ℝ)) ⊆ D}

omit [NormedSpace ℝ E] in
theorem innerCore_subset (D : Set E) (n : ℕ) : innerCore D n ⊆ D :=
  fun _ hx => hx.2 (mem_ball_self (by positivity))

theorem innerCore_convex {D : Set E} (hc : Convex ℝ D) (n : ℕ) :
    Convex ℝ (innerCore D n) := by
  refine (convex_closedBall _ _).inter ?_
  intro x hx y hy a b ha hb hab z hz
  let v := z - (a • x + b • y)
  have hv : ‖v‖ < 1 / (n+1:ℝ) := by simpa [v,dist_eq_norm] using mem_ball.mp hz
  have hx' : x + v ∈ D := hx (by simpa [mem_ball,dist_eq_norm] using hv)
  have hy' : y + v ∈ D := hy (by simpa [mem_ball,dist_eq_norm] using hv)
  have h := hc hx' hy' ha hb hab
  rw [smul_add,smul_add,add_add_add_comm,← add_smul,hab,one_smul] at h
  simpa [v] using h

variable [FiniteDimensional ℝ E]

theorem innerCore_compact (D : Set E) (n : ℕ) : IsCompact (innerCore D n) := by
  refine (isCompact_closedBall _ _).inter_right ?_
  have he : {x | ball x (1 / (n+1:ℝ)) ⊆ D} =
      ⋂ z ∈ Dᶜ, {x | 1 / (n+1:ℝ) ≤ dist z x} := by
    ext x
    simp only [mem_ofPred_eq,mem_iInter,mem_compl_iff]
    exact ⟨fun hx z hz => le_of_not_gt fun h => hz (hx (mem_ball.mpr h)),
      fun h z hz => Classical.byContradiction fun h' => (h z h').not_gt (mem_ball.mp hz)⟩
  rw [he]
  exact isClosed_iInter fun z => isClosed_iInter fun _ =>
    isClosed_le continuous_const (continuous_const.dist continuous_id)

end P21481
