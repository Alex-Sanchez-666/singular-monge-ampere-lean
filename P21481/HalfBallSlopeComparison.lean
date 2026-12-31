import P21481.ConeWeightContraction
import P21481.HemisphereReflectionGap
import P21481.ShearComparison
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open scoped ENNReal


theorem half_ball_slope_comparison {F V : E → ℝ} {e : E}
    (hc : ConvexOn ℝ univ F) (hv : Continuous V)
    (hb : ∀ x : E, ‖x‖ = 1 → 0 ≤ ⟪e,x⟫ → V x ≤ F x)
    (he : ∀ x : E, ‖x‖ ≤ 1 → ⟪e,x⟫ = 0 → V x ≤ F x) :
    let H := {x : E | ‖x‖ < 1 ∧ 0 < ⟪e,x⟫ ∧ F x < V x}
    IsOpen H ∧ Bornology.IsBounded H ∧ (0:E) ∉ H ∧
    slopeImage univ V H ⊆ slopeImage univ F H := by
  intro H
  have hf := continuousOn_univ.mp (hc.continuousOn isOpen_univ)
  have ho : IsOpen H := (isOpen_lt continuous_norm continuous_const).inter
    ((isOpen_lt (continuous_const (y:=(0:ℝ))) (show Continuous (fun x : E => ⟪e,x⟫) by fun_prop)).inter (isOpen_lt hf hv))
  have hs : closure H ⊆ closedBall (0:E) 1 := closure_minimal
    (fun x hx => by simpa using hx.1.le) isClosed_closedBall
  have hk := (isCompact_closedBall (0:E) 1).of_isClosed_subset isClosed_closure hs
  have ht : closure H ⊆ {x : E | 0 ≤ ⟪e,x⟫} := closure_minimal (fun _ hx => hx.2.1.le)
    (isClosed_le continuous_const (continuous_const.inner continuous_id))
  refine ⟨ho,hk.isBounded.subset subset_closure,fun h => by simpa using h.2.1,?_⟩
  refine comparison_slope_image (W:=V) ho hk (subset_univ _) (subset_univ _) hc hf.continuousOn
    (fun _ hx => hx.2.2) ?_
  intro x hx
  have hn : ‖x‖ ≤ 1 := by simpa using hs hx.1
  have hp : 0 ≤ ⟪e,x⟫ := ht hx.1
  rcases hn.eq_or_lt with h|h
  · exact hb x h hp
  rcases hp.eq_or_lt with k|k
  · exact he x hn k.symm
  exact le_of_not_gt fun hh => hx.2 (mem_interior_iff_mem_nhds.mpr (ho.mem_nhds ⟨h,k,hh⟩))

end P21481
