import P21481.SecondExpansionSlopes
import P21481.InverseSlopeExpansions
import P21481.HomogeneousPairAE
import P21481.PolarUnit
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open MeasureTheory
open scoped ENNReal

theorem positive_of_symmetric_inverse {A B : E →L[ℝ] E}
    (hs : A.toLinearMap.IsSymmetric) (hn : ∀ v, 0 ≤ ⟪A v,v⟫)
    (hi : ∀ v, A (B v) = v) (v : E) (hv : v ≠ 0) : 0 < ⟪A v,v⟫ := by
  by_contra! h
  have hz := le_antisymm h (hn v)
  let t := (⟪v,B v⟫ + 1) / (2 * ‖v‖^2)
  have he : 2*t*‖v‖^2 = ⟪v,B v⟫ + 1 := by
    unfold t
    field_simp
  have hh : ⟪A v,B v⟫ = ‖v‖^2 := by
    change ⟪A.toLinearMap v,B v⟫ = _
    rw [hs]
    change ⟪v,A (B v)⟫ = _
    rw [hi,real_inner_self_eq_norm_sq]
  have hu := hn (B v - t • v)
  rw [map_sub,hi,map_smul,inner_sub_left,inner_sub_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,real_inner_smul_left,inner_sub_right,hh,
    real_inner_smul_right,hz] at hu
  linarith

end P21481
