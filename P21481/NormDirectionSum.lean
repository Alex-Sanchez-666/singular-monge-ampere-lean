import P21481.CutMass
import P21481.EntireDual
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem norm_le_direction_sum {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E) (p : E) :
    ENNReal.ofReal ‖p‖ ≤ ∑ i, (ENNReal.ofReal ⟪p,b i⟫ + ENNReal.ofReal ⟪p,-b i⟫) := by
  have hn : ‖p‖ ≤ ∑ i, ‖⟪b i,p⟫ • b i‖ := by
    exact (congrArg norm (b.sum_repr' p)).ge.trans (norm_sum_le _ _)
  apply le_trans (ENNReal.ofReal_le_ofReal hn)
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => norm_nonneg _)]
  apply Finset.sum_le_sum
  intro i _
  rw [norm_smul,b.orthonormal.1 i,mul_one,Real.norm_eq_abs,real_inner_comm p (b i),
    inner_neg_right]
  rcases le_total 0 ⟪p,b i⟫ with hp|hp
  · rw [abs_of_nonneg hp]
    exact le_add_right le_rfl
  rw [abs_of_nonpos hp]
  exact le_add_left le_rfl

end P21481
