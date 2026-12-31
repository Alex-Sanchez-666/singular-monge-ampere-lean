import P21481.AxisNorm
import Mathlib.Analysis.Normed.Module.FiniteDimension
open Metric Set Filter Topology
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem isometry_subsequence (R : ℕ → E ≃ₗᵢ[ℝ] E) :
    ∃ (φ : ℕ → ℕ) (U : E ≃ₗᵢ[ℝ] E), StrictMono φ ∧
      Tendsto (fun n => (R (φ n)).toLinearIsometry.toContinuousLinearMap)
        atTop (𝓝 U.toLinearIsometry.toContinuousLinearMap) := by
  let F := fun n => (R n).toLinearIsometry.toContinuousLinearMap
  have hb : ∀ n, F n ∈ closedBall (0:E →L[ℝ] E) 1 := by
    intro n
    apply mem_closedBall_zero_iff.mpr
    apply (F n).opNorm_le_bound zero_le_one
    intro x
    change ‖R n x‖ ≤ _
    rw [(R n).norm_map,one_mul]
  obtain ⟨Q,_,φ,hφ,ht⟩ := (isCompact_closedBall _ _).tendsto_subseq hb
  have hn (x : E) : ‖Q x‖ = ‖x‖ := by
    have hu : Tendsto (fun n => ‖R (φ n) x‖) atTop (𝓝 ‖Q x‖) :=
      (((show Continuous (fun S : E →L[ℝ] E => S x) by fun_prop).tendsto Q).comp ht).norm
    simp only [LinearIsometryEquiv.norm_map] at hu
    exact tendsto_nhds_unique hu tendsto_const_nhds
  let I : E →ₗᵢ[ℝ] E := ⟨Q.toLinearMap,hn⟩
  exact ⟨φ,I.toLinearIsometryEquiv rfl,hφ,ht⟩
end P21481
