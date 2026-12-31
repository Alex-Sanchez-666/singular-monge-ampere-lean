import Mathlib.Analysis.Normed.Module.Convex
import P21481.AngularTraceAE
import Mathlib.Analysis.InnerProductSpace.Trace
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem ball_of_constant_radial (μ : Measure E) [μ.IsAddHaarMeasure] (K : NonemptyCompacts E)
    (hc : Convex ℝ (K:Set E)) {r : ℝ} (hr : 0 < r)
    (hs : ∀ x : E, ‖x‖ = 1 → bodyGain K x 0 = r)
    (ha : ∀ᵐ θ : sphere (0:E) 1 ∂μ.toSphere, r • (θ:E) ∈ (K:Set E)) :
    (K:Set E) = closedBall 0 r := by
  apply Subset.antisymm
  · intro x hx
    rw [mem_closedBall,dist_zero_right]
    by_cases hz : x = 0
    · simpa [hz] using hr.le
    have he := (bodyGain_greatest K (polarUnit x) 0).2 ⟨x,hx,rfl⟩
    change ⟪x,polarUnit x⟫ - 0 ≤ bodyGain K (polarUnit x) 0 at he
    rw [hs _ (polarUnit_norm hz),sub_zero,polarUnit,real_inner_smul_right,
      real_inner_self_eq_norm_sq,sq,inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hz)] at he
    exact he
  · rw [← convexHull_sphere_eq_closedBall 0 hr.le]
    refine convexHull_min ?_ hc
    intro x hx
    rw [mem_sphere,dist_zero_right] at hx
    have ht : Continuous (fun θ : sphere (0:E) 1 => r • (θ:E)) := by fun_prop
    let θ : sphere (0:E) 1 := ⟨r⁻¹ • x, by simp [norm_smul,hx,hr.ne',abs_of_pos hr]⟩
    have hm : r • (θ:E) ∈ (K:Set E) :=
      closure_minimal (Subset.refl _) (K.isCompact.isClosed.preimage ht) ((Measure.dense_of_ae ha) θ)
    exact smul_inv_smul₀ hr.ne' x ▸ (show r • r⁻¹ • x ∈ (K:Set E) from hm)

end P21481
