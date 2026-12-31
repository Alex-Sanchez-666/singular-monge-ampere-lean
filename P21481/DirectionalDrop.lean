import P21481.DepthDropSum
import P21481.SectionDepth
import P21481.CutMass
import P21481.EntireDual
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem chord_step_le {e : E} (he : ‖e‖ = 1) (n : ℕ) :
    (n:ℝ) * ‖(n:ℝ)⁻¹ • e‖ ≤ 1 := by
  rw [norm_smul,he,mul_one,Real.norm_of_nonneg (by positivity)]
  by_cases hn : n = 0
  · simp [hn]
  exact (mul_inv_cancel₀ (by positivity : (n:ℝ) ≠ 0)).le

theorem directional_drop_le {D : Set E} {f : E → ℝ} {x p : E}
    (ho : IsOpen D) (hx : x ∈ D) (hp : p ∈ slopes D f x) (e : E) (v : ℝ) :
    ∀ᶠ n : ℕ in atTop, ENNReal.ofReal ⟪p,e⟫ ≤
      n * depthDrop (sectionDepth D f v) ((n:ℝ)⁻¹ • e) x := by
  have ht : Tendsto (fun n : ℕ => x + (n:ℝ)⁻¹ • e) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add
      ((tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.smul_const e)
  filter_upwards [ht (ho.mem_nhds hx),eventually_gt_atTop 0] with n hn hpos
  have hi := hp _ hn
  change f x + ⟪p,x + (n:ℝ)⁻¹ • e - x⟫ ≤ f (x + (n:ℝ)⁻¹ • e) at hi
  rw [add_sub_cancel_left,real_inner_smul_right] at hi
  rw [depthDrop,sectionDepth,indicator_of_mem hx,indicator_of_mem (show x + (n:ℝ)⁻¹ • e ∈ D from hn),
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hh : (n:ℝ)⁻¹ * ⟪p,e⟫ ≤ f (x + (n:ℝ)⁻¹ • e) - f x := by linarith
  linarith [(inv_mul_le_iff₀ (by positivity : (0:ℝ) < n)).mp hh]

end P21481
