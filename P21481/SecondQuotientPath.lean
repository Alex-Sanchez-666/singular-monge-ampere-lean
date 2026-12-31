import P21481.AngularTraceAE
import Mathlib.Analysis.InnerProductSpace.Trace
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem second_quotient_path {f : E → ℝ} {x p : E} {A : E →L[ℝ] E}
    (ha : SecondExpansion f x p A) (u : ℝ → E) {v : E}
    (hu : Tendsto u (𝓝[>] 0) (𝓝 v)) :
    Tendsto (fun t : ℝ => (f (x + t • u t) - f x - ⟪p,t • u t⟫) / t^2)
      (𝓝[>] 0) (𝓝 (⟪A v,v⟫ / 2)) := by
  have ht : Tendsto (fun t : ℝ => t • u t) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := 0))).smul hu
  have hl := ((A.continuous.tendsto v).comp hu).inner (𝕜 := ℝ) hu
  have hq : Tendsto (fun t => ⟪A (u t),u t⟫ / 2) (𝓝[>] 0) (𝓝 (⟪A v,v⟫ / 2)) :=
    hl.div_const 2
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let M := ‖v‖ + 1
  have hm : 0 < M := by unfold M; positivity
  let δ := ε / 4 / M^2
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [ht.eventually (ha.2 δ hd),self_mem_nhdsWithin,
    hu.norm.eventually (Iio_mem_nhds (show ‖v‖ < M by unfold M; linarith)),
    Metric.tendsto_nhds.mp hq (ε/2) (by positivity)] with t he ht0 hb hc
  have hp := mem_Ioi.mp ht0
  have h₁ : δ * ‖u t‖^2 ≤ ε/4 := by
    apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (mem_Iio.mp hb).le 2) hd.le)
    exact (div_mul_cancel₀ _ (by positivity : M^2 ≠ 0)).le
  refine lt_of_le_of_lt (dist_triangle _ (⟪A (u t),u t⟫ / 2) _) ?_
  have h₂ : dist ((f (x + t • u t) - f x - ⟪p,t • u t⟫) / t^2)
      (⟪A (u t),u t⟫ / 2) ≤ ε/4 := by
    rw [Real.dist_eq,div_sub' (by positivity : t^2 ≠ 0),abs_div,
      abs_of_pos (by positivity : 0 < t^2),div_le_iff₀ (by positivity)]
    rw [map_smul,real_inner_smul_left,real_inner_smul_right,norm_smul,
      Real.norm_of_nonneg hp.le] at he
    convert he.trans (show δ * (t * ‖u t‖)^2 ≤ ε/4 * t^2 by
      linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg t)]) using 2
    simp only [real_inner_smul_right]
    ring
  linarith

end P21481
