import P21481.SectionInteriorRank
import P21481.ShortPlane
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem diameter_of_ratio {d : ℕ} [NeZero d] [Nontrivial E]
    (f : E → ℝ) (hcomp : ∀ t > (0:ℝ), IsCompact (sectionAt univ f t))
    (L : ℝ → E ≃ₗ[ℝ] E) (a : ℝ → E) (hf : SectionFrames f L a)
    (p : ∀ t, PrincipalFrame (L t) d) (k : Fin d)
    (hr : Tendsto (fun t => (p t).l k / (p t).l 0) atTop (𝓝 0)) :
    Tendsto (fun t => diam (sectionAt univ f t)) atTop atTop := by
  let B := 2*(Module.finrank ℝ E:ℝ)
  have hB : 0 < B := by
    have hpos : 0 < Module.finrank ℝ E := Module.finrank_pos
    unfold B
    positivity
  refine tendsto_atTop.2 fun R => ?_
  let M := max R 1
  have hM : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  have h0 := (p 1).pos k
  filter_upwards [eventually_ge_atTop (1:ℝ),
    hr.eventually (eventually_lt_nhds (div_pos h0 (mul_pos hB hM)))] with t ht hg
  have h := one_pos.trans_le ht
  have hl : (p 1).l k ≤ B * (p t).l k :=
    nested_axes (p 1) (p t) hB.le (hf 1 one_pos).1 (sectionAt_mono ht) (hf t h).2 k
  have hh := (div_lt_div_iff₀ ((p t).pos 0) (mul_pos hB hM)).mp hg
  refine (le_max_left R 1).trans (le_trans ?_ (axis_le_diameter (p t)
    (hcomp t h).isBounded (hf t h).1))
  apply le_of_mul_le_mul_left _ h0
  change (p 1).l k * M ≤ _
  linarith [mul_le_mul_of_nonneg_right hl hM.le]

end P21481
