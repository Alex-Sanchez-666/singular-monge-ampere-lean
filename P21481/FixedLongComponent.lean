import P21481.CoreOfRankBound
import P21481.TailSmall
import P21481.TubeSupport
import P21481.RankDilation
import P21481.ShortSliceVolume
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] {d : ℕ} [NeZero d]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

omit [NeZero d] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
theorem fixed_long_component {L : E ≃ₗ[ℝ] E} (p : PrincipalFrame L d)
    (k : Fin d) (V : Submodule ℝ E)
    (hp : dist (longPlane p.w k.val).starProjection V.starProjection ≤ 1/2)
    {x : E} (hx : L x ∈ Vᗮ) {A B : ℝ} (hn : ‖x‖ ≤ B)
    (hl : ∀ i < k, 2*p.l k*B ≤ p.l i*A) :
    ∀ i : Fin d, i.val < k.val → |⟪p.v i,x⟫| ≤ A := by
  intro i hi
  have he := axis_component (A:=L.toLinearMap) (v:=p.v) (w:=p.w) (l:=p.l) p.forward x i
  apply le_of_mul_le_mul_left _ (p.pos i)
  rw [← abs_of_pos (p.pos i),← abs_mul,← he,abs_of_pos (p.pos i)]
  have h := abs_real_inner_le_norm (p.w i) (L x)
  rw [p.w.norm_eq_one,one_mul] at h
  exact h.trans ((fixed_slice_radius p k V hp hx).trans
    ((mul_le_mul_of_nonneg_left hn (mul_nonneg (by norm_num) (p.pos k).le)).trans (hl i hi)))

end P21481
