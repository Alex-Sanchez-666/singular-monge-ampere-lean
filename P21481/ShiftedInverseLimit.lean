import P21481.ShiftedCoercivity
import P21481.WeightedVarianceBound
import P21481.ClipCenter
import P21481.PositionFatou
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

theorem shifted_inverse_limit {C L : E →ₗ[ℝ] E} {δ : ℝ} (hd : 0 < δ)
    (hl : ∀ v, L (C v + δ • v) = v) {ι : Type*} {l : Filter ι}
    {D T : ι → E →ₗ[ℝ] E} (hp : ∀ i v, 0 ≤ ⟪D i v,v⟫)
    (ht : ∀ i v, T i (D i v + δ • v) = v)
    (hc : ∀ v, Tendsto (fun i => D i v) l (𝓝 (C v)))
    (v : ι → E) (w : E) (hv : Tendsto v l (𝓝 w)) :
    Tendsto (fun i => T i (v i)) l (𝓝 (L w)) := by
  have hr : Tendsto (fun i => ‖v i - (D i (L w) + δ • L w)‖ / δ) l (𝓝 0) := by
    simpa only [shifted_right_inverse hl w,sub_self,norm_zero,zero_div] using
      (hv.sub ((hc (L w)).add (tendsto_const_nhds (x := δ • L w)))).norm.div_const δ
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr
    (fun _ => dist_nonneg) ?_
  intro i
  simp only [dist_eq_norm]
  refine (shifted_coercivity hd (hp i) (T i (v i) - L w)).trans ?_
  rw [map_sub,smul_sub,sub_add_sub_comm,shifted_right_inverse (ht i) (v i)]

end P21481
