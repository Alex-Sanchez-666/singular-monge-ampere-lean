import P21481.BLUniformGap
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open scoped NNReal
variable {F g : E → ℝ} {x : E} {R m : ℝ}

theorem bl_cost_limit {K : ℝ≥0} (hf : ContDiff ℝ 2 F) (hg : LipschitzWith K g)
    (hd : DifferentiableAt ℝ g x) (hR : 0 < R)
    (hp : ∀ v, v ≠ 0 → 0 < ⟪fderiv ℝ (gradient F) x v,v⟫)
    (L : E →ₗ[ℝ] E) (hl : ∀ v, L (fderiv ℝ (gradient F) x v) = v)
    (hm : 0 < m) (h : ∀ v : E, ‖v‖ ≤ R →
      m * ‖v‖^2 ≤ F (x+v) + F (x-v) - 2*F x) :
    Tendsto (fun t => blCost F g R t x) (𝓝[>] 0) (𝓝 ⟪gradient g x,L (gradient g x)⟫) := by
  let w := gradient g x
  let B := 2*(K:ℝ)/m + ‖L w‖ + 1
  have hb : 0 < B := by unfold B; positivity
  have hb1 : 2*(K:ℝ)/m ≤ B := by unfold B; linarith [norm_nonneg (L w)]
  have hb2 : ‖L w‖ ≤ B := by
    unfold B
    linarith [show 0 ≤ 2*(K:ℝ)/m by positivity]
  have ht : Tendsto (fun t : ℝ => t*B) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).mul_const B
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [bl_uniform_gap hf hd hb (half_pos hε),self_mem_nhdsWithin,
    ht.eventually (gt_mem_nhds hR)] with t hgap hpos ht'
  have ht0 : 0 < t := hpos
  have ht2 : 0 < t^2 := by positivity
  obtain ⟨v,hv,he,h0,hmax⟩ := bl_cost_max hf.continuous hg.continuous hR t x
  have hv' := (bl_maximizer_bound hg ht0 hm (h v hv) h0).trans
    (mul_le_mul_of_nonneg_left hb1 ht0.le)
  have hu : ‖t • L w‖ ≤ t*B := by
    rw [norm_smul,Real.norm_of_nonneg ht0.le]
    exact mul_le_mul_of_nonneg_left hb2 ht0.le
  have h1 := (abs_le.mp (hgap v hv')).2
  have h2 := (abs_le.mp (hgap _ hu)).1
  rw [bl_complete_square hf L hl] at h1 h2
  change -(ε/2*t^2) ≤ blGap F g t x (t • L w) -
    (t^2*⟪w,L w⟫ - lineSecond F x (t • L w - t • L w)) at h2
  rw [sub_self,show lineSecond F x 0 = 0 by simp [lineSecond]] at h2
  have h3 := hmax _ (hu.trans (le_of_lt ht'))
  have h4 := bl_form_nonneg hf hp (v - t • L w)
  have h5 := mul_pos hε ht2
  change dist (blCost F g R t x) ⟪w,L w⟫ < ε
  rw [Real.dist_eq,he,abs_lt,lt_sub_iff_add_lt,sub_lt_iff_lt_add,lt_div_iff₀ ht2,div_lt_iff₀ ht2]
  unfold w at h2 h3 h4 ⊢
  constructor <;> linarith
end P21481
