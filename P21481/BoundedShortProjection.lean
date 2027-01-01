import P21481.TiltedFiberBound
import P21481.BalancedFiberBound
import P21481.ShortCoreRate
import P21481.TransverseAxis
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem bounded_short_projection (f : E → ℝ) (hn : ∀ x, 0 ≤ f x)
    (hcomp : ∀ t > (0:ℝ), IsCompact (sectionAt univ f t))
    (V : Submodule ℝ E) (W : ℝ → Submodule ℝ E)
    {c M C : ℝ} (hc : 0 < c) (hM : 0 ≤ M) (hC : 0 < C)
    (ht : Tendsto (fun t => (W t).starProjection) atTop (𝓝 V.starProjection))
    (hp : ∀ᶠ t in atTop, closedBall 0 (c * diam (sectionAt univ f t)) ⊆
      V.orthogonalProjectionOnto '' sectionAt univ f t)
    (hm : ∀ᶠ t : ℝ in atTop, ∀ y ∈ sectionAt univ f t, ‖y - (W t).starProjection y‖ ≤ M)
    (hs : ∀ t > (0:ℝ), diam (sectionAt univ f t ∩ (Vᗮ : Set E)) ≤ C) :
    ∃ R > (0:ℝ), ∀ t > (0:ℝ), Vᗮ.orthogonalProjectionOnto '' sectionAt univ f t ⊆
      closedBall 0 R := by
  refine ⟨((1+c)*C+(2*M+1))/c,by positivity,?_⟩
  intro t ht' z hz
  obtain ⟨x,hx,rfl⟩ := hz
  let ε := 1/(2*(1+‖-(c • V.starProjection x)‖))
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨s,hs',hp',hm',hd⟩ := ((eventually_ge_atTop t).and
    (hp.and (hm.and (Metric.tendsto_nhds.mp ht ε he)))).exists
  have hpos := ht'.trans_le hs'
  have h0 : (0:E) ∈ sectionAt univ f s := by
    intro w _
    rw [inner_zero_left]
    linarith [hn w]
  have hx' := sectionAt_mono hs' hx
  have hb := (hcomp s hpos).isBounded
  have hxnorm : ‖x‖ ≤ diam (sectionAt univ f s) := by
    simpa using dist_le_diam_of_mem hb hx' h0
  have hmem : -(c • V.orthogonalProjectionOnto x) ∈ closedBall (0:V)
      (c * diam (sectionAt univ f s)) := by
    rw [mem_closedBall_zero_iff,norm_neg,norm_smul,Real.norm_of_nonneg hc.le]
    exact mul_le_mul_of_nonneg_left ((V.norm_starProjection_apply_le x).trans hxnorm) hc.le
  obtain ⟨y,hy,hy'⟩ := hp' hmem
  have hbal : V.starProjection y = -(c • V.starProjection x) := congrArg V.subtype hy'
  have htilt := tilted_fiber_bound V (W s) y (hm' y hy) (by rw [hbal]; exact hd.le)
  rw [mem_closedBall_zero_iff]
  change ‖Vᗮ.starProjection x‖ ≤ _
  rw [V.starProjection_orthogonal_val,le_div_iff₀ hc,mul_comm]
  exact (balanced_fiber_bound V (sectionAt_convex _ _ _) hb h0 hx' hy hc hbal).trans
    (add_le_add (mul_le_mul_of_nonneg_left (hs s hpos) (by positivity)) htilt)

end P21481
