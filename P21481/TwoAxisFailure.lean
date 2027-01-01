import P21481.TwoAxisGain
import P21481.FarRankOfPair
import P21481.SplitShortSections
import P21481.AxisStretch
import P21481.ShortSliceVolume
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] {d : ℕ}

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem two_axis_failure (hd : Module.finrank ℝ E = d) (hd' : 2 < d)
    {L T : E ≃ₗ[ℝ] E} (p : PrincipalFrame L d) {t R δ : ℝ}
    (ht : 0 < t) (hR : 0 < R) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hp : ∀ x y : E, ⟪L y,T x⟫ = t * ⟪y,x⟫)
    (hl : ∀ i : Fin d, i.val < 2 → R ≤ p.l i)
    {f : E → ℝ} (hc : ConvexOn ℝ univ f) (hn : ∀ x, 0 ≤ f x) (h0 : f 0 = 0)
    {z : E} (hb : closedBall z δ ⊆ sectionAt univ f 2) (hz : z ∉ sectionAt univ f 1)
    (hsmall : 2*(8/δ)*‖L z‖ ≤ δ^(d+2)*R) :
    ∃ G : Set E, MeasurableSet G ∧ ball z (δ/16) ⊆ slopeImage univ f G ∧
      ENNReal.ofReal ((2:ℝ)^(1-(d:ℝ))/δ^(d+2)/(8/δ)) * singularRadialMeasure μ (T '' G) ≤
        singularRadialMeasure μ (T '' ball (0:E) 1) := by
  let G := {x : E | ‖x‖ ≤ 4/δ ∧ 1/2 < ⟪z,x⟫}
  have hlin : Continuous (fun w : E => ⟪z,w⟫) := continuous_const.inner continuous_id
  have hg : MeasurableSet G := (measurableSet_le measurable_norm measurable_const).inter
    (measurableSet_lt measurable_const hlin.measurable)
  refine ⟨G,hg,core_failure_ball hc hn h0 hδ hb hz,?_⟩
  apply two_axis_gain μ hd hd' p ht hR (by positivity) (by positivity)
    (pow_le_one₀ hδ.le hδ') hp hl hg
  · intro x hx
    exact hx.1.trans_lt (div_lt_div_of_pos_right (by norm_num) hδ)
  intro x hx
  exact far_rank_of_pair ht hR (by positivity) hp hsmall hx.2

end P21481
