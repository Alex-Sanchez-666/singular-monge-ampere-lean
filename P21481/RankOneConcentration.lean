import P21481.MovingPoleTailSmall
import P21481.UnitPoleFrame
import P21481.PoleLineDistance
import P21481.RankOneGenerator
import P21481.ProjectedUnitMass
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]


theorem rank_one_concentration (hd : 1 < Module.finrank ℝ E)
    (D : ℕ → E ≃ₗ[ℝ] E) (Q : E →L[ℝ] E)
    (hD : Tendsto (fun i => (D i).toContinuousLinearEquiv.toContinuousLinearMap) atTop (𝓝 Q))
    (hrank : Module.finrank ℝ (LinearMap.range Q.toLinearMap) = 1) :
    ∃ e : E, ‖e‖ = 1 ∧ (∀ x, ⟪e,Q x⟫ • e = Q x) ∧
      ∀ δ ε : ℝ, 0 < δ → 0 < ε → ∀ᶠ n in atTop,
        (singularRadialMeasure μ).map (D n) {x | ‖x‖ < 1 ∧ δ < ‖x - ⟪e,x⟫ • e‖} ≤
          ENNReal.ofReal ε * angularMoment μ (D n:E →ₗ[ℝ] E) := by
  let d := Module.finrank ℝ E
  have hd0 : 0 < d := lt_trans zero_lt_one hd
  let : NeZero d := ⟨hd0.ne'⟩
  obtain ⟨v,hv,hq⟩ := rank_one_generator Q hrank
  obtain ⟨hn,hu,_⟩ := moving_pole_limit D Q hD hv
  choose w hw using fun n => unit_pole_frame (show Module.finrank ℝ E = d from rfl) (hn n)
  refine ⟨Q v,hv,hq,?_⟩
  intro δ ε hδ hε
  let b := min (δ / 2 / (d:ℝ)) 1
  have hb : 0 < b := by unfold b; positivity
  have hdb : (d:ℝ)*b ≤ δ / 2 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < (d:ℝ))).mp (min_le_left _ _)
  let G := {x : E | ‖x‖ < 1 ∧ δ < ‖x - ⟪Q v,x⟫ • Q v‖}
  have hg : MeasurableSet G := ((isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const (show Continuous (fun x : E => ‖x - ⟪Q v,x⟫ • Q v‖) by fun_prop))).measurableSet
  filter_upwards [moving_pole_tail_small μ rfl hd D Q hD hv hq w hw hb (min_le_right _ _) hε,
    hu.eventually (ball_mem_nhds (Q v) (by positivity : 0 < δ/4))] with n ht hu'
  have hnear : ‖w n 0-Q v‖ < δ/4 := by rw [hw,← dist_eq_norm]; exact hu'
  have hi : G ⊆ shortTail (w n) 1 b := by
    rintro x ⟨hx,h⟩
    by_contra hn'
    linarith [pole_line_distance (w n) hv hb.le hx hn']
  have he (A : Set E) : D n ⁻¹' A = (D n).symm '' A := by
    ext x
    exact ⟨fun h => ⟨D n x,h,(D n).symm_apply_apply x⟩,by rintro ⟨y,hy,rfl⟩; simpa using hy⟩
  have hm : Measurable (D n) := (D n).toContinuousLinearEquiv.continuous.measurable
  rw [moment_as_projected_mass μ (D n),Measure.map_apply hm hg,
    Measure.map_apply hm measurableSet_ball,he,he]
  exact (measure_mono (image_mono hi)).trans ht
end P21481
