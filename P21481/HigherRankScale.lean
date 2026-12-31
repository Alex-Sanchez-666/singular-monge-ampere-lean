import P21481.VolumeFactor
import P21481.ProjectedCylinder
import P21481.ProjectedMomentLimit
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]


theorem higher_rank_scale (L D : ℕ → E ≃ₗ[ℝ] E) (Q : E →L[ℝ] E)
    (hD : Tendsto (fun i => (D i).toContinuousLinearEquiv.toContinuousLinearMap) atTop (𝓝 Q))
    (hrank : 2 ≤ Module.finrank ℝ (LinearMap.range Q.toLinearMap))
    (hdom : ∀ᶠ i in atTop, ∀ x, ‖Q x‖ ≤ 2 * ‖D i x‖)
    {s : ℕ → ℝ} (hs : ∀ i, 0 < s i) {m : ℝ} (hm : 0 < m)
    (hb : Tendsto (fun i => (ENNReal.ofReal (s i) * angularMoment μ (D i:E →ₗ[ℝ] E)).toReal /
      volumeFactor (L i)) atTop (𝓝 m)) :
    let a := m / ((singularRadialMeasure μ).map Q (ball 0 1)).toReal
    0 < a ∧ Tendsto (fun i => s i / volumeFactor (L i)) atTop (𝓝 a) := by
  let b := (singularRadialMeasure μ).map Q (ball 0 1)
  have hf : b ≠ ∞ := by
    unfold b
    rw [Measure.map_apply Q.continuous.measurable measurableSet_ball]
    exact ne_top_of_le_ne_top (projected_cylinder_finite μ Q hrank 1)
      (measure_mono (preimage_mono ball_subset_closedBall))
  have hp : 0 < b := by
    unfold b
    rw [Measure.map_apply Q.continuous.measurable measurableSet_ball]
    have ho : IsOpen (Q ⁻¹' ball 0 1) := isOpen_ball.preimage Q.continuous
    obtain ⟨r,hr,h⟩ := Metric.isOpen_iff.mp ho 0 (by simp)
    apply lt_of_lt_of_le _ (measure_mono h)
    rw [singularRadialMeasure_ball μ hr]
    exact ENNReal.ofReal_pos.mpr hr
  have hbr := ENNReal.toReal_pos hp.ne' hf
  have ht := projected_moment_limit μ D Q hD (by norm_num : (0:ℝ) ≤ 2)
    hdom (projected_cylinder_finite μ Q hrank 2)
  have hu : Tendsto (fun i => (angularMoment μ (D i:E →ₗ[ℝ] E)).toReal) atTop (𝓝 b.toReal) :=
    (ENNReal.tendsto_toReal hf).comp ht
  refine ⟨div_pos hm hbr,(hb.div hu hbr.ne').congr' ?_⟩
  filter_upwards [hu.eventually (Ioi_mem_nhds hbr)] with i hi
  have h : (angularMoment μ (D i:E →ₗ[ℝ] E)).toReal ≠ 0 := ne_of_gt hi
  simp only [Pi.div_apply,ENNReal.toReal_mul,ENNReal.toReal_ofReal (hs i).le]
  rw [div_right_comm,mul_div_cancel_right₀ _ h]
end P21481
