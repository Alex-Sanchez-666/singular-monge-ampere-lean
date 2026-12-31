import P21481.ModelRadialMass
open MeasureTheory Set Filter Metric Topology
open scoped ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem local_density_order (μ : Measure E) [μ.IsAddHaarMeasure]
    {f g : E → ℝ} {x : E} {D : Set E} (hx : D ∈ 𝓝 x)
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) (hg' : 0 ≤ g x)
    (h : ∀ A ⊆ D, MeasurableSet A →
      (∫⁻ y in A, ENNReal.ofReal (f y) ∂μ) ≤ ∫⁻ y in A, ENNReal.ofReal (g y) ∂μ) :
    f x ≤ g x := by
  by_contra! hn
  obtain ⟨a,ha,ha'⟩ := exists_between hn
  obtain ⟨b,hb,hb'⟩ := exists_between ha'
  obtain ⟨r,hr,hi⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hx (inter_mem (hf (Ioi_mem_nhds hb')) (hg (Iio_mem_nhds ha))))
  have he := h (ball x r) (fun y hy => (hi hy).1) measurableSet_ball
  have hlo : (∫⁻ _ in ball x r, ENNReal.ofReal b ∂μ) ≤
      ∫⁻ y in ball x r, ENNReal.ofReal (f y) ∂μ :=
    setLIntegral_mono' measurableSet_ball (fun y hy =>
      ENNReal.ofReal_le_ofReal (le_of_lt (show b < f y from (hi hy).2.1)))
  have hhi : (∫⁻ y in ball x r, ENNReal.ofReal (g y) ∂μ) ≤
      ∫⁻ _ in ball x r, ENNReal.ofReal a ∂μ :=
    setLIntegral_mono' measurableSet_ball (fun y hy =>
      ENNReal.ofReal_le_ofReal (le_of_lt (show g y < a from (hi hy).2.2)))
  have hm := hlo.trans (he.trans hhi)
  rw [setLIntegral_const,setLIntegral_const] at hm
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_ne_top) hm
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by linarith : 0 ≤ b),
    ENNReal.toReal_ofReal (by linarith : 0 ≤ a)] at ht
  exact hb.not_ge (le_of_mul_le_mul_right ht
    (ENNReal.toReal_pos (measure_ball_pos μ _ hr).ne' measure_ball_ne_top))

end P21481
