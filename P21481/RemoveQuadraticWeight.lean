import P21481.WeightedVarianceBound
import P21481.ClipCenter
import P21481.PositionFatou
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem remove_quadratic_weight (ν : Measure E) {V : E → ℝ} {Z : E → E}
    (hv : Continuous V) (hz : Continuous Z) {R : ℝ} (hr : 0 ≤ R)
    (hb : ∀ᵐ y ∂ν, ‖Z y‖ ≤ R) {A : ℝ≥0∞}
    (h : ∀ δ : ℝ, 0 < δ → ∃ a : E,
      (∫⁻ y, ENNReal.ofReal (Real.exp (-(V y + δ * ‖y‖^2 / 2))) *
        ENNReal.ofReal (‖Z y - a‖^2) ∂ν) ≤ A) :
    ∃ a : E, (∫⁻ y, ENNReal.ofReal (Real.exp (-V y)) *
      ENNReal.ofReal (‖Z y - a‖^2) ∂ν) ≤ A := by
  obtain ⟨δ,_,hδ,hd⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose a ha using (fun n => h (δ n) (hδ n))
  obtain ⟨p,_,φ,hφ,hlim⟩ := (isCompact_closedBall (0:E) (2*R)).tendsto_subseq
    (fun n => clipCenter_mem hr (a n))
  let F := fun (n : ℕ) (y : E) =>
    ENNReal.ofReal (Real.exp (-(V y + δ (φ n) * ‖y‖^2 / 2))) *
      ENNReal.ofReal (‖Z y - clipCenter R (a (φ n))‖^2)
  refine ⟨p,position_fatou ν (F := F) ?_ ?_ (C := 0) (by simp)
    (e := fun _ => 0) tendsto_const_nhds ?_⟩
  · intro n
    unfold F
    exact Measurable.aemeasurable (by fun_prop)
  · apply Eventually.of_forall
    intro y
    simp only [F,← ENNReal.ofReal_mul (Real.exp_pos _).le]
    have ht := hd.comp hφ.tendsto_atTop
    have ht' : Tendsto (fun n => V y + δ (φ n) * ‖y‖^2 / 2) atTop (𝓝 (V y)) := by
      simpa using (tendsto_const_nhds (x := V y)).add ((ht.mul_const (‖y‖^2)).div_const 2)
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (((Real.continuous_exp.tendsto _).comp ht'.neg).mul (((tendsto_const_nhds (x := Z y)).sub hlim).norm.pow 2))
  · intro n
    rw [zero_mul,add_zero]
    refine le_trans ?_ (ha (φ n))
    apply lintegral_mono_ae
    filter_upwards [hb] with y hy
    exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
      (clipCenter_le hy (a (φ n)))) bot_le

end P21481
