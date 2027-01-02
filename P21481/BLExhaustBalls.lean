import P21481.BLBallCenter
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open scoped NNReal
variable {F g : E → ℝ} {x : E} {R m : ℝ}
open scoped ENNReal
variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem bl_exhaust_balls (hf : Continuous F) (hg : Continuous g)
    (hi : Integrable (fun x => Real.exp (-F x)) μ)
    (hg2 : Integrable (fun x => Real.exp (-F x) * (g x)^2) μ)
    {A : ℝ≥0∞}
    (hl : ∀ R > (0:ℝ), ∀ c : ℝ,
      (∫ x in ball (0:E) R, Real.exp (-F x) * (g x - c) ∂μ) = 0 →
      (∫⁻ x in ball (0:E) R, ENNReal.ofReal (Real.exp (-F x)) *
        ENNReal.ofReal ((g x - c)^2) ∂μ) ≤ A) :
    ∃ c : ℝ, (∫⁻ x, ENNReal.ofReal (Real.exp (-F x)) *
      ENNReal.ofReal ((g x - c)^2) ∂μ) ≤ A := by
  have hj := bl_weighted_first μ hg hi hg2
  let S (n : ℕ) := ball (0:E) ((n:ℝ)+1)
  let W (x : E) := Real.exp (-F x)
  let G (a : ℝ) (x : E) := ENNReal.ofReal (W x) * ENNReal.ofReal ((g x-a)^2)
  have he (a : ℝ) (x : E) : G a x = ENNReal.ofReal (W x * (g x-a)^2) :=
    (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
  have hm (a : ℝ) : AEMeasurable (G a) μ := by
    rw [show G a = fun x => ENNReal.ofReal (W x * (g x-a)^2) from funext (he a)]
    exact (ENNReal.continuous_ofReal.comp
      (show Continuous (fun x => W x * (g x-a)^2) by unfold W; fun_prop)).measurable.aemeasurable
  have hc (x : E) : Continuous fun a => G a x := by
    simp_rw [he]
    exact ENNReal.continuous_ofReal.comp
      (show Continuous (fun a : ℝ => W x * (g x-a)^2) by fun_prop)
  have hu : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∈ S n := by
    filter_upwards with x
    obtain ⟨N,hN⟩ := exists_nat_gt ‖x‖
    filter_upwards [eventually_ge_atTop N] with n hn
    exact mem_ball_zero_iff.mpr (by linarith [show (N:ℝ) ≤ n by exact_mod_cast hn])
  have hp := integral_exp_pos (f:=fun x => -F x) hi
  have ht := (bl_ball_integral_limit μ hj).div (bl_ball_integral_limit μ hi) hp.ne'
  exact ⟨_,varying_center_fatou μ (F:=G) hm (Eventually.of_forall hc)
    (s:=S) (fun _ => measurableSet_ball) hu ht
    (fun n => hl _ (by positivity) _ (bl_ball_center μ (by positivity) hi hj))⟩
end P21481
