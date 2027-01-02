import P21481.BrunnMinkowskiProof
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E]

/-- The positive part accounts for empty fibers. -/
noncomputable def plPower (n : ℕ) (x : ℝ) : ℝ := (max (1 + x/n) 0)^n

theorem pl_power_bounds {n : ℕ} (hn : 0 < n) (x : ℝ) :
    0 ≤ plPower n x ∧ plPower n x ≤ Real.exp x := by
  have h : 0 < (n:ℝ) := by positivity
  refine ⟨pow_nonneg (le_max_right _ _) _,?_⟩
  have hb : max (1+x/n) 0 ≤ Real.exp (x/n) :=
    max_le (by linarith [Real.add_one_le_exp (x/n)]) (Real.exp_pos _).le
  apply (pow_le_pow_left₀ (le_max_right _ _) hb n).trans
  rw [← Real.exp_nat_mul,mul_div_cancel₀ _ h.ne']

theorem pl_power_limit (x : ℝ) : Tendsto (fun n => plPower n x) atTop (𝓝 (Real.exp x)) := by
  apply (Real.tendsto_one_add_div_pow_exp x).congr'
  obtain ⟨N,hN⟩ := exists_nat_gt |x|
  filter_upwards [eventually_ge_atTop N] with n hn
  have h : |x| < (n:ℝ) := hN.trans_le (by exact_mod_cast hn)
  have hn' : 0 < (n:ℝ) := lt_of_le_of_lt (abs_nonneg _) h
  have ha : 0 ≤ 1 + x/n := by
    have : -1 < x/n := (lt_div_iff₀ hn').mpr (by linarith [(abs_lt.mp h).1])
    linarith
  simp only [plPower,max_eq_left ha]

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {D : Set E} {f : E → ℝ}

theorem pl_power_integrable (hf : Continuous f) (hi : IntegrableOn (fun x => Real.exp (f x)) D μ)
    {n : ℕ} (hn : 0 < n) : IntegrableOn (fun x => plPower n (f x)) D μ := by
  apply hi.mono' (show Continuous (fun x => plPower n (f x)) by unfold plPower; fun_prop).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_of_nonneg (pl_power_bounds hn _).1]
  exact (pl_power_bounds hn _).2

theorem pl_integral_limit (hf : Continuous f) (hi : IntegrableOn (fun x => Real.exp (f x)) D μ) :
    Tendsto (fun n => ∫ x in D, plPower n (f x) ∂μ) atTop
      (𝓝 (∫ x in D, Real.exp (f x) ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun x => Real.exp (f x))
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact (pl_power_integrable hf hi hn).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop 0] with n hn
    filter_upwards with x
    rw [Real.norm_of_nonneg (pl_power_bounds hn _).1]
    exact (pl_power_bounds hn _).2
  · exact hi
  exact Eventually.of_forall fun x => pl_power_limit (f x)
end P21481
