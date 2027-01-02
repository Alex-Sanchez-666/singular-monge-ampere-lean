import P21481.BLVarianceGap
import P21481.VaryingCenterFatou
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open scoped NNReal
variable {F g : E → ℝ} {x : E} {R m : ℝ}
open scoped ENNReal
variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [InnerProductSpace ℝ E] in
theorem bl_ball_integral_limit {f : E → ℝ} (hi : Integrable f μ) :
    Tendsto (fun n : ℕ => ∫ x in ball (0:E) ((n:ℝ)+1), f x ∂μ) atTop
      (𝓝 (∫ x, f x ∂μ)) := by
  let S (n : ℕ) := ball (0:E) ((n:ℝ)+1)
  have hm : Monotone S := fun i j hij => ball_subset_ball (add_le_add (Nat.cast_le.mpr hij) le_rfl)
  have he : (⋃ n, S n) = univ := by
    apply eq_univ_iff_forall.mpr
    intro x
    obtain ⟨n,hn⟩ := exists_nat_gt ‖x‖
    exact mem_iUnion.mpr ⟨n,mem_ball_zero_iff.mpr (by linarith)⟩
  have ht := tendsto_setIntegral_of_monotone (fun _ => measurableSet_ball) hm hi.integrableOn
  rw [he,setIntegral_univ] at ht
  exact ht

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [InnerProductSpace ℝ E] in
theorem bl_weighted_first (hg : Continuous g)
    (hi : Integrable (fun x => Real.exp (-F x)) μ)
    (hg2 : Integrable (fun x => Real.exp (-F x) * (g x)^2) μ) :
    Integrable (fun x => Real.exp (-F x) * g x) μ := by
  apply (hi.add hg2).mono' (hi.aestronglyMeasurable.mul hg.aestronglyMeasurable)
  filter_upwards with x
  simp only [Pi.add_apply,Pi.mul_apply,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
  have h : |g x| ≤ 1 + (g x)^2 := by nlinarith [sq_nonneg (|g x| - 1),sq_abs (g x)]
  simpa only [mul_add,mul_one] using mul_le_mul_of_nonneg_left h (Real.exp_pos (-F x)).le

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem bl_ball_center (hR : 0 < R) (hi : Integrable (fun x => Real.exp (-F x)) μ)
    (hj : Integrable (fun x => Real.exp (-F x) * g x) μ) :
    let c := (∫ x in ball (0:E) R, Real.exp (-F x) * g x ∂μ) /
      (∫ x in ball (0:E) R, Real.exp (-F x) ∂μ)
    (∫ x in ball (0:E) R, Real.exp (-F x) * (g x - c) ∂μ) = 0 := by
  intro c
  have : NeZero (μ.restrict (ball (0:E) R)) := by
    constructor
    intro he
    have h := Measure.restrict_apply_univ (μ := μ) (s := ball (0:E) R)
    rw [he] at h
    exact (measure_ball_pos μ 0 hR).ne h
  have hp := integral_exp_pos (μ:=μ.restrict (ball (0:E) R)) (f:=fun x => -F x) hi.integrableOn
  simp only [mul_sub]
  rw [integral_sub hj.integrableOn (hi.integrableOn.mul_const c),integral_mul_const]
  unfold c
  rw [mul_div_cancel₀ _ hp.ne',sub_self]
end P21481
