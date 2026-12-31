import P21481.BallDifferentiable
import P21481.BallSupport
import P21481.LimitGradientLaw
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem round_gradient_mass (μ : Measure E) [μ.IsAddHaarMeasure] (n : ℕ)
    {a : ℝ} (ha : 0 < a)
    (hm : μ.map (gradient (fun y => a * ballInverse n y)) = singularRadialMeasure μ) :
    μ.real (ball (0:E) 1) = a := by
  have hg (y : E) : gradient (fun z => a * ballInverse n z) y = a • ballRank n y := by
    apply gradient_eq_slope isOpen_univ (mem_univ _) ((ballInverse_diff n y).const_mul a)
    intro z hz
    rw [real_inner_smul_left]
    have h := ballRank_support (X := univ) n y z hz
    linarith [mul_le_mul_of_nonneg_left h ha.le]
  have he : gradient (fun z => a * ballInverse n z) ⁻¹' ball (0:E) a = ball 0 1 := by
    ext y
    rw [mem_preimage,hg,mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg ha.le,
      ballRank_norm,mem_ball_zero_iff]
    constructor
    · intro h
      exact lt_of_not_ge fun h' => h.not_ge (le_mul_of_one_le_right ha.le (one_le_pow₀ h'))
    intro h
    exact mul_lt_of_lt_one_right ha (pow_lt_one₀ (norm_nonneg _) h (by omega))
  have h := singularRadialMeasure_ball μ ha
  rw [← hm,Measure.map_apply (gradient_measurable _) measurableSet_ball,he] at h
  rw [Measure.real,h,ENNReal.toReal_ofReal ha.le]

end P21481
