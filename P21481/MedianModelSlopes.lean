import P21481.MedianZoom
import P21481.EntirePotential
import P21481.Central
import P21481.NormalizeDensity
open MeasureTheory Set Metric Filter Topology ProbabilityTheory
open scoped ENNReal Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]


theorem median_model_slopes {U : EntirePotential μ} {b : ℝ} (hb : 0 < b)
    (hm : U.ν = ENNReal.ofReal b⁻¹ • singularRadialMeasure μ)
    {d : ℕ} (hd : 0 < d) (hf : U.f = (b⁻¹)^((d:ℝ)⁻¹) •
      modelRadial d (μ.real (ball (0:E) 1))) {x y : E} (hy : y ∈ slopes univ U.f x) :
    y = medianProfile d ((1/(b*μ.real (ball (0:E) 1)))^((d:ℝ)⁻¹)) x := by
  by_cases hx : x = 0
  · subst x
    have hma : ComparableMA μ univ U.f := by
      refine ⟨b⁻¹,b⁻¹,1,by positivity,le_rfl,one_pos,subset_univ _,?_⟩
      intro S _ hs
      rw [← U.mass S hs,hm,Measure.smul_apply,smul_eq_mul]
      exact ⟨le_rfl,le_rfl⟩
    obtain ⟨z,hz,_⟩ := central_differentiability isOpen_univ U.convex hma
    have hn : (0:E) ∈ slopes univ U.f 0 := by
      intro w _
      simpa [U.zero] using U.nonneg w
    rw [hz,mem_singleton_iff] at hy hn
    simpa [medianProfile] using hy.trans hn.symm
  let ω := μ.real (ball (0:E) 1)
  let c := (b⁻¹)^((d:ℝ)⁻¹)
  have hw : 0 < ω := ENNReal.toReal_pos (measure_ball_pos μ _ one_pos).ne' measure_ball_ne_top
  have hc : 0 < c := by unfold c; positivity
  rw [hf] at hy
  have hq : c⁻¹ • y ∈ slopes univ (modelRadial d ω) x :=
    (scaled_support_iff hc).mp (by rwa [smul_inv_smul₀ hc.ne'])
  have hg := model_gradient hd ω hx
  have he := gradient_eq_slope isOpen_univ (mem_univ x) hg.differentiableAt hq
  rw [hg.gradient] at he
  have he' := congrArg (fun z : E => c • z) he.symm
  rw [smul_inv_smul₀ hc.ne',smul_smul,← mul_assoc] at he'
  have heq : c * (1/ω)^((d:ℝ)⁻¹) = (1/(b*ω))^((d:ℝ)⁻¹) := by
    unfold c
    rw [← Real.mul_rpow (by positivity) (by positivity),show b⁻¹*(1/ω) = 1/(b*ω) by field_simp]
  rw [heq] at he'
  exact he'
end P21481
