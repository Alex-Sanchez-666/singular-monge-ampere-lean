import P21481.PrincipalFrame
import P21481.AxisNorm
import P21481.EllipsoidComparison
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
open MeasureTheory
open scoped ENNReal
variable {L : E ≃ₗ[ℝ] E} {d : ℕ} (p : PrincipalFrame L d)
  {T B : E ≃ₗ[ℝ] E} {t s m : ℝ}

theorem axis_rank_ball (ht : 0 < t) (hm : 0 < m) (hl : ∀ i, m ≤ p.l i)
    (hp : ∀ x y : E, ⟪L y,T x⟫ = t * ⟪y,x⟫) :
    T '' ball (0:E) 1 ⊆ ball (0:E) (t/m) := by
  rintro _ ⟨x,hx,rfl⟩
  have h : ∀ i, |t / p.l i| ≤ t/m := by
    intro i
    rw [abs_of_pos (div_pos ht (p.pos i))]
    exact div_le_div_of_nonneg_left ht.le hm (hl i)
  have he := axis_norm_le (A:=T.toLinearMap) (v:=p.v) (w:=p.w)
    (l:=fun i => t / p.l i) (axis_rank p hp) (div_pos ht hm).le h x
  rw [mem_ball,dist_zero_right] at hx ⊢
  exact he.trans_lt (mul_lt_of_lt_one_right (div_pos ht hm) hx)

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

theorem shortest_axis_rate (ht : 0 < t) (hs : 0 < s) (hm : 0 < m)
    (hl : ∀ i, m ≤ p.l i)
    (hp : ∀ x y : E, ⟪L y,T x⟫ = t * ⟪y,x⟫)
    (hB : ∀ x : E, B (T x) = s • x)
    {C : ℝ} (hc : 0 < C)
    (ha : ENNReal.ofReal (volumeFactor L) * μ (ball (0:E) (1/2)) ≤
      ENNReal.ofReal C * (ENNReal.ofReal 3 *
        (ENNReal.ofReal s * angularMoment μ (B:E →ₗ[ℝ] E)))) :
    m^(d+1) * μ.real (ball (0:E) (1/2)) ≤ 3*C*t := by
  have h := measure_mono (μ:=singularRadialMeasure μ) (axis_rank_ball p ht hm hl hp)
  rw [ellipsoid_ball_mass μ T B hs hB one_pos,ENNReal.ofReal_one,one_mul,
    singularRadialMeasure_ball μ (div_pos ht hm)] at h
  have hx := ha.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h bot_le) bot_le)
  have hr := ENNReal.toReal_mono (by finiteness) hx
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (volumeFactor_pos L).le,
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hc.le,
    ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 3),
    ENNReal.toReal_ofReal (div_pos ht hm).le] at hr
  have hv : m^d ≤ volumeFactor L := by
    rw [p.product]
    simpa using (Finset.prod_le_prod₀ (s:=Finset.univ) (f:=fun _ : Fin d => m)
      (g:=p.l) (fun _ _ => hm.le) (fun i _ => hl i))
  have hy := (mul_le_mul_of_nonneg_right hv ENNReal.toReal_nonneg).trans hr
  rw [← mul_div_assoc,← mul_div_assoc] at hy
  rw [pow_succ,measureReal_def]
  linarith [(le_div_iff₀ hm).mp hy]
end P21481
