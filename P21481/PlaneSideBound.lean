import P21481.PlaneDivergence
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

theorem planeSide_bound {c P y p A D : ℝ} (hc : 0 < c) (hA : 0 ≤ A)
    {B Q : ℝ → ℝ → ℝ}
    (h0 : |planeRow c P y p| ≤ A/(1+|p|)^3)
    (h1 : |deriv (planeRow c P y) p| ≤ A/(1+|p|)^4)
    (hb : |B p y / y| ≤ D*(1+|p|)^2) (hq : |Q y p| ≤ D*(1+|p|)^2) :
    |planeSide c P B Q y p| ≤ 2*c*A*D/(1+|p|) := by
  rw [planeSide,abs_mul,abs_of_pos hc, mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) hc.le).trans ?_
  rw [abs_mul,abs_mul]
  have hs : A/(1+|p|)^4 ≤ A/(1+|p|)^3 := by
    refine div_le_div_of_nonneg_left hA (by positivity) ?_
    exact pow_le_pow_right₀ (by linarith [abs_nonneg p]) (by decide)
  have ha : 0 ≤ A/(1+|p|)^3 := by positivity
  refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul h0 hq (abs_nonneg _) ha)
    (mul_le_mul (h1.trans hs) hb (abs_nonneg _) ha)) hc.le).trans_eq ?_
  field_simp
  ring

theorem planeSide_vanish {a b : ℝ} {H : ℝ → ℝ → ℝ} {C : ℝ}
    (hh : ∀ y ∈ Icc a b, ∀ p, |H y p| ≤ C/(1+|p|)) :
    Tendsto (fun R : ℝ => ∫ y in Icc a b, H y R - H y (-R)) atTop (𝓝 0) := by
  have ht : Tendsto (fun R : ℝ => 2*C/(1+R)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun x => le_add_of_nonneg_left
      (by norm_num : (0:ℝ) ≤ 1) (a:=x)) tendsto_id)
  have ht' := ht.mul_const (volume.real (Icc a b))
  rw [zero_mul] at ht'
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht'
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with R hr
  refine (norm_integral_le_of_norm_le (show IntegrableOn (fun _ => 2*C/(1+R)) (Icc a b) volume from
    integrableOn_const (measure_Icc_lt_top.ne)) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    rw [Real.norm_eq_abs]
    refine ((abs_sub _ _).trans (add_le_add (hh y hy R) (hh y hy (-R)))).trans_eq ?_
    rw [abs_neg,abs_of_nonneg hr]
    ring
  rw [setIntegral_const,smul_eq_mul,mul_comm]

end
end P21481
