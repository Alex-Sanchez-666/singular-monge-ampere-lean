import P21481.PlaneKernel
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

theorem planeK_moment_primitive {a : ℝ} (ha : 0 < a) (p : ℝ) :
    HasDerivAt (fun x : ℝ => -a / (2 * Real.sqrt (x^2+a))) (p * planeK a p) p := by
  have hp : 0 < p^2+a := by positivity
  have hr := Real.sqrt_pos.mpr hp
  have hq : HasDerivAt (fun x : ℝ => x^2+a) (2*p) p := by
    simpa only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one] using HasDerivAt.add_const a ((hasDerivAt_id' p).pow 2)
  have h := HasDerivAt.sqrt hq hp.ne'
  convert (hasDerivAt_const p (-a)).div (h.const_mul 2) (by dsimp; positivity) using 1
  unfold planeK
  try dsimp
  field_simp
  ring

theorem planeK_moment {a : ℝ} (ha : 0 < a) :
    (∫ p : ℝ, |p| * planeK a p) = Real.sqrt a := by
  have ht : Tendsto (fun x : ℝ => -a / (2 * Real.sqrt (x^2+a))) atTop (𝓝 0) := by
    apply tendsto_const_nhds.div_atTop
    refine tendsto_atTop_mono ?_ tendsto_id
    intro x
    change x ≤ 2 * Real.sqrt (x^2+a)
    have h := Real.sqrt_le_sqrt (le_add_of_nonneg_right ha.le (a:=x^2))
    rw [Real.sqrt_sq_eq_abs] at h
    linarith [le_abs_self x,abs_nonneg x]
  have hm := integral_Ioi_of_hasDerivAt_of_nonneg' (a:=0) (g':=fun p => p * planeK a p)
    (fun x _ => planeK_moment_primitive ha x)
    (fun x hx => mul_nonneg (le_of_lt hx) (planeK_pos ha x).le) ht
  have h := integral_comp_abs (f:=fun p => p * planeK a p)
  simp only [planeK,sq_abs] at h
  unfold planeK at hm ⊢
  rw [h,hm,zero_pow (by decide : 2 ≠ 0),zero_add]
  have hr := Real.sqrt_pos.mpr ha
  field_simp
  nlinarith [Real.sq_sqrt ha.le]

theorem planeK_moment_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (fun p : ℝ => |p| * planeK a p) := by
  by_contra h
  have he := planeK_moment ha
  rw [integral_undef h] at he
  exact (Real.sqrt_pos.mpr ha).ne he

end
end P21481
