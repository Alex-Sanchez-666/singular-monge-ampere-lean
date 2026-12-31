import P21481.HeightLossIntegral
import P21481.LimitFunctionalAC
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem height_scalar_right {I P : ℝ → ℝ} {M D A L β γ v d : ℝ}
    (hv : 0 < v) (hb : 0 < β) (hd : (1 + 2*d)*β = 1 + γ)
    (hi : HasDerivWithinAt I M (Ioi v) v) (hp : HasDerivWithinAt P D (Ioi v) v)
    (he : L = β / v * A - M + γ / β ^ 2 * P v - v / β ^ 2 * D) :
    HasDerivWithinAt (fun t => (1+γ) / t ^ γ * (I t / t + P t / β ^ 2))
      ((1+γ) / v ^ γ / v * (β / v * (A - (1 + 2*d) * I v) - L)) (Ioi v) v := by
  have hx := (hasDerivAt_id' v).hasDerivWithinAt (s := Ioi v)
  have ht := hx.rpow_const (p := γ) (Or.inl hv.ne')
  have hpow := Real.rpow_pos_of_pos hv γ
  have hc := ((hasDerivAt_const v (1+γ)).hasDerivWithinAt).fun_div ht hpow.ne'
  have h := hc.fun_mul ((hi.fun_div hx hv.ne').add (hp.div_const (β^2)))
  apply h.congr_deriv
  simp only [Pi.add_apply,Real.rpow_sub_one hv.ne',one_mul,zero_mul,zero_sub,mul_one,he]
  rw [show β / v * (A - (1 + 2*d) * I v) =
    β / v * A - (1+γ) / v * I v by rw [← hd]; ring]
  field_simp
  ring

end P21481
