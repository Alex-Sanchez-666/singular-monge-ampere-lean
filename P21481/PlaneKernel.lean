import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Set Filter Topology
namespace P21481
noncomputable section

/-- The kernel in the planar Green identity, parametrized by squared width. -/
def planeK (a p : ℝ) := a / (2 * Real.sqrt (p^2+a)^3)

theorem planeK_pos {a : ℝ} (ha : 0 < a) (p : ℝ) : 0 < planeK a p := by
  unfold planeK
  positivity

theorem planeK_even (a p : ℝ) : planeK a (-p) = planeK a p := by
  simp [planeK]

theorem planeK_scale {L : ℝ} (hL : 0 < L) (a p : ℝ) :
    planeK (L^2*a) (L*p) = planeK a p / L := by
  unfold planeK
  rw [show (L*p)^2+L^2*a = L^2*(p^2+a) by ring,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hL.le]
  rw [div_div,show (2:ℝ)*(L*Real.sqrt (p^2+a))^3 =
    L^2*(2*Real.sqrt (p^2+a)^3*L) by ring,mul_div_mul_left _ _ (by positivity)]

theorem planeK_primitive {a : ℝ} (ha : 0 < a) (p : ℝ) :
    HasDerivAt (fun x : ℝ => x / (2 * Real.sqrt (x^2+a))) (planeK a p) p := by
  have hp : 0 < p^2+a := by positivity
  have hr := Real.sqrt_pos.mpr hp
  have hq : HasDerivAt (fun x : ℝ => x^2+a) (2*p) p := by
    simpa only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one] using HasDerivAt.add_const a ((hasDerivAt_id' p).pow 2)
  have h := HasDerivAt.sqrt hq hp.ne'
  convert (hasDerivAt_id' p).div (h.const_mul 2) (by dsimp; positivity) using 1
  unfold planeK
  try norm_num
  field_simp
  nlinarith [Real.sq_sqrt hp.le]

end
end P21481
