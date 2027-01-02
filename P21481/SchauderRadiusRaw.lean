import P21481.SchauderFrozenAverage
import P21481.SmoothPlus
open scoped ContDiff
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem schRadius_pow (d : ℕ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t : ℝ => t^d) ((d:ℝ)*r^d/r) r := by
  convert (hasDerivAt_id' r).pow d using 1
  cases d with
  | zero => simp
  | succ n =>
    simp only [Nat.add_sub_cancel,pow_succ]
    field_simp

theorem schRadius_quad (c : ℝ) (B : E →L[ℝ] E) (y : E) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t : ℝ => schQuad c B (t⁻¹ • y))
      (-2 * schQuad c B (r⁻¹ • y) / r) r := by
  have e (t : ℝ) : schQuad c B (t⁻¹ • y) = (t⁻¹)^2 * schQuad c B y := by
    unfold schQuad
    rw [map_smul,real_inner_smul_left,real_inner_smul_right]
    ring
  simp_rw [e]
  convert ((hasDerivAt_inv hr.ne').pow 2).mul_const (schQuad c B y) using 1
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp

theorem schRadius_raw (d : ℕ) (c : ℝ) (B : E →L[ℝ] E) (y : E) {r Z : ℝ}
    (hr : 0 < r) (hZ : 0 < Z) :
    let q := schQuad c B (r⁻¹ • y)
    HasDerivAt (fun t : ℝ => schProfile c B (t⁻¹ • y) / (t^d * Z))
      (-((d:ℝ) * schCut q + 2 * q * deriv schCut q) / (r * (r^d * Z))) r := by
  intro q
  have h := (schCut.contDiff (n:=1)).differentiable one_ne_zero q
  have hs : HasDerivAt (fun t : ℝ => schProfile c B (t⁻¹ • y))
      (deriv schCut q * (-2*q/r)) r :=
    h.hasDerivAt.comp r (schRadius_quad c B y hr)
  convert hs.div ((schRadius_pow d hr).mul_const Z) (by positivity) using 1
  change _ = (_ * (r^d * Z) - schCut q * _) / _
  field_simp
  ring

end P21481
