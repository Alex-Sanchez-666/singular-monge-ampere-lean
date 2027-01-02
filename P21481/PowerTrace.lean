import P21481.LinearPowerJet
import P21481.LowerMomentInverse
open Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E]

theorem power_trace {p : E} (hp : ‖p‖ = 1) (x : E) (n : ℕ) :
    ∑ i, lineSecond (fun y => ⟪p,y⟫ ^ n) x (stdOrthonormalBasis ℝ E i) =
      (n:ℝ)*(n-1)*⟪p,x⟫ ^ (n-2) := by
  let b := stdOrthonormalBasis ℝ E
  have he : (∑ i, ⟪p,b i⟫^2) = 1 := by
    have h := congrArg (fun z => ⟪p,z⟫) (b.sum_repr' p)
    simp only [inner_sum,real_inner_smul_right,real_inner_self_eq_norm_sq,hp,one_pow] at h
    simpa only [real_inner_comm (b _) p,← sq] using h
  simp_rw [fun v => (linear_power_jet p x v n).2]
  rw [← Finset.mul_sum, he, mul_one]

omit [FiniteDimensional ℝ E] in
theorem power_radial (p x : E) (n : ℕ) :
    lineFirst (fun y => ⟪p,y⟫ ^ n) x x = n * ⟪p,x⟫ ^ n ∧
    lineSecond (fun y => ⟪p,y⟫ ^ n) x x = (n:ℝ)*(n-1)*⟪p,x⟫ ^ n := by
  rw [(linear_power_jet p x x n).1,(linear_power_jet p x x n).2]
  match n with
  | 0 => simp
  | 1 => simp
  | k+2 =>
    simp only [Nat.add_sub_cancel,show k+2-1 = k+1 by omega,pow_add,pow_one]
    constructor <;> ring

theorem angular_power_trace {p x : E} (hp : ‖p‖ = 1) (hx : ‖x‖ = 1) (n : ℕ) :
    ∑ i, lineSecond (fun y => ⟪p,‖y‖⁻¹ • y⟫ ^ n) x (stdOrthonormalBasis ℝ E i) =
      modeValue (Module.finrank ℝ E) n * ⟪p,x⟫^n +
        (n:ℝ)*(n-1)*⟪p,x⟫^(n-2) := by
  have h := polar_laplacian hx 1 (Z := fun y => ⟪p,y⟫ ^ n) (((innerSL ℝ p).contDiff.contDiffAt).pow n)
  simp only [one_smul, power_trace hp, (power_radial p x n).1, (power_radial p x n).2] at h
  rw [h,modeValue]
  ring
end P21481
