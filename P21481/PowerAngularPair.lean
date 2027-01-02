import P21481.PowerTrace
import P21481.SeparationPowerTests
open scoped RealInnerProductSpace
open Metric Set
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
local notation "X" => C(sphere (0:E) 1,ℝ)

theorem power_angular_pair (p : sphere (0:E) 1) (n : ℕ) :
    AngularLaplacianPair (sphereProbe p ^ n)
      (modeValue (Module.finrank ℝ E) n • (sphereProbe p ^ n) +
        ((n:ℝ)*(n-1)) • (sphereProbe p ^ (n-2))) := by
  refine ⟨fun y => ⟪(p:E),‖y‖⁻¹ • y⟫ ^ n,?_,?_,?_⟩
  · intro y hy
    have h : y ≠ 0 := hy
    have hs : ContDiffAt ℝ 2 (fun z : E => ‖z‖⁻¹ • z) y :=
      ((contDiffAt_norm ℝ h).inv (norm_ne_zero_iff.mpr h)).smul contDiffAt_id
    exact (((innerSL ℝ (p:E)).contDiff.contDiffAt.comp y hs).pow n).contDiffWithinAt
  · intro θ r hr
    dsimp only
    rw [norm_smul,Real.norm_of_nonneg hr.le,show ‖(θ:E)‖ = 1 by simp,mul_one,
      inv_smul_smul₀ hr.ne']
    rfl
  intro θ
  exact (angular_power_trace (p:=(p:E)) (x:=(θ:E)) (by simp) (by simp) n).symm

theorem separation_of_angular_symmetry (J : X →L[ℝ] ℝ)
    (hp : ∀ H : X, (∀ y, 0 ≤ H y) → (∃ y, 0 < H y) → 0 < J H)
    (hs : ∀ A B U V, AngularLaplacianPair A B → AngularLaplacianPair U V →
      J (A * V) = J (B * U)) : SphericalHarmonicSeparation E := by
  apply separation_of_power_tests J hp
  intro p n U V h
  rw [hs _ _ _ _ (power_angular_pair p n) h, add_mul,smul_mul_assoc,
    smul_mul_assoc,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
end P21481
