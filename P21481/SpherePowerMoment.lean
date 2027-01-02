import P21481.PeakPowerPositive
open Metric Set
open scoped RealInnerProductSpace
namespace P21481

theorem moment_unshift {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    (J : C(Y,ℝ) →L[ℝ] ℝ) (g F : C(Y,ℝ)) (n : ℕ)
    (h : J ((1 + g)^n * F) ≠ 0) : ∃ k : ℕ, J (g^k * F) ≠ 0 := by
  by_contra! hz
  have he (r k : ℕ) : J ((1 + g)^r * (g^k * F)) = 0 := by
    induction r generalizing k with
    | zero => simpa using hz k
    | succ r ih =>
      rw [show (1 + g)^(r+1) * (g^k * F) =
        (1+g)^r * (g^k * F) + (1+g)^r * (g^(k+1) * F) by ring,
        map_add,ih,ih,add_zero]
  exact h (by simpa using he n 0)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
local notation "X" => C(sphere (0:E) 1,ℝ)

noncomputable def sphereProbe (p : sphere (0:E) 1) : X :=
  ⟨fun y => ⟪(p:E),(y:E)⟫,by fun_prop⟩

theorem sphere_positive_moment (J : X →L[ℝ] ℝ)
    (hp : ∀ H : X, (∀ y, 0 ≤ H y) → (∃ y, 0 < H y) → 0 < J H)
    (F : X) (p : sphere (0:E) 1) (hf : 0 < F p) :
    ∃ k : ℕ, J (sphereProbe p ^ k * F) ≠ 0 := by
  have he (y : sphere (0:E) 1) : (1 + sphereProbe p) y = 1 + ⟪(p:E),(y:E)⟫ := rfl
  have hp' : ‖(p:E)‖ = 1 := by simp
  have hg : (1 + sphereProbe p) p = 2 := by
    rw [he,real_inner_self_eq_norm_sq,hp']
    norm_num
  have hb (y : sphere (0:E) 1) : 0 ≤ (1+sphereProbe p) y ∧ (1+sphereProbe p) y ≤ 2 := by
    have h := abs_real_inner_le_norm (p:E) (y:E)
    rw [hp', show ‖(y:E)‖ = 1 by simp,one_mul,abs_le] at h
    rw [he]
    constructor <;> linarith
  have hs (y : sphere (0:E) 1) (h : (1+sphereProbe p) y = 2) : y = p := by
    rw [he] at h
    have ht := norm_sub_sq_real (p:E) (y:E)
    rw [hp', show ‖(y:E)‖ = 1 by simp] at ht
    exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith : ‖(p:E)-(y:E)‖ = 0))).symm
  obtain ⟨n,hn⟩ := peak_power_positive J hp F _ p hf hg hb hs
  exact moment_unshift J _ _ n hn.ne'
end P21481
