import P21481.RayStrict
import P21481.RayJacobian
import P21481.ConstructedRank
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e y : E}

theorem rayH_strict (a : ℕ) (hy : 0 < ⟪e,y⟫)
    {z : E} (hz : z = 0 ∨ 0 < ⟪e,z⟫) (hne : z ≠ y) :
    rayH e a y + ⟪rayF e a y,z-y⟫ < rayH e a z := by
  have h := rayMono_strict (show a < a+2 by omega) hy hz hne
  have heq := (rayMono_deriv hy (a+2) a).unique (rayH_deriv a hy)
  rw [heq,innerSL_apply_apply] at h
  exact h

theorem rayH_support (a : ℕ) {X : Set E} (hX : ∀ z ∈ X, 0 < ⟪e,z⟫)
    (hy : 0 < ⟪e,y⟫) : rayF e a y ∈ slopes (insert 0 X) (rayH e a) y := by
  intro z hz
  by_cases hn : z = y
  · simp [hn]
  exact (rayH_strict a hy (hz.imp_right (hX z)) hn).le

theorem rayF_injective (e : E) (a : ℕ) : InjOn (rayF e a) {z | 0 < ⟪e,z⟫} :=
  strict_support_injective (H:=rayH e a) (fun _ hy _ hz hn => rayH_strict a hy (.inr hz) hn)

theorem rayF_positive (a : ℕ) (hy : 0 < ⟪e,y⟫) :
    rayH e a y < ⟪rayF e a y,y⟫ := by
  have h := rayH_strict a hy (z:=0) (.inl rfl) (ray_ne_zero hy).symm
  simp only [zero_sub,inner_neg_right,show rayH e a 0 = 0 by simp [rayH,rayMono]] at h
  linarith
end P21481
