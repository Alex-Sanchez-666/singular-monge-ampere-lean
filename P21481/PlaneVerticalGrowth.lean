import P21481.PlaneCoordinates
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

variable {U X Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ}

theorem plane_vertical_growth {c K A : ℝ} (hc : 0 < c) (hk : 0 ≤ K) (ha : 0 ≤ A)
    (ht : ∀ p y, |T p y| ≤ K*(1+|p|+|y|)^2)
    (hv : ∀ x y : ℝ, |Y (x,y)|^8 ≤ A*(1+|x|+|y|)) :
    ∃ C ≥ (0:ℝ), ∀ p y, |Y (T p y,y)| ≤ C*Real.sqrt (1+|p|+Real.sqrt (4*c*|y|)) := by
  let D := 1+(4*c)⁻¹
  let M := A*(1+K)*D^2
  have hm : 0 ≤ M := by unfold M D; positivity
  refine ⟨1+M,by positivity,?_⟩
  intro p y
  let s := Real.sqrt (4*c*|y|)
  let L := 1+|p|+s
  let W := 1+|p|+|y|
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hL : 1 ≤ L := by unfold L; linarith [abs_nonneg p]
  have hw : 1 ≤ W := by unfold W; linarith [abs_nonneg p,abs_nonneg y]
  have hwy : W ≤ D*L^2 := by
    have h1 : 1+|p| ≤ L^2 := (show 1+|p| ≤ L by unfold L; linarith).trans
      (le_self_pow₀ hL (by decide))
    have h2 : |y| ≤ (4*c)⁻¹ * L^2 := by
      rw [le_inv_mul_iff₀ (by positivity)]
      have he : s^2 = 4*c*|y| := Real.sq_sqrt (by positivity)
      rw [← he]
      exact pow_le_pow_left₀ hs (by unfold L; linarith [abs_nonneg p]) _
    unfold W D
    linarith only [h1,h2]
  have hw' : 1+|T p y|+|y| ≤ (1+K)*W^2 := by
    have hh : |T p y| ≤ K*W^2 := ht p y
    have he : 1+|y| ≤ W := by unfold W; linarith [abs_nonneg p]
    linarith only [he,hh,le_self_pow₀ hw (by decide : 2 ≠ 0)]
  have h8 : |Y (T p y,y)|^8 ≤ M * L^4 := by
    refine (hv _ _).trans ((mul_le_mul_of_nonneg_left hw' ha).trans ?_)
    have h2 := pow_le_pow_left₀ (zero_le_one.trans hw) hwy 2
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1+K)) ha).trans_eq
      (by unfold M; ring)
  have hM : M ≤ (1+M)^8 := (show M ≤ 1+M by linarith).trans
    (le_self_pow₀ (by linarith) (by decide))
  apply le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by positivity)
  change _ ≤ ((1+M)*Real.sqrt L)^8
  rw [mul_pow,show Real.sqrt L ^ 8 = L^4 by
    rw [show (8:ℕ) = 2*4 by decide,pow_mul,Real.sq_sqrt (zero_le_one.trans hL)]]
  exact h8.trans (mul_le_mul_of_nonneg_right hM (by positivity))

end
end P21481
