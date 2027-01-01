import P21481.PlaneCoordinates
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

variable {U X Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ}

theorem plane_horizontal_surjective {A : ℝ} (ha : 0 ≤ A)
    (hl : ∀ x : ℝ, |x| * Real.sqrt |x| ≤ A*(1+2*U (x/2,0)))
    (hs : ∀ x y u v, U (x,y) + X (x,y)*(u-x) + Y (x,y)*(v-y) ≤ U (u,v))
    (hx : Continuous X) (p y : ℝ) : ∃ x, X (x,y) = p := by
  let M := |1+U (0,y)+U (0,-y)|
  have hm : 0 ≤ M := abs_nonneg _
  obtain ⟨s,hmax⟩ := exists_gt (max 1 (A*(M+|p|)))
  obtain ⟨hs1,hs2⟩ := max_lt_iff.mp hmax
  have hs0 := zero_lt_one.trans hs1
  have hr : 1 ≤ s^2 := by nlinarith
  have hlarge (x : ℝ) (he : |x| = s^2) : p*x < X (x,y)*x := by
    by_contra! hn
    have h1 := hs (x/2) 0 x y
    have h2 := hs (x/2) 0 0 (-y)
    have h3 := hs x y 0 y
    have h4 := le_abs_self (p*x)
    rw [abs_mul] at h4
    have h5 : 1+U (0,y)+U (0,-y) ≤ M := le_abs_self _
    have h6 : 1+2*U (x/2,0) ≤ |x| * (M+|p|) := by
      linarith only [h1,h2,h3,h4,h5,hn,le_mul_of_one_le_right hm (he.symm ▸ hr : 1 ≤ |x|)]
    have hh := (hl x).trans (mul_le_mul_of_nonneg_left h6 ha)
    rw [he,Real.sqrt_sq hs0.le] at hh
    linarith only [hh,mul_lt_mul_of_pos_left hs2 (pow_pos hs0 2)]
  have hp := hlarge (s^2) (abs_of_pos (pow_pos hs0 2))
  have hn := hlarge (-(s^2)) (by rw [abs_neg,abs_of_pos (pow_pos hs0 2)])
  rw [mul_neg,mul_neg,neg_lt_neg_iff] at hn
  have hc : Continuous (fun x => X (x,y)) := hx.comp (continuous_id'.prodMk continuous_const)
  obtain ⟨x,_,h⟩ := intermediate_value_Icc (neg_le_self (sq_nonneg s)) hc.continuousOn
    (show p ∈ Icc (X (-(s^2),y)) (X (s^2,y)) from
      ⟨(lt_of_mul_lt_mul_right hn (sq_nonneg s)).le,
        (lt_of_mul_lt_mul_right hp (sq_nonneg s)).le⟩)
  exact ⟨x,h⟩

end
end P21481
