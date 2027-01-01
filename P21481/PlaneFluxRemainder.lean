import P21481.PlaneNearApprox
open Set
namespace P21481

theorem plane_arsinh_remainder (x : ℝ) :
    |Real.arsinh x-x| ≤ Real.sqrt |x| * |x| := by
  let f := fun t => Real.arsinh t-t
  have hd (t : ℝ) : HasDerivAt f ((Real.sqrt (1+t^2))⁻¹-1) t :=
    (Real.hasDerivAt_arsinh t).sub (hasDerivAt_id' t)
  have hb (t : ℝ) (ht : t ∈ Icc (-|x|) |x|) : ‖deriv f t‖ ≤ Real.sqrt |x| := by
    have hu : |t| ≤ |x| := abs_le.mpr ht
    let r := Real.sqrt (1+t^2)
    have hr : 1 ≤ r := by
      simpa [r] using Real.sqrt_le_sqrt (show (1:ℝ) ≤ 1+t^2 by nlinarith)
    have hr' := zero_lt_one.trans_le hr
    rw [(hd t).deriv,Real.norm_eq_abs,abs_of_nonpos
      (sub_nonpos.mpr (inv_le_one_of_one_le₀ hr))]
    change -(r⁻¹-1) ≤ _
    rcases le_total 1 |x| with h|h
    · have h1 : 1 ≤ Real.sqrt |x| := by simpa using Real.sqrt_le_sqrt h
      linarith [inv_pos.mpr hr']
    have h2 : r ≤ 1+|t| := Real.sqrt_le_iff.mpr
      ⟨by positivity,by nlinarith [sq_abs t,abs_nonneg t]⟩
    have h3 : |x| ≤ Real.sqrt |x| :=
      (Real.le_sqrt (abs_nonneg _) (abs_nonneg _)).mpr (by nlinarith [abs_nonneg x])
    have h4 : 2-r ≤ r⁻¹ := by
      rw [← one_div,le_div_iff₀ hr']
      nlinarith [sq_nonneg (r-1)]
    linarith
  have h := (convex_Icc (-|x|) |x|).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (hd t).differentiableAt) hb
    (show (0:ℝ) ∈ Icc (-|x|) |x| from ⟨neg_nonpos.mpr (abs_nonneg _),abs_nonneg _⟩)
    (abs_le.mp (le_refl |x|))
  simpa [f,Real.norm_eq_abs] using h

theorem plane_flux_remainder {T : ℝ → ℝ → ℝ} {p y B : ℝ}
    (hu : |T p y/y| ≤ B) (hl : |T p (-y)/y| ≤ B) :
    |planeNearFlux T y p - T p 0/y| ≤ Real.sqrt B*B := by
  have h (x : ℝ) (hx : |x| ≤ B) : |Real.arsinh x-x| ≤ Real.sqrt B*B :=
    (plane_arsinh_remainder x).trans (by gcongr)
  have h1 := abs_le.mp (h _ hu)
  have h2 := abs_le.mp (h _ hl)
  unfold planeNearFlux
  simp only [sub_div]
  rw [abs_le]
  constructor <;> linarith
end P21481
