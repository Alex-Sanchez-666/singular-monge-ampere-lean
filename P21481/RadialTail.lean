import P21481.EdgeTailDerivative
open Set
namespace P21481

theorem radialTail_factor {a : ℕ} (ha : 0 < a) {r Q : ℝ} (hr : 0 < r) (hQ : 0 < Q) (k : ℝ) :
    -(Q^(-((a:ℝ)/2))) * (-(1/2)*(r^2*Q)^((a:ℝ)/2-1)*k*(2*r*Q)) =
      r^(a-1)*k := by
  have h1 : (r^2)^((a:ℝ)/2) = r^a := by
    rw [← Real.rpow_natCast_mul hr.le,show (↑(2:ℕ):ℝ)*(a/2) = (a:ℝ) by push_cast; ring,
      Real.rpow_natCast]
  have h2 : r^a = r^(a-1)*r := by rw [← pow_succ,Nat.sub_add_cancel ha]
  rw [Real.rpow_sub_one (by positivity : r^2*Q ≠ 0),
    Real.mul_rpow (sq_nonneg _) hQ.le,h1,h2,Real.rpow_neg hQ.le]
  have h3 := Real.rpow_pos_of_pos hQ ((a:ℝ)/2)
  field_simp

theorem radialTail_deriv {a l : ℕ} (ha : 0 < a) (hl : 2 ≤ l)
    {r Q : ℝ} (hr : 0 < r) (hQ : 0 < Q) (hx : r^2*Q < 1) :
    HasDerivAt (fun s : ℝ => -(Q^(-((a:ℝ)/2))) *
      edgeTail l ((a:ℝ)/2) ((1-s^2*Q)^((l:ℝ)⁻¹)))
      (r^(a-1)*(1-r^2*Q)^(-(l:ℝ)⁻¹)) r := by
  have hd : HasDerivAt (fun s : ℝ => s^2*Q) (2*r*Q) r := by
    simpa using (((hasDerivAt_id' r).pow 2).mul_const Q)
  have hh := (edgeTail_deriv hl (x:=r^2*Q) ⟨by positivity,hx⟩ ((a:ℝ)/2)).comp r hd
  rw [← radialTail_factor ha hr hQ]
  exact hh.const_mul _
end P21481
