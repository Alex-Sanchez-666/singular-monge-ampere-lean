import P21481.EdgeTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open Set
namespace P21481

theorem tail_chain_scalar {l : ℕ} (hl : 2 ≤ l) {u : ℝ} (hu : 0 < u) (b : ℝ) :
    let t := u^((l:ℝ)⁻¹)
    (t^(l-2)*((l:ℝ)/2*(1-t^l)^(b-1))) *
      ((-1)*(l:ℝ)⁻¹*u^((l:ℝ)⁻¹-1)) = -(1/2)*(1-u)^(b-1)*u^(-(l:ℝ)⁻¹) := by
  intro t
  have hl' : (l:ℝ) ≠ 0 := by positivity
  have ht : 0 < t := Real.rpow_pos_of_pos hu _
  have ht' : t^l = u := Real.rpow_inv_natCast_pow hu.le (by omega)
  have he : t^(l-2)*t^2 = u := by rw [← pow_add,Nat.sub_add_cancel hl,ht']
  rw [ht',Real.rpow_sub_one hu.ne',Real.rpow_neg hu.le]
  change (t^(l-2)*((l:ℝ)/2*(1-u)^(b-1))) * (-1*(l:ℝ)⁻¹*(t/u)) =
    -(1/2)*(1-u)^(b-1)*t⁻¹
  rw [show t/u = (t:ℝ)*u⁻¹ by rw [div_eq_mul_inv]]
  calc
    _ = -(1/2)*(1-u)^(b-1)*t⁻¹*(t^(l-2)*t^2)*u⁻¹ := by
      field_simp
    _ = _ := by rw [he,mul_inv_cancel_right₀ hu.ne']

theorem edgeTail_deriv {l : ℕ} (hl : 2 ≤ l) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (b : ℝ) :
    HasDerivAt (fun y : ℝ => edgeTail l b ((1-y)^((l:ℝ)⁻¹)))
      (-(1/2)*x^(b-1)*(1-x)^(-(l:ℝ)⁻¹)) x := by
  have hu := sub_pos.mpr hx.2
  have ht : (1-x)^((l:ℝ)⁻¹) ∈ Ioo (-1:ℝ) 1 :=
    ⟨(by norm_num : (-1:ℝ) < 0).trans (Real.rpow_pos_of_pos hu _),
      Real.rpow_lt_one hu.le (sub_lt_self _ hx.1) (by positivity)⟩
  have hd := (((hasDerivAt_id' x).const_sub 1).rpow_const
    (p:=(l:ℝ)⁻¹) (.inl hu.ne'))
  have h := ((edgeTail_data hl b).2 _ ht).comp x hd
  simpa only [Function.comp_def,tail_chain_scalar hl hu b,sub_sub_cancel] using h
end P21481
