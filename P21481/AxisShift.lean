import P21481.ConeDistance
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {N X : Set E} {x y m n p : E} {r : ℝ}

noncomputable def axisWeight (N : Set E) (p x : E) : ℝ :=
  (max 0 ⟪p,x⟫)^2 / infDist x N

noncomputable def axisShift (N : Set E) (p n x : E) : E :=
  x + axisWeight N p x • n

theorem CollapseAxis.weight_mono (h : CollapseAxis N p n)
    (hr : 0 ≤ r) (hx : x + r • n ∉ N) :
    axisWeight N p x ≤ axisWeight N p (x + r • n) := by
  have hp := h.pole_pos
  have hi : ⟪p,x⟫ ≤ ⟪p,x+r • n⟫ := by
    rw [inner_add_right,real_inner_smul_right]
    exact le_add_of_nonneg_right (mul_nonneg hr hp.le)
  exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (le_max_left _ _)
    (max_le_max le_rfl hi) _) (h.dist_pos hx) (h.dist_shift hr x)

theorem CollapseAxis.shift_scale (h : CollapseAxis N p n) (hr : 0 < r) (x : E) :
    axisShift N p n (r • x) = r • axisShift N p n x := by
  have hw : axisWeight N p (r • x) = r * axisWeight N p x := by
    have ht : max 0 (r*⟪p,x⟫) = r * max 0 ⟪p,x⟫ := by
      rw [mul_max_of_nonneg _ _ hr.le,mul_zero]
    rw [axisWeight,axisWeight,real_inner_smul_right,ht,h.dist_scale hr,mul_pow]
    rw [div_eq_mul_inv,mul_inv_rev,div_eq_mul_inv]
    field_simp
  rw [axisShift,hw,axisShift,smul_add,smul_smul]

theorem CollapseAxis.shift_injective (h : CollapseAxis N p n) :
    InjOn (axisShift N p n) Nᶜ := by
  have aux {v w : E} (hv : v ∉ N)
      (he : axisShift N p n v = axisShift N p n w)
      (hw : axisWeight N p v ≤ axisWeight N p w) : v = w := by
    have ht : v = w + (axisWeight N p w - axisWeight N p v) • n := by
      rw [sub_smul,← add_sub_assoc,← show v+axisWeight N p v • n =
        w+axisWeight N p w • n from he,add_sub_cancel_right]
    have hle := h.weight_mono (sub_nonneg.mpr hw) (x:=w) (by rwa [← ht])
    rw [← ht] at hle
    rwa [le_antisymm hle hw,sub_self,zero_smul,add_zero] at ht
  intro v hv w hw he
  rcases le_total (axisWeight N p v) (axisWeight N p w) with hl|hl
  · exact aux hv he hl
  exact (aux hw he.symm hl).symm
end P21481
