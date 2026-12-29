import P21481.TiltedValue
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem interpolate_support {D : Set E} {u : E → ℝ} {a z y : E} {v m C : ℝ}
    (ha : a ∈ sectionAt D u 1) (hv : 2 < v) (hvm : v < m)
    (hy : y ∈ sectionAt D u m)
    (h : ∀ w ∈ sectionAt D u v, ⟪w-a,z⟫ ≤ C) :
    (v-1)*⟪y-a,z⟫ ≤ (m-1)*C := by
  have hm : 0 < m-1 := by linarith
  let t := (v-1)/(m-1)
  have ht : 0 < t := div_pos (by linarith) hm
  have hu : t ≤ 1 := (div_le_one hm).mpr (by linarith)
  have he : t*(m-1) = v-1 := div_mul_cancel₀ _ hm.ne'
  have hi : a + t • (y-a) ∈ sectionAt D u v := by
    intro x hx
    rw [inner_add_left,real_inner_smul_left,inner_sub_left]
    linarith [mul_le_mul_of_nonneg_left (hy x hx) ht.le,
      mul_le_mul_of_nonneg_left (ha x hx) (sub_nonneg.mpr hu)]
  have hh := h _ hi
  rw [add_sub_cancel_left,real_inner_smul_left] at hh
  unfold t at hh
  rw [div_mul_eq_mul_div,div_le_iff₀ hm] at hh
  linarith

theorem shear_scalar {η l b C q v m V H P : ℝ} (he : 0 < η) (he' : η ≤ 1/2)
    (hl : 0 < l) (hl' : l < 1) (hb : 1 ≤ b) (hsmall : η*C ≤ 1)
    (hv : 2 < v) (hq : 0 ≤ q) (hcap : 4*b*q ≤ v) (hm : 0 ≤ m) (hV : 0 ≤ V)
    (hP : P ≤ V-1+m) (hlo : m ≤ v → H ≤ C*q)
    (hhi : v < m → (v-1)*H ≤ (m-1)*(C*q)) :
    1+η*(P+(1-l)*H)-m ≤ V/2+1+q := by
  have hbase : η*P ≤ V/2 + m/2 := by
    nlinarith [mul_le_mul_of_nonneg_left hP he.le]
  have haux : η*(1-l)*H ≤ q + m/2 := by
    by_cases hh : H ≤ 0
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos
        (show 0 ≤ η*(1-l) by exact mul_nonneg he.le (by linarith)) hh]
    have hH : 0 < H := lt_of_not_ge hh
    have hd : η*(1-l)*H ≤ η*H := by nlinarith [mul_pos (mul_pos he hl) hH]
    rcases le_or_gt m v with h|h
    · nlinarith [mul_le_mul_of_nonneg_left (hlo h) he.le,
        mul_le_mul_of_nonneg_right hsmall hq]
    have hq' : q ≤ (v-1)/2 := by nlinarith
    have ht := mul_le_mul_of_nonneg_left (hhi h) he.le
    have h1 := mul_le_mul_of_nonneg_right hsmall (mul_nonneg (by linarith : 0 ≤ m-1) hq)
    have h2 := mul_le_mul_of_nonneg_left hq' hm
    have h3 : η*H ≤ m/2 := by
      apply le_of_mul_le_mul_left _ (show 0 < v-1 by linarith)
      linarith
    linarith
  linarith
end P21481
