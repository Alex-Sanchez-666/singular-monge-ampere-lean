import P21481.ConeDirection
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {N X : Set E} {x y m n p : E} {r : ℝ}

theorem CollapseAxis.out_scale (h : CollapseAxis N p n) (hx : x ∉ N) (hr : 0 < r) :
    r • x ∉ N := by
  intro hi
  have hh := h.scale (inv_nonneg.mpr hr.le) hi
  rw [inv_smul_smul₀ hr.ne'] at hh
  exact hx hh

theorem CollapseAxis.direction_equal (h : CollapseAxis N p n) (hx : x ∉ N) (hy : y ∉ N)
    (hn : ‖x‖ = ‖y‖) (he : coneDirection N p n x = coneDirection N p n y) : x = y := by
  rw [h.direction_out hx,h.direction_out hy] at he
  let t := ‖axisShift N p n x‖ / ‖axisShift N p n y‖
  have ht : 0 < t := div_pos (norm_pos_iff.mpr (h.shift_ne hx)) (norm_pos_iff.mpr (h.shift_ne hy))
  have hh : x = t • y := by
    apply h.shift_injective hx (h.out_scale hy ht)
    rw [h.shift_scale ht]
    exact polarUnit_same he
  have hny : y ≠ 0 := fun he => hy (he.symm ▸ h.zero)
  have heq : t = 1 := by
    rw [hh,norm_smul,Real.norm_of_nonneg ht.le] at hn
    exact (mul_right_cancel₀ (norm_ne_zero_iff.mpr hny)) (hn.trans (one_mul _).symm)
  rwa [heq,one_smul] at hh

theorem CollapseAxis.direction_onto (h : CollapseAxis N p n) (hy : ‖y‖ = 1)
    (hr : 0 < r) : ∃ x, ‖x‖ = r ∧ coneDirection N p n x = y := by
  by_cases he : y = n
  · subst y
    have hn : ‖r • n‖ = r := by rw [norm_smul,Real.norm_of_nonneg hr.le,h.unit,mul_one]
    exact ⟨_,hn,(h.direction_fiber (norm_ne_zero_iff.mp (hn.trans_ne hr.ne'))).mpr
      (h.scale hr.le h.axis)⟩
  have hne (t : ℝ) (ht : 0 ≤ t) : y ≠ t • n := by
    intro ht'
    rw [ht',norm_smul,Real.norm_of_nonneg ht,h.unit,mul_one] at hy
    exact he (by rwa [hy,one_smul] at ht')
  obtain ⟨z,hz,hz'⟩ := h.shift_onto hne
  have hn : z ≠ 0 := fun he => hz (he.symm ▸ h.zero)
  have ht : 0 < r/‖z‖ := by positivity
  refine ⟨(r/‖z‖) • z,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg ht.le,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hn)]
  rw [h.direction_out (h.out_scale hz ht),h.shift_scale ht,hz',polarUnit_scale ht,
    polarUnit,hy,inv_one,one_smul]

theorem sphere_collapse [FiniteDimensional ℝ E] (ho : IsOpen X) (hc : Convex ℝ X)
    (hm : m ∈ frontier X) :
    let N := outerNormals X m
    let S := sphere (0:E) 1
    ∃ (e : E) (J : E → E), ‖e‖ = 1 ∧ ContinuousOn J S ∧ J '' S = S ∧
      (∀ x ∈ S, J x = -e ↔ x ∈ N) ∧ InjOn J (S \ N) := by
  intro N S
  obtain ⟨p,n,h⟩ := normal_collapse_axis ho hc hm
  have hn (x : E) (hx : x ∈ S) : x ≠ 0 :=
    norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hx).trans_ne one_ne_zero)
  refine ⟨-n,coneDirection N p n,by rw [norm_neg,h.unit],
    fun x hx => (h.direction_continuous (hn x hx)).continuousWithinAt,?_,?_,?_⟩
  · ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact mem_sphere_zero_iff_norm.mpr (polarUnit_norm (h.lift_ne (hn x hx)))
    intro hy
    obtain ⟨x,hx,he⟩ := h.direction_onto (mem_sphere_zero_iff_norm.mp hy) one_pos
    exact ⟨x,mem_sphere_zero_iff_norm.mpr hx,he⟩
  · intro x hx
    rw [neg_neg]
    exact h.direction_fiber (hn x hx)
  intro x hx y hy he
  exact h.direction_equal hx.2 hy.2 ((mem_sphere_zero_iff_norm.mp hx.1).trans
    (mem_sphere_zero_iff_norm.mp hy.1).symm) he
end P21481
