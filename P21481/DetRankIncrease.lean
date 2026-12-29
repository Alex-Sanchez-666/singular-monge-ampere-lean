import P21481.RankDet
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {A B : E →ₗ[ℝ] E}

theorem det_rank_increase (ha : ∀ v, v ≠ 0 → 0 < ⟪A v,v⟫)
    (f : E →ₗ[ℝ] ℝ) (x : E) (hp : ∀ v, 0 ≤ ⟪f.smulRight x v,v⟫) :
    |A.det| ≤ |(A + f.smulRight x).det| := by
  have hi : Function.Injective A := by
    intro v w h
    by_contra hne
    have hh := ha (v-w) (sub_ne_zero.mpr hne)
    rw [map_sub,h,sub_self,inner_zero_left] at hh
    exact lt_irrefl _ hh
  obtain ⟨y,rfl⟩ := LinearMap.injective_iff_surjective.mp hi x
  have hn : 0 ≤ f y := by
    by_cases h : y = 0
    · simp [h]
    have hh := hp y
    rw [LinearMap.smulRight_apply,real_inner_smul_left] at hh
    exact nonneg_of_mul_nonneg_left hh (ha y h)
  have he : A + f.smulRight (A y) = A.comp (LinearMap.id + f.smulRight y) := by
    ext v
    simp
  rw [he,LinearMap.det_comp,det_rank_update,abs_mul]
  exact le_mul_of_one_le_right (abs_nonneg _) ((le_add_of_nonneg_right hn).trans (le_abs_self _))

theorem det_rank_sum_increase {ι : Type*} (s : Finset ι)
    (ha : ∀ v, v ≠ 0 → 0 < ⟪A v,v⟫)
    (f : ι → E →ₗ[ℝ] ℝ) (x : ι → E)
    (hp : ∀ i v, 0 ≤ ⟪(f i).smulRight (x i) v,v⟫) :
    |A.det| ≤ |(A + ∑ i ∈ s, (f i).smulRight (x i)).det| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,add_comm ((f i).smulRight (x i)),← add_assoc]
    apply ih.trans
    apply det_rank_increase _ _ _ (hp i)
    intro v hv
    rw [LinearMap.add_apply,inner_add_left,LinearMap.sum_apply,sum_inner]
    exact add_pos_of_pos_of_nonneg (ha v hv) (Finset.sum_nonneg fun j _ => hp j v)
end P21481
