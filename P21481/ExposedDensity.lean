import P21481.ExposedTest

open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Every closed set containing the exposed points contains every extreme point. -/
theorem extreme_of_exposed_closed {Z F : Set E} (hk : IsCompact Z)
    (hc : Convex ℝ Z) (hf : IsClosed F)
    (he : ∀ z ∈ Z, ∀ p, ExposesAt Z z p → z ∈ F) :
    Z.extremePoints ℝ ⊆ F := by
  intro a ha
  by_contra h
  let A := Z ∩ F
  have hA : IsCompact A := hk.inter_right hf
  let r := fun x : A => dist a (x:E) / 2
  have hr (x : A) : 0 < dist a (x:E) :=
    dist_pos.mpr (fun heq => h (heq.symm ▸ x.property.2))
  let K := fun x : A => Z ∩ closedBall (x:E) (r x)
  have hs (x : A) : K x ⊆ Z \ {a} := by
    rintro y ⟨hy,hy'⟩
    refine ⟨hy,?_⟩
    rintro (rfl : y = a)
    exact (half_lt_self (hr x)).not_ge (mem_closedBall.mp hy')
  obtain ⟨t,ht⟩ := hA.elim_finite_subcover (fun x : A => ball (x:E) (r x))
    (fun _ => isOpen_ball) (fun y hy =>
      mem_iUnion.mpr ⟨⟨y,hy⟩,mem_ball_self (half_pos (hr ⟨y,hy⟩))⟩)
  obtain ⟨B,hb,hbc,hba,hbt⟩ := compact_patch_hull
    (hc.mem_extremePoints_iff_convex_sdiff.mp ha).2 K
    (fun _ => hk.inter_right isClosed_closedBall)
    (fun _ => hc.inter (convex_closedBall _ _)) hs t
  have hna : a ∉ B := fun h' => (hba h').2 rfl
  obtain ⟨f,b,hf',hb'⟩ := geometric_hahn_banach_closed_point hbc hb.isClosed hna
  let v := (InnerProductSpace.toDual ℝ E).symm f
  have hle : ∀ x ∈ Z, ⟪v,x⟫ ≤ b := by
    apply bound_of_exposed hk
    intro x hx p hp
    obtain ⟨i,hi,hix⟩ := mem_iUnion₂.mp (ht ⟨hx,he x hx p hp⟩)
    unfold v
    rw [InnerProductSpace.toDual_symm_apply]
    exact (hf' x (hbt i hi ⟨hx,ball_subset_closedBall hix⟩)).le
  have hh := hle a ha.1
  unfold v at hh
  rw [InnerProductSpace.toDual_symm_apply] at hh
  exact hb'.not_ge hh
end P21481
