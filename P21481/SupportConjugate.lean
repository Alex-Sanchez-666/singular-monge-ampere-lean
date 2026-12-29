import P21481.Conjugate
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X : Set E} {H : E → ℝ} {F : E → E}

noncomputable def supportConjugate (X : Set E) (H : E → ℝ) (x : E) : ℝ :=
  ⨆ y : ↥(insert (0:E) X : Set E), ⟪(y:E),x⟫ - H y

variable (hB : Bornology.IsBounded X) (h0 : H 0 = 0) (hn : ∀ y ∈ X, 0 ≤ H y)
include hB h0 hn

theorem support_conjugate_bdd (x : E) :
    BddAbove (range fun y : ↥(insert (0:E) X : Set E) => ⟪(y:E),x⟫ - H y) := by
  obtain ⟨M,hM,hm⟩ := hB.exists_pos_norm_le
  refine ⟨M*‖x‖,?_⟩
  rintro _ ⟨⟨y,hy⟩,rfl⟩
  change ⟪y,x⟫ - H y ≤ M*‖x‖
  rcases hy with rfl|hy
  · simp [h0]; positivity
  exact (sub_le_self _ (hn y hy)).trans
    ((real_inner_le_norm y x).trans (mul_le_mul_of_nonneg_right (hm y hy) (norm_nonneg _)))

theorem support_conjugate_lower (x : E) {y : E} (hy : y ∈ insert (0:E) X) :
    ⟪y,x⟫ - H y ≤ supportConjugate X H x :=
  le_ciSup (support_conjugate_bdd hB h0 hn x) ⟨y,hy⟩

theorem support_conjugate_convex :
    ConvexOn ℝ (ball (0:E) 1) (supportConjugate X H) := by
  let : Nonempty ↥(insert (0:E) X : Set E) := ⟨⟨0,by simp⟩⟩
  refine ⟨convex_ball _ _,?_⟩
  intro x _ z _ a b ha hb hab
  apply ciSup_le
  intro y
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,smul_eq_mul,smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left (support_conjugate_lower hB h0 hn x y.property) ha,
    mul_le_mul_of_nonneg_left (support_conjugate_lower hB h0 hn z y.property) hb,
    congrArg (fun t : ℝ => t * H y) hab]

theorem support_conjugate_origin :
    supportConjugate X H 0 = 0 ∧ (0:E) ∈ slopes (ball 0 1) (supportConjugate X H) 0 := by
  let : Nonempty ↥(insert (0:E) X : Set E) := ⟨⟨0,by simp⟩⟩
  have h (x : E) : 0 ≤ supportConjugate X H x := by
    simpa [h0] using support_conjugate_lower hB h0 hn x (mem_insert (0:E) X)
  have he : supportConjugate X H 0 = 0 := by
    apply le_antisymm _ (h 0)
    apply ciSup_le
    rintro ⟨y,hy⟩
    change ⟪y,(0:E)⟫ - H y ≤ 0
    rcases hy with rfl|hy
    · simp [h0]
    simpa using hn y hy
  refine ⟨he,?_⟩
  intro x _
  simpa [he] using h x

theorem support_conjugate_pair {y x : E} (hy : y ∈ X)
    (hs : x ∈ slopes (insert 0 X) H y) :
    supportConjugate X H x = ⟪y,x⟫ - H y ∧
      y ∈ slopes (ball 0 1) (supportConjugate X H) x := by
  let : Nonempty ↥(insert (0:E) X : Set E) := ⟨⟨0,by simp⟩⟩
  have he : supportConjugate X H x = ⟪y,x⟫ - H y := by
    refine le_antisymm ?_ (support_conjugate_lower hB h0 hn x (mem_insert_of_mem _ hy))
    apply ciSup_le
    intro z
    have hh := hs z z.property
    rw [real_inner_comm _ x,inner_sub_left] at hh
    linarith
  refine ⟨he,?_⟩
  intro z _
  rw [he,inner_sub_right]
  linarith [support_conjugate_lower hB h0 hn z (mem_insert_of_mem (0:E) hy)]
end P21481
