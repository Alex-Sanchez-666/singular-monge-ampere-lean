import Mathlib.Analysis.Normed.Module.Convex
import P21481.CompactJoin
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.InnerProductSpace.Basic

open Set Metric
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Each finite family of convex compact patches can be enclosed
in a compact convex subset of the same convex ambient set. -/
theorem compact_patch_hull {ι : Type*} {A : Set E} (hA : Convex ℝ A)
    (K : ι → Set E) (hk : ∀ i, IsCompact (K i)) (hc : ∀ i, Convex ℝ (K i))
    (hs : ∀ i, K i ⊆ A) (t : Finset ι) :
    ∃ B : Set E, IsCompact B ∧ Convex ℝ B ∧ B ⊆ A ∧ ∀ i ∈ t, K i ⊆ B := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨∅,isCompact_empty,convex_empty,empty_subset _,by simp⟩
  | @insert i t _ ih =>
    obtain ⟨B,hb,hbc,hba,hbt⟩ := ih
    have hcomp : IsCompact (convexHull ℝ (K i ∪ B)) := by
      rcases (K i).eq_empty_or_nonempty with h|h
      · rw [h,empty_union,hbc.convexHull_eq]
        exact hb
      rcases B.eq_empty_or_nonempty with h'|h'
      · rw [h',union_empty,(hc i).convexHull_eq]
        exact hk i
      rw [(hc i).convexHull_union hbc h h']
      exact compact_join (hk i) hb
    refine ⟨_,hcomp, convex_convexHull ℝ _,convexHull_min (union_subset (hs i) hba) hA,?_⟩
    intro j hj x hx
    apply subset_convexHull ℝ _
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact Or.inl hx
    · exact Or.inr (hbt j hj hx)

/-- A compact part of Z away from an extreme point admits a compact
convex enclosure that still avoids the point. -/
theorem compact_away_extreme {Z : Set E} (hk : IsCompact Z) (hc : Convex ℝ Z)
    (h0 : (0:E) ∈ Z.extremePoints ℝ) {R : ℝ} (hr : 0 < R) :
    ∃ B : Set E, IsCompact B ∧ Convex ℝ B ∧ (0:E) ∉ B ∧ Z ∩ sphere 0 R ⊆ B := by
  let F := Z ∩ sphere (0:E) R
  have hf : IsCompact F := hk.inter_right isClosed_sphere
  let K := fun x : F => Z ∩ closedBall (x:E) (R/2)
  have hs (x : F) : K x ⊆ Z \ {0} := by
    rintro y ⟨hy,hy'⟩
    refine ⟨hy,?_⟩
    rintro (rfl : y = 0)
    have h : dist (0:E) x = R := (dist_comm _ _).trans (mem_sphere.mp x.property.2)
    exact (half_lt_self hr).not_ge (h.symm.trans_le (mem_closedBall.mp hy'))
  obtain ⟨t,ht⟩ := hf.elim_finite_subcover (fun x : F => ball (x:E) (R/2))
    (fun _ => isOpen_ball) (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,mem_ball_self (half_pos hr)⟩)
  obtain ⟨B,hb,hbc,hba,hbt⟩ := compact_patch_hull
    (hc.mem_extremePoints_iff_convex_sdiff.mp h0).2 K
    (fun _ => hk.inter_right isClosed_closedBall)
    (fun _ => hc.inter (convex_closedBall _ _)) hs t
  refine ⟨B,hb,hbc,fun h => (hba h).2 rfl,?_⟩
  intro y hy
  obtain ⟨i,hi,hiy⟩ := mem_iUnion₂.mp (ht hy)
  exact hbt i hi ⟨hy.1,ball_subset_closedBall hiy⟩
end P21481
