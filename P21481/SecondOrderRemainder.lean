import P21481.ModelRadial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
open Set
namespace P21481

theorem second_order_remainder {f g h : ℝ → ℝ} {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y)
    (hf : ∀ t > 0, HasDerivAt f (g t) t)
    (hg : ∀ t > 0, HasDerivAt g (h t) t) :
    ∃ t ∈ Icc (min x y) (max x y),
      f y - f x - g x*(y-x) = h t / 2 * (y-x)^2 := by
  by_cases he : x = y
  · subst y
    exact ⟨x,by simp,by ring⟩
  let F := fun t => f t + g t*(y-t)
  let G := fun t : ℝ => (y-t)^2
  have hp (t) (ht : t ∈ Icc (min x y) (max x y)) : 0 < t :=
    (lt_min hx hy).trans_le ht.1
  have hd (t) (ht : 0 < t) : HasDerivAt F (h t*(y-t)) t := by
    have hd' := (hf t ht).add ((hg t ht).mul ((hasDerivAt_id' t).const_sub y))
    convert hd' using 1
    ring
  have hd' (t : ℝ) : HasDerivAt G (-2*(y-t)) t := by
    convert ((hasDerivAt_id' t).const_sub y).pow 2 using 1
    norm_num
  have hl : min x y < max x y := by
    rcases lt_or_gt_of_ne he with h|h
    · exact lt_of_le_of_lt (min_le_left _ _) (h.trans_le (le_max_right _ _))
    · exact lt_of_le_of_lt (min_le_right _ _) (h.trans_le (le_max_left _ _))
  obtain ⟨t,ht,heq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope F (fun t => h t*(y-t)) hl
    (fun t ht => (hd t (hp t ht)).continuousAt.continuousWithinAt)
    (fun t ht => hd t (hp t (Ioo_subset_Icc_self ht))) G (fun t => -2*(y-t))
    (fun t _ => (hd' t).continuousAt.continuousWithinAt) (fun t _ => hd' t)
  refine ⟨t,Ioo_subset_Icc_self ht,?_⟩
  have hn : y-t ≠ 0 := sub_ne_zero.mpr (by
    intro h
    subst t
    rcases le_total x y with hh|hh
    · exact ht.2.ne (max_eq_right hh).symm
    · exact ht.1.ne (min_eq_right hh))
  apply mul_right_cancel₀ hn
  unfold F G at heq
  rcases le_total x y with hxy|hyx
  · rw [min_eq_left hxy,max_eq_right hxy] at heq
    linarith
  · rw [min_eq_right hyx,max_eq_left hyx] at heq
    linarith

end P21481
