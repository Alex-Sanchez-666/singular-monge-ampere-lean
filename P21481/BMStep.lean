import P21481.BMMatch
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise
namespace P21481
variable {ι : Type*} [Fintype ι]

def BMEstimate (U V : Set (ι → ℝ)) : Prop :=
  ∀ S : Set (ι → ℝ), IsOpen S → volume S ≠ ∞ →
    ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b=1 →
    (∀ x ∈ U, ∀ y ∈ V, a • x + b • y ∈ S) →
    min (volume.real U) (volume.real V) ≤ volume.real S

variable {U V : Set (ι → ℝ)} {T R : Finset (ι × ℝ)}

theorem bm_swap (h : BMEstimate U V) : BMEstimate V U := by
  intro S hs hf a b ha hb hab H
  rw [min_comm]
  exact h S hs hf b a hb ha (by linarith) fun x hx y hy => by
    rw [add_comm]
    exact H y hy x hx

theorem bm_combine (r t a b x y : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a+b=1) (hx : x < r) (hy : y < t) :
    a*x+b*y < a*r+b*t := by
  rcases ha.eq_or_lt with h|h
  · rw [← h,zero_mul,zero_mul,zero_add,zero_add]
    exact mul_lt_mul_of_pos_left hy (by linarith)
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx h) (mul_le_mul_of_nonneg_left hy.le hb)

theorem bm_grid_step [DecidableEq (ι × ℝ)] (i : ι) (r : ℝ)
    (hU : BMGrid U (insert (i,r) T)) (hV : BMGrid V R)
    (ih : ∀ A B, BMGrid A T → BMGrid B R → BMEstimate A B) : BMEstimate U V := by
  obtain ⟨t,ht⟩ := bm_match_cut hU.1 hU.2.1 hV i r
  have hl := ih _ _ (bm_grid_below hU i r fun _ h => Finset.mem_insert.mp h)
    (bm_grid_below hV i t fun _ h => Or.inr h)
  have hu := ih _ _ (bm_grid_above hU i r fun _ h => Finset.mem_insert.mp h)
    (bm_grid_above hV i t fun _ h => Or.inr h)
  intro S hs hf a b ha hb hab H
  rw [← bm_split_mass hs hf i (a*r+b*t)]
  apply ht.trans
  apply add_le_add
  · refine hl _ (bm_below_open hs i _) (measure_ne_top_of_subset inter_subset_left hf)
      a b ha hb hab ?_
    intro x hx y hy
    exact ⟨H x hx.1 y hy.1,bm_combine r t a b (x i) (y i) ha hb hab hx.2 hy.2⟩
  refine hu _ (bm_above_open hs i _) (measure_ne_top_of_subset inter_subset_left hf)
    a b ha hb hab ?_
  intro x hx y hy
  exact ⟨H x hx.1 y hy.1,bm_combine (x i) (y i) a b r t ha hb hab hx.2 hy.2⟩
end P21481
