import P21481.BMGrid
import P21481.BMProduct
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise
namespace P21481
variable {ι : Type*} [Fintype ι]

variable {U V S : Set (ι → ℝ)}

theorem bm_grid_box (h : BMGrid U ∅) (hu : U.Nonempty) :
    ∃ l u, U = bmBox l u ∧ ∀ i, l i < u i := by
  obtain ⟨_,_,l,u,hs,he⟩ := h
  obtain ⟨x,hx⟩ := hu
  refine ⟨l,u,Subset.antisymm hs (fun y hy => he x hx y hy (by simp)),?_⟩
  exact fun i => ((hs hx) i).1.trans ((hs hx) i).2

theorem bm_grid_base (hU : BMGrid U ∅) (hV : BMGrid V ∅) (hf : volume S ≠ ∞)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (H : ∀ x ∈ U, ∀ y ∈ V, a • x + b • y ∈ S) :
    min (volume.real U) (volume.real V) ≤ volume.real S := by
  rcases U.eq_empty_or_nonempty with rfl|hu
  · exact (min_le_left _ _).trans (by simp [measureReal_nonneg])
  rcases V.eq_empty_or_nonempty with rfl|hv
  · exact (min_le_right _ _).trans (by simp [measureReal_nonneg])
  obtain ⟨l,u,rfl,hl⟩ := bm_grid_box hU hu
  obtain ⟨p,q,rfl,hp⟩ := bm_grid_box hV hv
  have hpos (i : ι) : (a • l + b • p) i < (a • u + b • q) i := by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rcases ha.eq_or_lt with h|h
    · rw [← h,zero_mul,zero_mul,zero_add,zero_add]
      exact mul_lt_mul_of_pos_left (hp i) (by linarith)
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hl i) h)
      (mul_le_mul_of_nonneg_left (hp i).le hb)
  apply le_trans _ (measureReal_mono (bm_mix_box hl hp H) hf)
  rw [bm_box_mass hl,bm_box_mass hp,bm_box_mass hpos]
  apply (bm_product_min ha hb hab (fun i => u i - l i) (fun i => q i - p i)
    (fun i => sub_nonneg.mpr (hl i).le) (fun i => sub_nonneg.mpr (hp i).le)).trans
  apply le_of_eq
  apply Finset.prod_congr rfl
  intro i _
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring
end P21481
