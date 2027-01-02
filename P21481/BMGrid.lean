import P21481.BMRectangle
import P21481.BMSlice
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise
namespace P21481
variable {ι : Type*} [Fintype ι]

/-- Membership inside a bounding box is determined by a finite list of
coordinate comparisons. No assertion about boundaries being disjoint is needed. -/
def BMGrid (U : Set (ι → ℝ)) (T : Finset (ι × ℝ)) : Prop :=
  IsOpen U ∧ volume U ≠ ∞ ∧ ∃ l u : ι → ℝ, U ⊆ bmBox l u ∧
    ∀ x ∈ U, ∀ y ∈ bmBox l u,
      (∀ c ∈ T, (x c.1 < c.2 → y c.1 < c.2) ∧ (c.2 < x c.1 → c.2 < y c.1)) → y ∈ U

variable {U : Set (ι → ℝ)} {T : Finset (ι × ℝ)}

theorem bm_grid_below (h : BMGrid U T) (i : ι) (t : ℝ)
    {T' : Finset (ι × ℝ)} (ht : ∀ c ∈ T, c = (i,t) ∨ c ∈ T') :
    BMGrid (bmBelow U i t) T' := by
  classical
  obtain ⟨hu,hf,l,u,hs,he⟩ := h
  let v (j : ι) := if j = i then min (u j) t else u j
  have hm (x : ι → ℝ) : x ∈ bmBox l v ↔ x ∈ bmBox l u ∧ x i < t := by
    constructor
    · intro hx
      refine ⟨fun j => ⟨(hx j).1,(hx j).2.trans_le ?_⟩,?_⟩
      · simp only [v]
        split <;> simp
      exact (hx i).2.trans_le (show v i ≤ t by simp [v])
    rintro ⟨hx,ht⟩ j
    by_cases hji : j = i
    · subst j
      exact ⟨(hx i).1,by simpa [v] using And.intro (hx i).2 ht⟩
    simpa [v,hji] using hx j
  refine ⟨bm_below_open hu i t,measure_ne_top_of_subset inter_subset_left hf,
    l,v,fun x hx => (hm x).mpr ⟨hs hx.1,hx.2⟩,?_⟩
  intro x hx y hy hc
  obtain ⟨hy',hy''⟩ := (hm y).mp hy
  refine ⟨he x hx.1 y hy' ?_,hy''⟩
  intro c hct
  rcases ht c hct with rfl|h
  · exact ⟨fun _ => hy'',fun h => False.elim (lt_asymm (show x i < t from hx.2) h)⟩
  exact hc c h

theorem bm_grid_above (h : BMGrid U T) (i : ι) (t : ℝ)
    {T' : Finset (ι × ℝ)} (ht : ∀ c ∈ T, c = (i,t) ∨ c ∈ T') :
    BMGrid (bmAbove U i t) T' := by
  classical
  obtain ⟨hu,hf,l,u,hs,he⟩ := h
  let v (j : ι) := if j = i then max (l j) t else l j
  have hm (x : ι → ℝ) : x ∈ bmBox v u ↔ x ∈ bmBox l u ∧ t < x i := by
    constructor
    · intro hx
      refine ⟨fun j => ⟨lt_of_le_of_lt ?_ (hx j).1,(hx j).2⟩,?_⟩
      · simp only [v]
        split <;> simp
      exact lt_of_le_of_lt (show t ≤ v i by simp [v]) (hx i).1
    rintro ⟨hx,ht⟩ j
    by_cases hji : j = i
    · subst j
      exact ⟨by simpa [v] using And.intro (hx i).1 ht,(hx i).2⟩
    simpa [v,hji] using hx j
  refine ⟨bm_above_open hu i t,measure_ne_top_of_subset inter_subset_left hf,
    v,u,fun x hx => (hm x).mpr ⟨hs hx.1,hx.2⟩,?_⟩
  intro x hx y hy hc
  obtain ⟨hy',hy''⟩ := (hm y).mp hy
  refine ⟨he x hx.1 y hy' ?_,hy''⟩
  intro c hct
  rcases ht c hct with rfl|h
  · exact ⟨fun h => False.elim (lt_asymm (show t < x i from hx.2) h),fun _ => hy''⟩
  exact hc c h
end P21481
