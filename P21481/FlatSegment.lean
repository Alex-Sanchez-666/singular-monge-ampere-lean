import P21481.RangeTopology
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {X : Set E} {u : E → ℝ} {a b : ℝ}

variable {m y z : E} {r s a : ℝ}

theorem flat_segment (K : Submodule ℝ E) (ho : IsOpen X) (hc : Convex ℝ X)
    (hm : m ∈ closure X) (hy : y ∈ X) (hr : 0 < r) (hd : r < ‖y-m‖)
    (hp : a * ‖K.orthogonalProjectionOnto (y-m)‖ ≤ s * ‖y-m‖) :
    ∃ v ∈ X, ‖v-m‖ = r ∧ a * ‖K.orthogonalProjectionOnto (v-m)‖ ≤ s*r := by
  let t := r / ‖y-m‖
  have h := hr.trans hd
  have ht : 0 < t := div_pos hr h
  have ht' : t < 1 := (div_lt_one h).mpr hd
  have he : t * ‖y-m‖ = r := div_mul_cancel₀ _ h.ne'
  let v := (1-t) • m + t • y
  have hv : v ∈ X := interior_subset (hc.openSegment_closure_interior_subset_interior hm
    (show y ∈ interior X by rwa [ho.interior_eq]) ⟨1-t,t,sub_pos.mpr ht',ht,by ring,rfl⟩)
  have hv' : v-m = t • (y-m) := by unfold v; module
  refine ⟨v,hv,?_,?_⟩
  · rw [hv',norm_smul,Real.norm_of_nonneg ht.le,he]
  rw [hv',map_smul,norm_smul,Real.norm_of_nonneg ht.le,← he]
  nlinarith [mul_le_mul_of_nonneg_left hp ht.le]
end P21481
