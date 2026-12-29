import P21481.ContourInverse
import P21481.TangentImages
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {X : Set E} {u : E → ℝ} {a b : ℝ}

variable {p n : E}

open Classical in
noncomputable def contourMap (X : Set E) (u : E → ℝ) (p n y : E) : E :=
  if y = gradient u 0 then 0 else
    tangentRank (outerNormals X (gradient u 0)) p n (gradient (dualBall u) y)

theorem contourMap_median (X : Set E) (u : E → ℝ) (p n : E) :
    contourMap X u p n (gradient u 0) = 0 := by simp [contourMap]

theorem contourMap_comp (h : RangeTopology u X) (hm : gradient u 0 ∈ frontier X)
    (ha : CollapseAxis (outerNormals X (gradient u 0)) p n) :
    EqOn (contourMap X u p n ∘ gradient u)
      (tangentRank (outerNormals X (gradient u 0)) p n) (ball (0:E) 1) := by
  intro x hx
  have hf : gradient u x = gradient u 0 ↔ x ∈ outerNormals X (gradient u 0) := by
    have hh := Set.ext_iff.mp h.2.2.1 x
    simpa only [mem_ofPred_eq,mem_inter_iff,and_iff_right hx] using hh
  rw [Function.comp_apply,contourMap]
  split_ifs with he
  · exact ((ha.rank_zero x).mpr (hf.mp he)).symm
  rw [((quantile_inverse_on (h.2.2.2.2 hm).1).1 x ⟨hx,mt hf.mpr he⟩).2]

theorem contourMap_injective (h : RangeTopology u X) (hm : gradient u 0 ∈ frontier X)
    (ha : CollapseAxis (outerNormals X (gradient u 0)) p n) :
    InjOn (contourMap X u p n) (gradient u '' ball (0:E) 1) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
  have ht := contourMap_comp h hm ha
  have he' := (ht hx).symm.trans (he.trans (ht hy))
  by_cases hi : x ∈ outerNormals X (gradient u 0)
  · have hj := (ha.rank_zero y).mp (he'.symm.trans ((ha.rank_zero x).mpr hi))
    have h1 : x ∈ ball (0:E) 1 ∩ outerNormals X (gradient u 0) := ⟨hx,hi⟩
    have h2 : y ∈ ball (0:E) 1 ∩ outerNormals X (gradient u 0) := ⟨hy,hj⟩
    rw [← h.2.2.1] at h1 h2
    exact h1.2.trans h2.2.symm
  have hj : y ∉ outerNormals X (gradient u 0) := fun hh =>
    hi ((ha.rank_zero x).mp (he'.trans ((ha.rank_zero y).mpr hh)))
  exact congrArg (gradient u) (ha.rank_injective hi hj he')
end P21481
