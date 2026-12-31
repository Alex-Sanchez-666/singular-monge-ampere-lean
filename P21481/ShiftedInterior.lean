import P21481.ProjectedConjugate
import P21481.Dyadic
import P21481.Contract
import P21481.SectionRankTail
import P21481.GapMassBound
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem shifted_interior {K : Set E} (hc : Convex ℝ K) (hz : (0:E) ∈ K)
    {z : E} (h : z ∈ K) {y : E} (hy : y ∈ interior K) :
    let x := (1/2:ℝ) • (y + (1/2:ℝ) • z)
    x ∈ interior K ∧ x + (1/4:ℝ) • z ∈ interior K ∧ x - (1/4:ℝ) • z ∈ interior K := by
  intro x
  have hh (p : E) (hp : p ∈ K) : (1/2:ℝ) • y + (1/2:ℝ) • p ∈ interior K :=
    hc.combo_interior_closure_mem_interior hy (subset_closure hp) (by norm_num)
      (by norm_num) (by norm_num)
  have hm : (1/2:ℝ) • z ∈ K := by
    simpa using hc h hz (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  refine ⟨?_,?_,?_⟩
  · simpa [x,smul_add] using hh _ hm
  · convert hh _ h using 1
    unfold x
    module
  · convert hh _ hz using 1
    unfold x
    module

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem shifted_slope_slab {K : Set E} {f : E → ℝ} {v : ℝ}
    (hb : ∀ x ∈ K, 0 ≤ f x ∧ f x ≤ v) {z x p : E} (hx : x ∈ K)
    (hp : p ∈ slopes K f x) (h₁ : x + (1/4:ℝ) • z ∈ K) (h₂ : x - (1/4:ℝ) • z ∈ K) :
    |⟪z,p⟫| ≤ 4*v := by
  have ha := (hp _ h₁).trans (hb _ h₁).2
  have hc := (hp _ h₂).trans (hb _ h₂).2
  rw [add_sub_cancel_left,real_inner_smul_right,real_inner_comm z p] at ha
  rw [show x - (1/4:ℝ) • z - x = -((1/4:ℝ) • z) by abel,inner_neg_right,
    real_inner_smul_right,real_inner_comm z p] at hc
  exact abs_le.mpr ⟨by linarith [(hb x hx).1],by linarith [(hb x hx).1]⟩

end P21481
