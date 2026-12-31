import P21481.CutMass
import P21481.EntireDual
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def sectionDepth (D : Set E) (f : E → ℝ) (v : ℝ) :=
  D.indicator (fun x => v - f x)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem depth_bounds {D : Set E} {f : E → ℝ} {v : ℝ} (hv : 0 ≤ v)
    (hf : ∀ x ∈ D, 0 ≤ f x ∧ f x ≤ v) (x : E) :
    0 ≤ sectionDepth D f v x ∧ sectionDepth D f v x ≤ v := by
  by_cases hx : x ∈ D
  · rw [sectionDepth,indicator_of_mem hx]
    exact ⟨sub_nonneg.mpr (hf x hx).2,sub_le_self _ (hf x hx).1⟩
  simpa [sectionDepth,hx] using hv

theorem depth_convex_levels {D : Set E} {f : E → ℝ} {v : ℝ} (hv : 0 ≤ v)
    (hf : ∀ x ∈ D, 0 ≤ f x ∧ f x ≤ v) (hc : ConvexOn ℝ D f) (t : ℝ) :
    Convex ℝ {x | t ≤ sectionDepth D f v x} := by
  rcases le_or_gt t 0 with ht|ht
  · have he : {x | t ≤ sectionDepth D f v x} = univ :=
      eq_univ_of_forall fun x => ht.trans (depth_bounds hv hf x).1
    rw [he]
    exact convex_univ
  have he : {x | t ≤ sectionDepth D f v x} = {x ∈ D | f x ≤ v-t} := by
    ext x
    by_cases hx : x ∈ D
    · simp only [mem_ofPred_eq,sectionDepth,indicator_of_mem hx,hx,true_and]
      constructor <;> intro h <;> linarith
    simp [sectionDepth,hx,ht.not_ge]
  rw [he]
  exact hc.convex_le _

theorem depth_measurable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D : Set E} {f : E → ℝ} (ho : IsOpen D) (hc : ConvexOn ℝ D f) (v : ℝ) :
    Measurable (sectionDepth D f v) := by
  classical
  rw [sectionDepth,← piecewise_eq_indicator]
  exact (continuousOn_const.sub (hc.continuousOn ho)).measurable_piecewise continuousOn_const ho.measurableSet

end P21481
