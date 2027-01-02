import P21481.OpenBrunnMinkowski
import Mathlib.Analysis.MeanInequalities
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise
namespace P21481
variable {ι : Type*} [Fintype ι]

def bmBelow (U : Set (ι → ℝ)) (i : ι) (t : ℝ) := U ∩ {x | x i < t}
def bmAbove (U : Set (ι → ℝ)) (i : ι) (t : ℝ) := U ∩ {x | t < x i}

theorem bm_ae_ne (i : ι) (t : ℝ) : ∀ᵐ x : ι → ℝ, x i ≠ t := by
  classical
  rw [ae_iff]
  let s (j : ι) := if j = i then ({t} : Set ℝ) else univ
  apply measure_mono_null (t := univ.pi s)
  · intro x hx j _
    by_cases h : j = i
    · subst j
      simpa [s] using (not_not.mp hx : x i = t)
    simp [s,h]
  change Measure.pi (fun _ : ι => (volume : Measure ℝ)) _ = 0
  rw [Measure.pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [s])

omit [Fintype ι] in
theorem bm_below_open {U : Set (ι → ℝ)} (hu : IsOpen U) (i : ι) (t : ℝ) :
    IsOpen (bmBelow U i t) := hu.inter (isOpen_lt (continuous_apply i) continuous_const)

omit [Fintype ι] in
theorem bm_above_open {U : Set (ι → ℝ)} (hu : IsOpen U) (i : ι) (t : ℝ) :
    IsOpen (bmAbove U i t) := hu.inter (isOpen_lt continuous_const (continuous_apply i))

theorem bm_split_mass {U : Set (ι → ℝ)} (hu : IsOpen U) (hf : volume U ≠ ∞)
    (i : ι) (t : ℝ) :
    volume.real (bmBelow U i t) + volume.real (bmAbove U i t) = volume.real U := by
  have hd : Disjoint (bmBelow U i t) (bmAbove U i t) :=
    Set.disjoint_left.mpr fun x hx hy => lt_asymm (show x i < t from hx.2) hy.2
  rw [← measureReal_union hd (bm_above_open hu i t).measurableSet
    (measure_ne_top_of_subset inter_subset_left hf) (measure_ne_top_of_subset inter_subset_left hf)]
  apply measureReal_congr
  filter_upwards [bm_ae_ne i t] with x hx
  apply propext
  change (x ∈ U ∧ x i < t ∨ x ∈ U ∧ t < x i) ↔ x ∈ U
  rw [← and_or_left, and_iff_left hx.lt_or_gt]
end P21481
