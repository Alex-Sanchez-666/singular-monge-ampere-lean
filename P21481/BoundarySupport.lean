import P21481.CurvedSection
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Module
open Set Filter Topology
open scoped ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : Set E} {x y v : E}

theorem boundary_support {ρ : E → ℝ} (ho : IsOpen W) (hc : Convex ℝ W)
    (hy : y ∈ frontier W) (hd : DifferentiableAt ℝ ρ y)
    (hz : ρ y = 0) (hi : ∀ᶠ z in 𝓝 y, z ∈ W → ρ z < 0)
    (hx : x ∈ W) : fderiv ℝ ρ y x ≤ fderiv ℝ ρ y y := by
  have h : HasDerivAt (fun t : ℝ => y+t • (x-y)) (x-y) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (x-y)).const_add y
  have he := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 h (by simp)
  have ht := (hasDerivAt_iff_tendsto_slope_left_right.mp he).2
  rw [← sub_nonpos,← map_sub]
  apply le_of_tendsto ht
  have hlim : Tendsto (fun t : ℝ => y+t • (x-y)) (𝓝[>] 0) (𝓝 y) := by
    simpa using (h.continuousAt.continuousWithinAt (s:=Ioi 0)).tendsto
  filter_upwards [self_mem_nhdsWithin,hlim.eventually hi,
    (eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds] with t ht0 hr ht1
  have hm : y+t • (x-y) ∈ W := by
    apply interior_subset
    exact hc.openSegment_closure_interior_subset_interior hy.1
      (show x ∈ interior W by rwa [ho.interior_eq])
      ⟨1-t,t,sub_pos.mpr ht1,ht0,by ring,by module⟩
  rw [slope_def_field]
  simp only [Function.comp_apply,zero_smul,add_zero,hz,sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg (hr hm).le (le_of_lt ht0)

theorem boundary_radial_pos {ρ : E → ℝ} (ho : IsOpen W) (hc : Convex ℝ W)
    (h0 : 0 ∈ W) (hy : y ∈ frontier W) (hd : DifferentiableAt ℝ ρ y)
    (hz : ρ y = 0) (hi : ∀ᶠ z in 𝓝 y, z ∈ W → ρ z < 0)
    (hn : fderiv ℝ ρ y ≠ 0) : 0 < lineFirst ρ y y := by
  let L := fderiv ℝ ρ y
  obtain ⟨z,hz'⟩ : ∃ z, L z ≠ 0 := by
    by_contra! h
    exact hn (ContinuousLinearMap.ext h)
  obtain ⟨u,hu⟩ : ∃ u, 0 < L u := by
    rcases hz'.lt_or_gt with h|h
    · exact ⟨-z,by rw [map_neg]; exact neg_pos.mpr h⟩
    exact ⟨z,h⟩
  have ht : Tendsto (fun t : ℝ => t • u) (𝓝[>] 0) (𝓝 0) := by
    have hh : Continuous (fun t : ℝ => t • u) := by fun_prop
    simpa using (hh.continuousWithinAt (x:=0) (s:=Ioi 0)).tendsto
  obtain ⟨t,ht',hmem⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and (ht.eventually (ho.eventually_mem h0))).exists
  apply lt_of_lt_of_le _ (boundary_support ho hc hy hd hz hi hmem)
  rw [map_smul,smul_eq_mul]
  exact mul_pos ht' hu
end P21481
