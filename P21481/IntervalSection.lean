import P21481.CurvedSection
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
open scoped RealInnerProductSpace
open Set Filter Topology
open scoped ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {W : Set E} {x y v : E}

/-- In dimension one every boundary point is isolated in the boundary. -/
theorem interval_curved (hd : Module.finrank ℝ E = 1) (hc : Convex ℝ W) (h0 : W ∈ 𝓝 0) :
    CurvedSection W := by
  intro y hy
  have hg := (gauge_eq_one_iff_mem_frontier hc h0).mpr hy
  have hne : y ≠ 0 := by intro h; simp [h] at hg
  let L := innerSL ℝ y
  have hp : 0 < L y := by
    change 0 < ⟪y,y⟫
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne)
  have hall : ∀ z : E, ∃ t : ℝ, t • y = z :=
    (finrank_eq_one_iff_of_nonzero' y hne).mp hd
  let ρ := fun z => L z - L y
  have hdρ : fderiv ℝ ρ y = L := (L.hasFDerivAt.sub_const _).fderiv
  refine ⟨ρ,L.contDiff.contDiffAt.sub contDiffAt_const,?_,?_,?_⟩
  · filter_upwards [L.continuous.continuousAt.eventually (eventually_gt_nhds hp)] with z hz
    intro hz'
    obtain ⟨t,rfl⟩ := hall z
    change 0 < L (t • y) at hz
    rw [map_smul,smul_eq_mul] at hz
    have ht := pos_of_mul_pos_left hz hp.le
    have he := (gauge_eq_one_iff_mem_frontier hc h0).mpr hz'
    rw [gauge_smul_of_nonneg ht.le,smul_eq_mul,hg,mul_one] at he
    simp [ρ,he]
  · rwa [lineFirst,hdρ]
  intro z hz h
  obtain ⟨t,rfl⟩ := hall z
  rw [lineFirst,hdρ,map_smul,smul_eq_mul] at h
  exact (hz (by rw [(mul_eq_zero.mp h).resolve_right hp.ne',zero_smul])).elim
end P21481
