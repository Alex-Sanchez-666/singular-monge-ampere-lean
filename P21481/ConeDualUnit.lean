import P21481.ProjectedEquation
import P21481.PolarUnit
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open scoped Pointwise
variable {O : Set E}

omit [FiniteDimensional ℝ E] in
theorem cone_add_closed (hc : Convex ℝ O)
    (hs : ∀ t : ℝ, 0 < t → ∀ z ∈ closure O, t • z ∈ closure O)
    {x z : E} (hx : x ∈ closure O) (hz : z ∈ closure O) : x+z ∈ closure O := by
  have h := hc.closure (hs 2 (by norm_num) x hx) (hs 2 (by norm_num) z hz)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simpa only [smul_smul,show (1:ℝ)/2*2 = 1 by norm_num,one_smul] using h

omit [FiniteDimensional ℝ E] in
theorem cone_add_open (ho : IsOpen O) (hc : Convex ℝ O)
    (hs : ∀ t : ℝ, 0 < t → ∀ z ∈ closure O, t • z ∈ closure O)
    {x z : E} (hx : x ∈ O) (hz : z ∈ closure O) : x+z ∈ O := by
  have he := hc.interior_closure_eq_interior_of_nonempty_interior
    (show (interior O).Nonempty by rw [ho.interior_eq]; exact ⟨x,hx⟩)
  rw [ho.interior_eq] at he
  have h : x+z ∈ interior (closure O) := by
    rw [mem_interior_iff_mem_nhds]
    have hh : ∀ᶠ y in 𝓝 (x+z), y-z ∈ O :=
      (continuousAt_id.sub continuousAt_const).eventually (ho.mem_nhds (by simpa using hx : x+z-z ∈ O))
    filter_upwards [hh] with y hy
    simpa only [sub_add_cancel] using cone_add_closed hc hs (subset_closure hy) hz
  rwa [he] at h

omit [FiniteDimensional ℝ E] in
theorem cone_scale_open (ho : IsOpen O) (hc : Convex ℝ O)
    (hs : ∀ t : ℝ, 0 < t → ∀ z ∈ closure O, t • z ∈ closure O)
    {x : E} (hx : x ∈ O) {t : ℝ} (ht : 0 < t) : t • x ∈ O := by
  have he := hc.interior_closure_eq_interior_of_nonempty_interior
    (show (interior O).Nonempty by rw [ho.interior_eq]; exact ⟨x,hx⟩)
  rw [ho.interior_eq] at he
  have h : t • x ∈ interior (t • closure O) := by
    rw [interior_smul₀ ht.ne',he]
    exact ⟨x,hx,rfl⟩
  have hi : t • closure O ⊆ closure O := by
    rintro _ ⟨z,hz,rfl⟩
    exact hs t ht z hz
  exact he ▸ interior_mono hi h

theorem cone_dual_unit (ho : IsOpen O) (hc : Convex ℝ O) (hn : O.Nonempty)
    (hs : ∀ t : ℝ, 0 < t → ∀ z ∈ closure O, t • z ∈ closure O) (hp : O ≠ univ) :
    ∃ e ∈ O, ‖e‖ = 1 ∧ ∀ z ∈ closure O, 0 ≤ ⟪e,z⟫ := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨v,hv,hm⟩ := exists_norm_eq_iInf_of_complete_convex
    (show (closure O).Nonempty from ⟨x,subset_closure hx⟩) isClosed_closure.isComplete hc.closure (-x)
  have he := cone_add_open ho hc hs hx hv
  have h0 : x+v ≠ 0 := by
    intro h
    rw [h] at he
    obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds he)
    apply hp
    apply eq_univ_of_forall
    intro y
    by_cases hy : y = 0
    · rwa [hy]
    have ht : 0 < r/2/‖y‖ := by positivity
    have hi : (r/2/‖y‖) • y ∈ O := by
      apply hb
      rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg ht.le,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hy)]
      exact half_lt_self hr
    simpa only [inv_smul_smul₀ ht.ne'] using cone_scale_open ho hc hs hi (inv_pos.mpr ht)
  refine ⟨polarUnit (x+v),cone_scale_open ho hc hs he (by positivity),polarUnit_norm h0,?_⟩
  intro z hz
  have h := (norm_eq_iInf_iff_real_inner_le_zero hc.closure hv).mp hm (z+v)
    (cone_add_closed hc hs hz hv)
  rw [add_sub_cancel_right,show -x-v = -(x+v) by abel,inner_neg_left,neg_nonpos] at h
  rw [polarUnit,real_inner_smul_left]
  exact mul_nonneg (by positivity) h

end P21481
