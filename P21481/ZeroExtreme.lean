import P21481.Central
import P21481.Slab

open MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {D : Set E} {u : E → ℝ}

/-- A symmetric pair of zeroes gives a strip too thin to carry the
linear mass forced by Alexandrov comparison. -/
theorem no_symmetric_zero (ho : IsOpen D) (hz : (0:E) ∈ D) (hc : ConvexOn ℝ D u)
    (hu : u 0 = 0) (hn : ∀ z ∈ D, 0 ≤ u z) (hma : ComparableMA μ D u)
    {z : E} (hzp : z ∈ D) (hzm : -z ∈ D) (hp : u z = 0) (hm : u (-z) = 0) :
    z = 0 := by
  by_contra hne
  have ha := norm_pos_iff.mpr hne
  let e := ‖z‖⁻¹ • z
  have he : ‖e‖ = 1 := by
    unfold e
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr ha).le,
      inv_mul_cancel₀ ha.ne']
  let A := 5 ^ Module.finrank ℝ E * μ.real (ball (0:E) 1)
  have hA : 0 < A := mul_pos (by positivity)
    (ENNReal.toReal_pos (measure_ball_pos μ _ zero_lt_one).ne' measure_ball_ne_top)
  obtain ⟨c,_,hc0,_,hvol⟩ := region_mass hma
  let ε := min 1 (c * ‖z‖ / (2*A))
  have hep : 0 < ε := lt_min one_pos (by positivity)
  have hsmall : ε * (2*A) ≤ c * ‖z‖ :=
    (le_div_iff₀ (by positivity : 0 < 2*A)).mp (min_le_right _ _)
  have hs := slopes_near_singleton ho hz hc (normalized_singleton ho hc hu hn hma) hep
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp (hs.and (ho.mem_nhds hz))
  obtain ⟨r,hr,hrδ,hv⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and
    ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hδ)).and hvol)).exists
  have hstrip : ∀ y ∈ slopeRegion (slopes D u) r, ‖y‖ ≤ 2*1 ∧ |⟪e,y⟫| ≤ ε*r/‖z‖ := by
    rintro y ⟨x,hx,hy⟩
    obtain ⟨hxy,hxd⟩ := hb (y:=x) (by simpa using hx.trans_lt hrδ)
    have hy' : ‖y‖ ≤ ε := by simpa using hxy y hy
    have hy1 : ‖y‖ ≤ 1 := hy'.trans (min_le_left _ _)
    refine ⟨by linarith,?_⟩
    have hi := (real_inner_le_norm y x).trans (mul_le_mul hy' hx (norm_nonneg _) hep.le)
    have h1 := hy z hzp
    have h2 := hy (-z) hzm
    rw [inner_sub_right,hp] at h1
    rw [inner_sub_right,inner_neg_right,hm] at h2
    have hh : |⟪y,z⟫| ≤ ε*r := abs_le.mpr ⟨by linarith [hn x hxd],by linarith [hn x hxd]⟩
    unfold e
    rw [real_inner_smul_left,abs_mul,abs_of_pos (inv_pos.mpr ha),real_inner_comm y z,
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hh (inv_pos.mpr ha).le
  have h := hv.1.trans (slab_haar μ he one_pos (by positivity) hstrip)
  rw [one_pow,mul_one] at h
  change c*r ≤ A*(ε*r/‖z‖) at h
  rw [← mul_div_assoc, le_div_iff₀ ha] at h
  have hh : c * ‖z‖ ≤ A*ε := by
    apply le_of_mul_le_mul_right _ hr
    linarith
  nlinarith [mul_pos hc0 ha]
end P21481
