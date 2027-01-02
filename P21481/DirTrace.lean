import P21481.DirPrimal
import P21481.DirRaySmall
import P21481.BoundaryNormal
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {K S : Set E} {h u : E → ℝ} {L : ℝ≥0}
variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem dir_zero_trace (ho : IsOpen S) (hb : Bornology.IsBounded S)
    (hc : Convex ℝ S) (hne : S.Nonempty) (hn : ∀ y, 0 ≤ h y)
    (hi : Integrable h μ) (hl : UniformContinuous h) {x : E} (hx : x ∈ frontier S) :
    dirPrimal (closure S) h x = 0 := by
  have hk := hb.isCompact_closure
  refine le_antisymm (dir_primal_bounds hk hn hx.1).2 ?_
  obtain ⟨w,hw,hw'⟩ := boundary_normal ho hc hne
    (show x ∉ S by rw [← ho.interior_eq]; exact hx.2)
  have hs : closure S ⊆ {z | ⟪w,z-x⟫ ≤ 0} :=
    closure_minimal (fun z hz => hw z hz)
      (isClosed_le (continuous_const.inner (continuous_id.sub continuous_const)) continuous_const)
  by_contra! hneg
  obtain ⟨n,hn'⟩ := dir_ray_small μ hi hl hw' (neg_pos.mpr hneg)
  have hmax : dirSupport (closure S) ((n:ℝ) • w) ≤ ⟪x,(n:ℝ) • w⟫ := by
    have : Nonempty (closure S) := hne.closure.to_subtype
    apply ciSup_le
    intro z
    have hz : ⟪w,(z:E)-x⟫ ≤ 0 := hs z.property
    rw [inner_sub_right,sub_nonpos] at hz
    rw [sub_zero,real_inner_comm,real_inner_comm _ x,real_inner_smul_left,real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg n)
  linarith [dir_plane_le hk hn hx.1 ((n:ℝ) • w)]

theorem dir_primal_continuous (ho : IsOpen S) (hb : Bornology.IsBounded S)
    (hc : Convex ℝ S) (hne : S.Nonempty) (hn : ∀ y, 0 ≤ h y)
    (hi : Integrable h μ) (hl : UniformContinuous h) :
    ContinuousOn (dirPrimal (closure S) h) (closure S) := by
  have hk := hb.isCompact_closure
  intro x hx
  by_cases hxs : x ∈ S
  · exact ((((dir_primal_convex hk hc.closure hn).subset subset_closure hc).continuousOn ho).continuousAt (ho.mem_nhds hxs)).continuousWithinAt
  have he := dir_zero_trace μ ho hb hc hne hn hi hl
    (show x ∈ frontier S from ⟨hx,fun h => hxs (interior_subset h)⟩)
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    unfold dirPrimal at ha
    obtain ⟨y,hy⟩ := exists_lt_of_lt_ciSup ha
    have ht : Continuous fun z : E => ⟪z,y⟫ - dirSupport (closure S) y - h y := by fun_prop
    filter_upwards [(ht.continuousWithinAt (s:=closure S) (x:=x)).eventually (lt_mem_nhds hy),
      self_mem_nhdsWithin] with z hz hz'
    exact lt_of_lt_of_le hz (dir_plane_le hk hn hz' y)
  intro b hb'
  rw [he] at hb'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact lt_of_le_of_lt (dir_primal_bounds hk hn hz).2 hb'
end P21481
