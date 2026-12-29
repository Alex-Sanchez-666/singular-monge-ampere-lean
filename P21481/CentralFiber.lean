import P21481.TailNoBall
import P21481.FiberInverse
import P21481.FiberTail
import P21481.FiberExclusion
import P21481.PairedCoordinates

open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {d : ℕ} [NeZero d]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {u : E → ℝ} (q : SectionBlowup u d)


/-- The central short fiber estimate at any fixed dilated height. -/
theorem central_fiber (hd : Module.finrank ℝ E = d)
    (hu : ContinuousOn u (closedBall (0:E) q.R))
    (hn : ∀ z ∈ closedBall (0:E) q.R, 0 ≤ u z)
    (hma : ComparableMA μ (closedBall (0:E) q.R) u)
    {v : ℝ} (hv : 1 ≤ v) :
    ∀ᶠ n in atTop, ∀ w ∈ shortSpace (q.p n).v q.k,
      q.a n + w ∈ blowupSection q n v → ‖w‖ ≤ 8*d := by
  have hv0 := zero_lt_one.trans_le hv
  have hd0 : 0 < (d:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  let B := v*(2*d)+d
  have hB : 0 < B := by unfold B; positivity
  have hr : 0 < 5*v := by positivity
  have hδ : 0 < 1/(16*v) := by positivity
  filter_upwards [tail_no_ball q hd hn hma hr
    (show 0 < 1/((5*v)*d*B) by positivity) hδ] with n h
  intro w hw hy
  by_contra! hlarge
  have ht := (q.heights n).1
  obtain ⟨T,_,hp,_,_⟩ := paired_coordinates (q.L n) ht one_pos
  apply h T hp (q.a n + (1/2:ℝ) • w)
  intro y hdist
  rw [mem_ball,dist_eq_norm] at hdist
  have hδ1 : 1/(16*v) ≤ 1 := (div_le_one (by positivity : 0 < 16*v)).mpr (by linarith)
  have he := fiber_exclusion q hn n hlarge (hdist.trans_le hδ1)
  let f := T.toContinuousLinearEquiv.toHomeomorph
  let D := T ⁻¹' closedBall (0:E) q.R
  let U := fun z => u (T z)/q.t n
  have hk : IsCompact D := f.isCompact_preimage.mpr (isCompact_closedBall _ _)
  have hD : (0:E) ∈ D := by
    simpa only [D,mem_preimage,map_zero] using mem_closedBall_self (x:=(0:E)) q.radius.le
  have hc : ContinuousOn U D :=
    (hu.comp f.continuous.continuousOn (fun _ h' => h')).div_const _
  have hsec (s : ℝ) : sectionAt D U s = blowupSection q n s := by
    unfold blowupSection
    rw [mul_comm s]
    exact sectionAt_coord_change T (q.L n) ht hp _ _ _
  have hi : closedBall (q.a n) 1 ⊆ sectionAt D U 1 := by
    rw [hsec,blowupSection,one_mul]
    exact q.innerBall n
  have hwB : ‖w‖ ≤ B := by
    have hh := norm_sub_le (q.a n+w) (q.a n)
    rw [add_sub_cancel_left] at hh
    exact hh.trans (add_le_add (scaled_section_radius q hn hv n hy) (q.center n))
  rw [← hsec] at hy he
  obtain ⟨x,hx,hx',hh⟩ := fiber_inverse hk hD hc hv hi hy he hdist
  exact ⟨x,fiber_tail (q.p n).v hw hB hr hd0 hwB hx' hh,hx⟩
end P21481
