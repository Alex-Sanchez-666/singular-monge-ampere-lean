import P21481.BoundedDirection
import P21481.AngularCap
import P21481.SectorSlopes
import P21481.SectorPowers
import P21481.LongReduction
open scoped Pointwise

open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {d : ℕ} [NeZero d]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {u : E → ℝ} (q : SectionBlowup u d)


theorem long_axis_estimate (hd : Module.finrank ℝ E = d)
    (hu : ContinuousOn u (closedBall (0:E) q.R)) (h0 : u 0 = 0)
    (hn : ∀ z ∈ closedBall (0:E) q.R, 0 ≤ u z)
    (hma : ComparableMA μ (closedBall (0:E) q.R) u) :
    ∃ C v₀ : ℝ, ∀ v : ℝ, v₀ ≤ v → 1 ≤ v →
      v ≤ C * v ^ ((2*(q.k-1) : ℕ) / ((d:ℝ)+1)) := by
  obtain ⟨A,B,v₀,hA,hB,H⟩ := bounded_direction q hd hu h0 hn hma
  obtain ⟨ρ,c,hρ,hc,F⟩ := angular_cap μ q hd
  obtain ⟨m,hm,G⟩ := scaled_rank_lower q hu h0 hma
  refine ⟨4*A*B/(m*c),v₀,?_⟩
  intro v hv' hv
  have hv0 := zero_lt_one.trans_le hv
  let R := v^(1/((d+1:ℕ):ℝ))
  have hR : 1 ≤ R := Real.one_le_rpow hv (by positivity)
  have hR0 := zero_lt_one.trans_le hR
  let r := v/(4*A)
  have hr : 0 < r := by unfold r; positivity
  have hrv : r*(2*A) < v := by
    rw [show r*(2*A) = v/2 by unfold r; field_simp; norm_num]
    exact half_lt_self hv0
  obtain ⟨n,h,hf,hg,hD⟩ := ((H v hv' hv).and
    ((F R⁻¹ (inv_pos.mpr hR0) (inv_le_one_of_one_le₀ hR)).and
      ((G r hr).and (eventual_rank_domain q hr)))).exists
  obtain ⟨e,he,hl,hs,ht⟩ := h
  have htn := (q.heights n).1
  obtain ⟨T,_,hp,_,_⟩ := paired_coordinates (q.L n) htn one_pos
  have hsub : rankSector e ρ R⁻¹ ⊆ ball (0:E) 1 := by
    intro x hx
    rw [mem_ball,dist_zero_right]
    exact hx.2.1
  have hmass := hg T hp _ hsub (rankSector_open _ _ _).measurableSet
    (c*R⁻¹^(q.k-1)) (by positivity) (hf T hp e he hl)
  let D := T ⁻¹' closedBall (0:E) q.R
  let U := fun x => u (T x)/q.t n
  have hsec : sectionAt D U v = blowupSection q n v := by
    unfold blowupSection
    rw [mul_comm v]
    exact sectionAt_coord_change T (q.L n) htn hp _ _ _
  have hzero : (0:E) ∈ D := by
    simpa only [D,mem_preimage,map_zero] using mem_closedBall_self (x:=(0:E)) q.radius.le
  have hu0 : U 0 = 0 := by simp [U,h0]
  have Hs := sector_slopes hzero hu0 (fun _ hx => div_nonneg (hn _ hx) htn.le)
    hv0 hA hR0 hρ hr hrv (hD T hp) (e:=e) (by rw [hsec]; exact hs)
  rw [hsec] at Hs
  exact sector_powers hv0 hA hB hc hm (hmass.trans ((measure_mono Hs).trans ht))

theorem long_axis_count (hd : Module.finrank ℝ E = d)
    (hu : ContinuousOn u (closedBall (0:E) q.R)) (h0 : u 0 = 0)
    (hn : ∀ z ∈ closedBall (0:E) q.R, 0 ≤ u z)
    (hma : ComparableMA μ (closedBall (0:E) q.R) u) : d+3 ≤ 2*q.k := by
  obtain ⟨_,_,H⟩ := long_axis_estimate q hd hu h0 hn hma
  exact long_count_rpow q.rankPos H

/-- Local regularity from full Alexandrov comparison in dimension at least two. -/
theorem local_regularity (μ : Measure E) [μ.IsAddHaarMeasure]
    (hd : 2 ≤ d) (he : Module.finrank ℝ E = d) : LocalRegularity μ d := by
  apply local_of_long_axes μ hd he
  intro D u ho hc h0 hn hma q hD
  exact long_axis_estimate q he ((hc.continuousOn ho).mono hD) h0
    (fun z hz => hn z (hD hz)) (comparable_closedBall_restrict hc q.radius hD hma)
end P21481
