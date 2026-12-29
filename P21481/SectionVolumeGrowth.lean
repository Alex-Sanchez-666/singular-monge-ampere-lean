import P21481.ScaledRankLower
import P21481.TubeImage
import P21481.TubeFraction
import P21481.PairedCoordinates
open scoped Pointwise

open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {d : ℕ} [NeZero d]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {u : E → ℝ} (q : SectionBlowup u d)

/-- The volume-v bound. Writing the power as the d-th power of the long
coordinate scale lets us use the same scale in the strip comparison. -/
theorem section_volume_growth (hd : Module.finrank ℝ E = d)
    (hu : ContinuousOn u (closedBall (0:E) q.R)) (h0 : u 0 = 0)
    (hn : ∀ z ∈ closedBall (0:E) q.R, 0 ≤ u z)
    (hma : ComparableMA μ (closedBall (0:E) q.R) u) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : ℝ, 1 ≤ v → ∀ᶠ n in atTop,
      ENNReal.ofReal (c*(v^(1/((d+1:ℕ):ℝ)))^d) ≤ μ (blowupSection q n v) := by
  obtain ⟨m,hm,H⟩ := scaled_rank_lower q hu h0 hma
  obtain ⟨M,hM,F⟩ := tube_image q hu hn
  refine ⟨m/(4*M),by positivity,?_⟩
  intro v hv
  have hv0 := zero_lt_one.trans_le hv
  let b := v^(1/((d+1:ℕ):ℝ))
  have hb : 0 < b := by unfold b; positivity
  have hpow : b^d*b = v := by
    unfold b
    rw [← pow_succ,← Real.rpow_mul_natCast hv0.le,one_div_mul_cancel (by positivity),Real.rpow_one]
  let r := b^d/(2*M)
  have hr : 0 < r := by unfold r; positivity
  have hs : r*(M*b) < v := by
    rw [show r*(M*b) = b^d*b/2 by unfold r; field_simp,hpow]
    exact half_lt_self hv0
  filter_upwards [H r hr,F v hv r hr hs,tube_fraction (μ:=μ) q hd (div_pos hb hv0)] with n hl hf hg
  obtain ⟨T,_,hp,_,_⟩ := paired_coordinates (q.L n) (q.heights n).1 one_pos
  let G := ball (0:E) 1 \ shortTail (q.p n).v q.k (b/v)
  have hG : MeasurableSet G := measurableSet_ball.diff (tail_open _ _ _).measurableSet
  have h := hl T hp G sdiff_subset hG (1/2) (by norm_num) (hg T hp)
  rw [show m*(r*(1/2)) = m/(4*M)*b^d by unfold r; ring] at h
  exact h.trans (measure_mono (hf T hp))
end P21481
