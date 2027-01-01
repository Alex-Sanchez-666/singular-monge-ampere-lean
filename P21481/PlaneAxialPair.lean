import P21481.PlaneRayGrowth
import P21481.PlaneSpanBound
import P21481.PlaneLogComparison
open Filter Topology
namespace P21481

theorem plane_axial_pair {q : ℝ → ℝ} (hm : Monotone q) (hc : Continuous q)
    (hp : PlaneRayGrowth q) (hn : PlaneRayGrowth (fun x => -q (-x))) :
    Tendsto (fun P => Real.log (planeA q P)/Real.log P) atTop (𝓝 0) ∧
    ∃ C : ℝ, ∀ᶠ P in atTop, ∀ p, |q p|/(P*planeA q P) ≤
      C*((P+|p|)/P)*Real.sqrt ((P+|p|)/P) := by
  let B := fun P => max (q P) (-q (-P))
  have he : ∀ᶠ P in atTop, 0 < q P ∧ 0 < -q (-P) :=
    (hp.1.eventually (eventually_gt_atTop 0)).and (hn.1.eventually (eventually_gt_atTop 0))
  have hb : ∀ᶠ P in atTop, 0 < B P :=
    he.mono fun P h => h.1.trans_le (le_max_left _ _)
  have hl : Tendsto (fun P => Real.log (B P)/Real.log P) atTop (𝓝 1) := by
    have hx := hp.2.2.max hn.2.2
    rw [max_self] at hx
    refine hx.congr' ?_
    filter_upwards [he,eventually_gt_atTop 1] with P h hP
    unfold B
    rcases le_total (q P) (-q (-P)) with h1|h1
    · rw [max_eq_right h1,max_eq_right (div_le_div_of_nonneg_right
        (Real.log_le_log h.1 h1) (Real.log_pos hP).le)]
    rw [max_eq_left h1,max_eq_left (div_le_div_of_nonneg_right
      (Real.log_le_log h.2 h1) (Real.log_pos hP).le)]
  have hg : ∀ᶠ P in atTop, ∀ p, |q p| ≤ 8*B P*((P+|p|)/P)*Real.sqrt ((P+|p|)/P) := by
    filter_upwards [hp.2.1,hn.2.1,eventually_gt_atTop 0] with P h1 h2 hP
    intro p
    have h3 := h2 (-p)
    rw [neg_neg,abs_neg] at h3
    rw [abs_le]
    constructor
    · apply neg_le.mpr
      apply h3.trans
      have h4 : -q (-P) ≤ B P := le_max_right _ _
      gcongr
    apply (h1 p).trans
    have h4 : q P ≤ B P := le_max_left _ _
    gcongr
  have hcomp : ∀ᶠ P in atTop, B P ≤ 324*(P*planeA q P) ∧ P*planeA q P ≤ 768*B P := by
    filter_upwards [he,hb,hg,eventually_gt_atTop 0] with P h hB h1 hP
    exact plane_span_bound hP hm hc hB (max_le (by linarith [h.2]) (by linarith [h.1])) h1
  constructor
  · have ht := plane_log_comparison (f := fun P => P*planeA q P)
      (by norm_num : (0:ℝ)<324) (by norm_num : (0:ℝ)<768) tendsto_id hb hl hcomp
    have h0 := ht.sub_const 1
    rw [sub_self] at h0
    refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop 1,hb,hcomp] with P hP hB h
    have ha := pos_of_mul_pos_right (hB.trans_le h.1) (by norm_num)
    have ha' := pos_of_mul_pos_right ha (zero_le_one.trans hP.le)
    change Real.log (P*planeA q P)/Real.log P - 1 = _
    rw [Real.log_mul (zero_lt_one.trans hP).ne' ha'.ne',add_div,div_self (Real.log_pos hP).ne']
    ring
  refine ⟨2592,?_⟩
  filter_upwards [eventually_gt_atTop 0,hb,hcomp,hg] with P hP hB h h1
  intro p
  have ha := pos_of_mul_pos_right (hB.trans_le h.1) (by norm_num)
  apply (div_le_iff₀ ha).mpr
  apply (h1 p).trans
  calc
    _ ≤ 8*(324*(P*planeA q P))*((P+|p|)/P)*Real.sqrt ((P+|p|)/P) := by gcongr; exact h.1
    _ = _ := by ring
end P21481
