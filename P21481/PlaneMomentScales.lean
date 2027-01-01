import P21481.PlaneSmoothedMoment
import P21481.PlaneMomentKernelError
import P21481.PlaneMomentGrowth
import P21481.PlaneAxialPair
open MeasureTheory Filter
namespace P21481

theorem plane_moment_scales {q : ℝ → ℝ} (hm : Monotone q) (hq : Continuous q)
    (hp : PlaneRayGrowth q) (hn : PlaneRayGrowth (fun x => -q (-x))) :
    ∃ K > (0:ℝ), ∀ᶠ P in atTop, 0 < planeA q P ∧
      (∀ s ≥ P, |planeA q s| ≤ K * planeA q P * Real.sqrt (s/P)) ∧
      ∀ c y : ℝ, 0 < c → 0 < y →
      let s := Real.sqrt (4*c*y)
      (s ≤ P → |planeSmoothedMoment c P y q - planeA q P| ≤ K * planeA q P * (s/P)) ∧
      (∀ r : ℝ, 0 < r → r ≤ P → P^2 = 4*c*y →
        |planeSmoothedMoment c r y q - planeA q P| ≤ K * planeA q P * (r/P)) := by
  obtain ⟨C,hC⟩ := (plane_axial_pair hm hq hp hn).2
  let D := max 1 C
  have hd : 1 ≤ D := le_max_left _ _
  have hd' := zero_lt_one.trans_le hd
  refine ⟨19392*D,by positivity,?_⟩
  filter_upwards [hC,eventually_gt_atTop 0,hp.1.eventually (eventually_gt_atTop 0),
    hn.1.eventually (eventually_gt_atTop 0),hp.2.1,hn.2.1] with P h hP hp' hn' h1 h2
  let B := max (q P) (-q (-P))
  have hb : 0 < B := hp'.trans_le (le_max_left _ _)
  have hs : B ≤ q P - q (-P) := max_le (by linarith) (by linarith)
  have he (p : ℝ) : |q p| ≤ 8*B*((P+|p|)/P)*Real.sqrt ((P+|p|)/P) := by
    have h3 := h2 (-p)
    rw [neg_neg,abs_neg] at h3
    rw [abs_le]
    constructor
    · apply neg_le.mpr
      apply h3.trans
      have h4 : -q (-P) ≤ B := le_max_right _ _
      gcongr
    apply (h1 p).trans
    have h4 : q P ≤ B := le_max_left _ _
    gcongr
  have hb' := (plane_span_bound hP hm hq hb hs he).1
  have ha : 0 < planeA q P := pos_of_mul_pos_right
    (pos_of_mul_pos_right (hb.trans_le hb') (by norm_num)) hP.le
  have hg (p : ℝ) : |q p|/(P*planeA q P) ≤ D*((P+|p|)/P)*Real.sqrt ((P+|p|)/P) := by
    apply (h p).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right 1 C)
      (by positivity)) (by positivity)
  refine ⟨ha,?_,?_⟩
  · intro s hs'
    have hs'' := hP.trans_le hs'
    apply (plane_moment_growth hP hs' ha hd hq.measurable hg).trans
    gcongr
    norm_num
  intro c y hc hy s
  constructor
  · intro hsp
    exact (plane_moment_kernel_error hP (by unfold s; positivity : 0 < s) hd ha
      hq.measurable hg (plane_phi_small_dp hc hy hP hsp)).2
  intro r hr hrp heq
  exact (plane_moment_kernel_error hP hr hd ha hq.measurable hg
    (plane_phi_large_dp hr hrp heq)).2
end P21481
