import P21481.PlaneCrossHeight
open Filter
namespace P21481

theorem plane_fixed_point {q : ℝ → ℝ} (hm : Monotone q) (hq : Continuous q)
    (hp : PlaneRayGrowth q) (hn : PlaneRayGrowth (fun x => -q (-x))) :
    ∃ D > (0:ℝ), ∀ᶠ R in atTop, 0 < planeA q R ∧
      ∀ c y : ℝ, 0 < c → planeCrossHeight c R ≤ y →
      |planeSmoothedMoment c 1 y q - planeA q (Real.sqrt (4*c*y))| ≤
        D*planeA q R*Real.sqrt (Real.sqrt (planeCrossHeight c R/y)) := by
  obtain ⟨K,hK,h⟩ := plane_moment_scales hm hq hp hn
  obtain ⟨b,hb⟩ := eventually_atTop.1 h
  refine ⟨K^2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop b,eventually_ge_atTop 1] with R hR h1
  have hR' := zero_lt_one.trans_le h1
  have hA := (hb R hR).1
  refine ⟨hA,?_⟩
  intro c y hc hy
  have hy' := (plane_cross_pos hc hR').trans_le hy
  let s := Real.sqrt (4*c*y)
  obtain ⟨hs,he⟩ := plane_cross_upper hc hR' hy
  have hs' : 0 < s := hR'.trans_le hs
  have heq : s^2 = 4*c*y := Real.sq_sqrt (by positivity)
  have hB : 0 < planeA q s := (hb s (hR.trans hs)).1
  have ht := ((hb s (hR.trans hs)).2.2 c y hc hy').2 1 one_pos (h1.trans hs) heq
  have hu := (le_abs_self _).trans ((hb R hR).2.1 s hs)
  rw [← he]
  apply ht.trans
  calc
    _ ≤ K*(K*planeA q R*Real.sqrt (s/R))*(R/s) := by gcongr
    _ = K^2*planeA q R*Real.sqrt (R/s) := by
      rw [Real.sqrt_div hs'.le,Real.sqrt_div hR'.le]
      field_simp
      simp only [Real.sq_sqrt hs'.le,Real.sq_sqrt hR'.le]
      exact mul_comm _ _
end P21481
