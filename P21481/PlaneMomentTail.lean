import P21481.PlaneMomentScales
open Filter
namespace P21481

theorem plane_moment_tail {q : ℝ → ℝ} (hm : Monotone q) (hq : Continuous q)
    (hp : PlaneRayGrowth q) (hn : PlaneRayGrowth (fun x => -q (-x))) :
    ∃ D > (0:ℝ), ∀ᶠ P in atTop, ∀ c y : ℝ, 0 < c → 0 < y →
      let s := Real.sqrt (4*c*y)
      P ≤ s → |planeSmoothedMoment c P y q - planeSmoothedMoment c 1 y q| ≤
        D * planeA q P * Real.sqrt (P/s) := by
  obtain ⟨K,hK,h⟩ := plane_moment_scales hm hq hp hn
  obtain ⟨b,hb⟩ := eventually_atTop.1 h
  refine ⟨2*K^2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop b,eventually_ge_atTop 1] with P hP h1
  intro c y hc hy s hs
  have hP' := zero_lt_one.trans_le h1
  have hs' := hP'.trans_le hs
  have hA := (hb P hP).1
  have hB := (hb s (hP.trans hs)).1
  have he : s^2 = 4*c*y := Real.sq_sqrt (by positivity)
  have h0 := ((hb s (hP.trans hs)).2.2 c y hc hy).2
  have h2 := h0 P hP' hs he
  have h3 := h0 1 one_pos (h1.trans hs) he
  have h4 := (le_abs_self _).trans ((hb P hP).2.1 s hs)
  refine (abs_sub_le _ (planeA q s) _).trans ?_
  rw [abs_sub_comm (planeA q s)]
  apply (add_le_add h2 h3).trans
  calc
    _ ≤ K*(K*planeA q P*Real.sqrt (s/P))*(P/s) +
        K*(K*planeA q P*Real.sqrt (s/P))*(P/s) := by gcongr
    _ = 2*K^2*planeA q P*Real.sqrt (P/s) := by
      rw [Real.sqrt_div hs'.le,Real.sqrt_div hP'.le]
      field_simp
      simp only [Real.sq_sqrt hs'.le,Real.sq_sqrt hP'.le]
      ring
end P21481
