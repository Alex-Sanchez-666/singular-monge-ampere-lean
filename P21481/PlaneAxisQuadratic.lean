import P21481.PlaneMomentScales
open Filter
namespace P21481

theorem plane_axis_quadratic {q : ℝ → ℝ} (hm : Monotone q) (hq : Continuous q)
    (hp : PlaneRayGrowth q) (hn : PlaneRayGrowth (fun x => -q (-x))) :
    ∃ M > (0:ℝ), ∀ p, |q p| ≤ M*(1+|p|)^2 := by
  obtain ⟨C,h⟩ := (plane_axial_pair hm hq hp hn).2
  obtain ⟨_,_,ha⟩ := plane_moment_scales hm hq hp hn
  obtain ⟨P,hP,h1,h2⟩ := ((eventually_ge_atTop 1).and (h.and ha)).exists
  have hpos := zero_lt_one.trans_le hP
  have hA := h2.1
  let D := max 1 C
  have hd : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨D*(P*planeA q P),by positivity,?_⟩
  intro p
  let t := (P+|p|)/P
  have ht : 1 ≤ t := (one_le_div hpos).mpr (le_add_of_nonneg_right (abs_nonneg _))
  have hs : Real.sqrt t ≤ t := Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩
  have hu : t ≤ 1+|p| := (div_le_iff₀ hpos).mpr (by nlinarith [abs_nonneg p])
  apply ((div_le_iff₀ (mul_pos hpos hA)).mp (h1 p)).trans
  calc
    _ ≤ D*t*Real.sqrt t*(P*planeA q P) := by
      have : C ≤ D := le_max_right _ _
      unfold t
      gcongr
    _ ≤ D*(1+|p|)*(1+|p|)*(P*planeA q P) := by
      have : 0 ≤ t := by linarith
      have := hs.trans hu
      gcongr
    _ = _ := by ring
end P21481
