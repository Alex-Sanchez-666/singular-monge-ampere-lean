import P21481.RayLogDirection
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {e y : E}

noncomputable def radialRatio (e : E) (l a : ℕ) (y v : E) : ℝ :=
  (rayLog e l a y v)^2 + 2*(l:ℝ)*(‖v‖^2/‖y‖^2-2*(⟪y,v⟫/‖y‖^2)^2) +
    (a:ℝ)*(⟪e,v⟫/⟪e,y⟫)^2

theorem rayMono_second (hb : 0 < ⟪e,y⟫) (l a : ℕ) (v : E) :
    lineSecond (rayMono e l a) y v = rayMono e l a y * radialRatio e l a y v := by
  have h := curve_line_jet (rayMono_smooth_at hb l a) v
  have ht : Tendsto (fun t : ℝ => y+t • v) (𝓝 0) (𝓝 y) := by
    have hh : Continuous (fun t : ℝ => y+t • v) := by fun_prop
    simpa only [zero_smul,add_zero] using (hh.continuousAt (x:=0)).tendsto
  have hh := h.1.self_of_nhds.mul (rayLog_direction hb l a v)
  have he : (fun t : ℝ => fderiv ℝ (rayMono e l a) (y+t • v) v) =ᶠ[𝓝 0]
      (fun t => rayMono e l a (y+t • v)*rayLog e l a (y+t • v) v) := by
    filter_upwards [((innerSL ℝ e).continuous.continuousAt.tendsto.comp ht).eventually
      (Ioi_mem_nhds hb)] with t hpos
    rw [(rayMono_deriv (show 0 < ⟪e,y+t • v⟫ from hpos) l a).fderiv]
    rfl
  have hu := h.2.unique (hh.congr_of_eventuallyEq he)
  simp only [zero_smul,add_zero,(rayMono_deriv hb l a).fderiv,
    smul_apply,smul_eq_mul] at hu
  rw [lineSecond,hu,radialRatio]
  ring
end P21481
