import P21481.PlaneReferenceProfile
import P21481.PlaneHighProfile
import P21481.PlaneMomentBalance
import P21481.PlaneFluxFubini
import P21481.PlaneRowFubini
import P21481.PlaneBalanceBound
open MeasureTheory Set Filter
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {f : E → ℝ}

theorem plane_log_balance {V : Submodule ℝ E} (h : PlaneGrowthData f V)
    (hc : ConvexOn ℝ univ f) (hd : Differentiable ℝ f)
    (hz : f 0 = 0) (hn : ∀ z, 0 ≤ f z)
    (e : V) (he : ‖e‖ = 1) (w : Vᗮ) (hw : ‖w‖ = 1)
    {c : ℝ} (hc' : 0 < c)
    (hg : ∀ P : ℝ, 1 < P → PlaneGreenIdentity (f ∘ planeChart (e:E) (w:E))
      (planeGradient f (e:E) (w:E) (e:E)) (planeGradient f (e:E) (w:E) (w:E)) c P) :
    ∃ T, PlaneCoordinates (f ∘ planeChart (e:E) (w:E))
      (planeGradient f (e:E) (w:E) (e:E)) (planeGradient f (e:E) (w:E) (w:E)) T ∧
      ∃ C > (0:ℝ), ∀ᶠ P in atTop,
        let A := planeA (fun p => T p 0)
        |A P*Real.log (P/A P) - 2*(∫ s in Ioc 1 P, A s/s)| ≤ C*(1+A P) := by
  obtain ⟨T,ht,hr,hgreen⟩ := plane_reference_profile h hc hd hz hn e he w hw hc' hg
  obtain ⟨hp,hneg⟩ := plane_axis_rays h hz hn e he (w:E) ht
  have hq : Continuous (fun p => T p 0) :=
    ht.continuous.comp (continuous_id'.prodMk continuous_const)
  have hm := plane_trace_mono ht
  obtain ⟨M,hM,hquad⟩ := plane_axis_quadratic hm hq hp hneg
  obtain ⟨_,_,ha⟩ := plane_moment_scales hm hq hp hneg
  obtain ⟨_,_,hi⟩ := plane_middle_integral hm hq hp hneg
  obtain ⟨_,_,hlo⟩ := plane_near_profile h hc hd hz hn e he w hw ht hc' _ rfl
  obtain ⟨D,hD,hhi⟩ := plane_high_profile h hc hd hz hn e he w hw ht hc'
  obtain ⟨K,hK,hbal⟩ := plane_moment_balance h hc hd hz hn e he w hw ht hc'
  have h1 := hhi 1 le_rfl
  rw [show planeSplitHeight 1 = 1 by simp [planeSplitHeight]] at h1
  obtain ⟨hrp,hrl,hre,hrb⟩ := plane_flux_fubini hc' le_rfl one_pos hM hq hquad hr h1.1 h1.2
  refine ⟨T,ht,K+2*D+|∫ y in Ioc 0 1, planeFluxRow c 1 T y|,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 1,eventually_ge_atTop ((4*c)^2),ha,hi,hlo,hbal]
    with P hP h2 hA hI hL hB
  obtain ⟨hh,_,hs⟩ := plane_split_height hc' hP.le h2
  have hb : planeSplitHeight P ≤ planeCrossHeight c P :=
    (le_div_iff₀ (by positivity : 0 < 4*c)).mpr (by linarith only [(Real.sqrt_le_iff.mp hs).2])
  have hH := (plane_high_scale hc' hP.le (le_refl (planeSplitHeight P))).1
  obtain ⟨hgp,hgl,hge,hgb⟩ := plane_flux_fubini (T := T) hc' hP.le hh hM hq hquad
    hL.1 (hhi P hP.le).1 (hhi P hP.le).2
  obtain ⟨hgi,hgz⟩ := plane_row_fubini hgp hrp (hgreen P hP).1 (hgreen P hP).2
  have him := (plane_log_interval hh hb (hI c hc').1 (hI c hc').2).1
  have hir := (plane_fixed_compact hc' hq hM hquad (hH.trans hb)).1
  have heq := plane_cut_green hH hb hgl hrl hge hre him hir hgi hgz
  dsimp only at hB ⊢
  simp_rw [sub_div] at hB
  exact plane_balance_bound heq hgb hrb hA.1 hB
end P21481
