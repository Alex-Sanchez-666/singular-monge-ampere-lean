import P21481.CurvedPath
import P21481.CurveJetOps
open Set Filter Topology
open scoped ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : Set E} {x y v : E}
variable [CompleteSpace E]

theorem gaugeSq_hessian_pos (hc : Convex ℝ W) (h0 : W ∈ 𝓝 0) (hW : CurvedSection W)
    (hx : 0 < gauge W x) (hv : v ≠ 0) : 0 < lineSecond (gaugeSq W) x v := by
  have hg := smooth_gauge_at hc h0 hW hx
  have hn : ContDiffAt ℝ ∞ (radialPoint W) x := (hg.inv hx.ne').smul contDiffAt_id
  obtain ⟨ρ,hs,he,hp,hcurv⟩ := hW _ (radialPoint_frontier hc h0 hx)
  let z := fun t : ℝ => x+t • v
  have hz : CurveJet z (fun _ => v) 0 := by
    refine ⟨Eventually.of_forall fun t => ?_,hasDerivAt_const _ _⟩
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
  have ht : Tendsto z (𝓝 0) (𝓝 x) := by simpa [z] using hz.1.self_of_nhds.continuousAt.tendsto
  have hpos := ht.eventually (hg.continuousAt.eventually (eventually_gt_nhds hx))
  have hj := curve_line_jet hg v
  have hn' := curve_line_jet hn v
  have hpath := curveJet_smul hj hn'
  have hlin : (fun t => gauge W (z t) • radialPoint W (z t)) =ᶠ[𝓝 0] z := by
    filter_upwards [hpos] with t ht'
    exact smul_inv_smul₀ ht'.ne' _
  have h12 := curveJet_unique hpath hz hlin
  have hρ := curveJet_level hn' (ρ:=ρ) (by simpa using hs) (by
    filter_upwards [hpos,ht.eventually (hn.continuousAt.eventually he)] with t h1 h2
    exact h2 (radialPoint_frontier hc h0 h1))
  simp only [zero_smul,add_zero] at h12 hρ
  have hh := curved_path_positive hx hv h12.1 h12.2 hp hcurv hρ.1 hρ.2
  have hq : ContDiffAt ℝ ∞ (gaugeSq W) x := hg.pow 2
  have hsq := (curveJet_unique (curve_line_jet hq v) (curveJet_smul hj hj)
    (Eventually.of_forall fun t => sq _)).2
  simp only [zero_smul,add_zero,smul_eq_mul] at hsq
  unfold lineSecond
  rw [hsq]
  linarith only [hh]
end P21481
