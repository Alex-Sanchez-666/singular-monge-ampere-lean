import P21481.PlaneNonradialSplit
import P21481.SplitDiameterLogUpper
import P21481.NormalizeDensity
open MeasureTheory Set Metric Filter Topology
open scoped Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

def PlaneLogDiameter (f : E → ℝ) : Prop :=
  ∃ C > (0:ℝ), ∀ᶠ t in atTop, diam (sectionAt univ f t)^2 ≤ C*t*Real.log t

omit [FiniteDimensional ℝ E] in
theorem plane_diameter_rescale {f : E → ℝ} {b : ℝ} (hb : 0 < b)
    {C : ℝ} (hc : 0 < C)
    (h : ∀ᶠ t in atTop, diam (sectionAt univ f t)^2 ≤ C*t*(1+Real.log t)) :
    PlaneLogDiameter (b • f) := by
  refine ⟨2*b*C,by positivity,?_⟩
  filter_upwards [(tendsto_id.atTop_div_const hb).eventually h,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1-Real.log b)),
    eventually_gt_atTop 0] with t ht hl hp
  rw [scaled_section hb,diam_smul₀,Real.norm_of_nonneg hb.le,mul_pow]
  apply (mul_le_mul_of_nonneg_left ht (sq_nonneg b)).trans
  change b^2*(C*(t/b)*(1+Real.log (t/b))) ≤ _
  rw [Real.log_div hp.ne' hb.ne']
  calc
    _ ≤ b^2*(C*(t/b)*(2*Real.log t)) := by
      have hh : 1+(Real.log t-Real.log b) ≤ 2*Real.log t := by linarith
      gcongr
    _ = _ := by field_simp

theorem plane_diameter_split [Nontrivial E] [NeZero (Module.finrank ℝ E)]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (hd : Module.finrank ℝ E = 2) (u : EntirePotential μ) (hu : u.Pinched 0)
    (hs : HasAxisSplit u.f) {b : ℝ} (hb : 0 < b) :
    PlaneLogDiameter (b • u.f) := by
  obtain ⟨k,hk,⟨L,a,hf,hne⟩,hsp⟩ := hs
  let p := fun t => Classical.choice (hne t)
  obtain ⟨C,hC,he⟩ := split_diameter_log_upper μ u (hu.mono (by norm_num : (0:ℝ) ≤ 1/2))
    L a hf p k hk (hsp L a hf p)
  apply plane_diameter_rescale hb hC
  have hk1 : k.val = 1 := by omega
  simpa only [hk1] using he
end P21481
