import P21481.RankOneDiameterLower
import P21481.SplitDiameterLogUpper
import P21481.PowerUpperOfLog
import P21481.SpherePowerWindow
import P21481.LogLimitTwo
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable {d : ℕ} [NeZero d] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

theorem rank_one_growth (hd : Module.finrank ℝ E = d)
    (u : EntirePotential μ) (hu : u.Pinched (1/2))
    (L : ℝ → E ≃ₗ[ℝ] E) (a : ℝ → E) (hf : SectionFrames u.f L a)
    (p : ∀ t, PrincipalFrame (L t) d) (k : Fin d) (hk : k.val = 1)
    (hs : AxisSplitting u.f L p k) :
    Tendsto (fun R => Real.log (sphereMaximum u.f R) / Real.log R) atTop (𝓝 2) := by
  obtain ⟨C,hC,hu'⟩ := split_diameter_log_upper μ u hu L a hf p k (by omega) hs
  rw [hk] at hu'
  obtain ⟨hl,hh⟩ := sphere_power_window u.convex u.nonneg u.zero
    (fun _ hδ => rank_one_diameter_lower hd u hu L a hf p k hk hs hδ)
    (fun _ hδ => power_upper_of_log (a:=fun t => diam (sectionAt univ u.f t)) hC hδ hu')
  exact log_limit_two hl hh

end P21481
