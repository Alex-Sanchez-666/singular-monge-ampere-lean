import P21481.RankOneDiameterLower
import P21481.PowerUpperOfLog
import P21481.SplitDiameterLogUpper
import P21481.SectionPlaneRotation
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

variable {d : ℕ} [NeZero d] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

theorem plane_diameter_upper
    (u : EntirePotential μ) (hu : u.Pinched (1/2))
    (L : ℝ → E ≃ₗ[ℝ] E) (a : ℝ → E) (hf : SectionFrames u.f L a)
    (p : ∀ t, PrincipalFrame (L t) d) (k : Fin d) (hk : k.val = 1)
    (hs : AxisSplitting u.f L p k) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t : ℝ in atTop, diam (sectionAt univ u.f t) ≤ t^(1/2+δ) := by
  obtain ⟨C,hC,he⟩ := split_diameter_log_upper μ u hu L a hf p k (by omega) hs
  apply power_upper_of_log hC hδ
  simpa only [hk] using he
end P21481
