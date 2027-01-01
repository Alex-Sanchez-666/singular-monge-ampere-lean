import P21481.ShortSupportLimit
import P21481.DualCylinder
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

/-- The two spatial scales in the cylindrical case. -/
noncomputable def cylinderScale (V : Submodule ℝ E) (f : E → ℝ) (k : ℕ)
    (t : ℝ) (x : V) (z : Vᗮ) : ℝ :=
  f (t^((k:ℝ)/(k+1)) • (x:E) + t • (z:E)) / t

theorem cylinder_restriction (V : Submodule ℝ E) (k : ℕ)
    {f : E → ℝ} (hc : ConvexOn ℝ univ f) (hn : ∀ x, 0 ≤ f x) (h0 : f 0 = 0)
    (hk : IsCompact (closure (Vᗮ.orthogonalProjectionOnto '' dualEffective f)))
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (H : V → Vᗮ → ℝ)
    (h : ∀ x z, Tendsto (fun n => cylinderScale V f k (t n) x z) atTop (𝓝 (H x z))) :
    let J := closure (Vᗮ.orthogonalProjectionOnto '' dualEffective f)
    (∀ z, H 0 z = baseSupport J z) ∧
    ∀ x z, 0 ≤ H x z ∧ H x z ≤ H x 0 + baseSupport J z := by
  intro J
  have hp := ht.eventually (eventually_gt_atTop 0)
  constructor
  · intro z
    have hl := ((short_support_limit Vᗮ hc hn h0 hk).tendstoLocallyUniformlyOn.tendsto_at (mem_univ z)).comp ht
    apply tendsto_nhds_unique (h 0 z)
    simpa [cylinderScale,Function.comp_def,J] using hl
  intro x z
  constructor
  · apply le_of_tendsto_of_tendsto tendsto_const_nhds (h x z)
    filter_upwards [hp] with n hpos
    unfold cylinderScale
    exact div_nonneg (hn _) hpos.le
  apply le_of_tendsto_of_tendsto (h x z) ((h x 0).add_const (baseSupport J z))
  filter_upwards [hp] with n hpos
  simpa [cylinderScale,J] using support_increment Vᗮ hc hn hk
    ((t n)^((k:ℝ)/(k+1)) • (x:E)) z hpos

end P21481
