import P21481.PlaneFrameVolume
import P21481.ShortPlane
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {d : ℕ} [NeZero d] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

open scoped InnerProductSpace

def PlaneSliceProduct (f : E → ℝ) (V : Submodule ℝ E) : Prop :=
  ∀ κ : Measure Vᗮ, κ.IsAddHaarMeasure →
    ∃ m > (0:ℝ), ∃ M > (0:ℝ), ∀ᶠ t in atTop,
      let S := κ.real (Vᗮ.subtype ⁻¹' sectionAt univ f t)
      let X := diam (sectionAt univ f t)
      m*t*Real.log t ≤ S*X^2 ∧ S*X^2 ≤ M*t*Real.log t

theorem plane_slice_product (hd : Module.finrank ℝ E = d) (hd2 : d = 2)
    (u : EntirePotential μ) (hu : u.Pinched (1/2))
    (L : ℝ → E ≃ₗ[ℝ] E) (a : ℝ → E) (hf : SectionFrames u.f L a)
    (p : ∀ t, PrincipalFrame (L t) d) (k : Fin d) (hk : k.val = 1)
    (hs : AxisSplitting u.f L p k) :
    ∃ V : Submodule ℝ E,
      Tendsto (fun t => (longPlane (p t).w k.val).starProjection) atTop (𝓝 V.starProjection) ∧
      PlaneSliceProduct u.f V := by
  obtain ⟨V,_,ht,hv,_⟩ := short_plane μ hd u hu L a hf p k (by omega) hs
  obtain ⟨m,hm,M,hM,hh⟩ := plane_frame_volume hd hd2 u hu L a hf p k hk hs
  refine ⟨V,ht,?_⟩
  intro κ hκ
  obtain ⟨A,hA,B,hB,h⟩ := (hv κ hκ).1
  refine ⟨A*m,by positivity,B*M,by positivity,?_⟩
  filter_upwards [hh,h,eventually_gt_atTop 0] with t h1 h2 hp
  have hx := u.section_diameter_positive le_rfl hu t hp
  rw [hk,pow_one,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hx,le_div_iff₀ hx] at h2
  dsimp only
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h1.1 hA.le,mul_le_mul_of_nonneg_right h2.1 hx.le]
  linarith only [mul_le_mul_of_nonneg_left h1.2 hB.le,mul_le_mul_of_nonneg_right h2.2 hx.le]
end P21481
