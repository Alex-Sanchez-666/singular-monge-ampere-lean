import P21481.RadialDirichlet
import P21481.NormalizeDensity
import P21481.ModelRadialSections
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem exact_density (μ : Measure E) [μ.IsAddHaarMeasure] {D : ℝ} (hD : 0 < D)
    (u : EntirePotential μ) (hu : u.ν = singularRadialMeasure μ) :
    ∃ v : EntirePotential μ, v.ν = ENNReal.ofReal D • singularRadialMeasure μ ∧
      v.f = D^((Module.finrank ℝ E:ℝ)⁻¹) • u.f := by
  let b := D^((Module.finrank ℝ E:ℝ)⁻¹)
  have hb : 0 < b := Real.rpow_pos_of_pos hD _
  have hp : b^Module.finrank ℝ E = D :=
    Real.rpow_inv_natCast_pow hD.le (Module.finrank_pos (R:=ℝ) (M:=E)).ne'
  refine ⟨⟨b • u.f,ENNReal.ofReal D • singularRadialMeasure μ,u.convex.smul hb.le,
    fun x => mul_nonneg hb.le (u.nonneg x),by simp [u.zero],?_⟩,rfl,rfl⟩
  intro S hS
  rw [Measure.smul_apply,smul_eq_mul,scaled_support_image hb,μ.addHaar_smul_of_nonneg hb.le,
    hp,← u.mass _ hS,hu]

theorem realize_radial (μ : Measure E) [μ.IsAddHaarMeasure] {D : ℝ} (hD : 0 < D) :
    let d := Module.finrank ℝ E
    ∃ v : EntirePotential μ, v.ν = ENNReal.ofReal D • singularRadialMeasure μ ∧
      v.f = D^((d:ℝ)⁻¹) • modelRadial d (μ.real (ball (0:E) 1)) := by
  intro d
  have hd : 0 < d := Module.finrank_pos
  obtain ⟨hc,hn,hz,_⟩ := model_radial_sections (E:=E) hd (inv_pos.mp (ball_density_pos μ))
  exact exact_density μ hD ⟨_,singularRadialMeasure μ,hc,hn,hz,
    fun _ hS => (radial_model_all_mass μ hd rfl hS).symm⟩ rfl

end P21481
