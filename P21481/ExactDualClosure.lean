import P21481.ScaledDualCylinder
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem exact_dual_closure {μ : Measure E} [μ.IsAddHaarMeasure]
    (u : EntirePotential μ) {D : ℝ} (hD : 0 < D)
    (hu : u.ν = ENNReal.ofReal D • singularRadialMeasure μ) :
    closure (dualEffective u.f) = closure (slopeImage univ u.f univ) := by
  let d := Module.finrank ℝ E
  have hd : 0 < d := Module.finrank_pos
  let b := D^(1/(d:ℝ))
  have hb : 0 < b := Real.rpow_pos_of_pos hD _
  have he : b^d = D := by
    unfold b
    rw [← Real.rpow_mul_natCast hD.le,one_div_mul_cancel (by positivity),Real.rpow_one]
  have hpin : u.PinchedAt D 0 := by
    intro S _
    simp [hu,Measure.smul_apply]
  obtain ⟨v,hv,heq⟩ := normalize_density hb he hpin
  obtain ⟨L,a,hf,_⟩ := section_frames_exist v (by norm_num) hv
  rw [heq,scaled_effective hb,scaled_support_image hb,closure_smul₀,closure_smul₀,
    dualEffective_closure v.f v.convex v.zero v.nonneg L a hf]

end P21481
