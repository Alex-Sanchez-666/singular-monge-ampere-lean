import P21481.SchauderPotentialHessian
import P21481.SchauderRadiusRaw
import P21481.SmoothPlus
open scoped ContDiff
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] {B : E →L[ℝ] E} {L : (E →L[ℝ] E) →L[ℝ] ℝ}

theorem schPotential_trace (c : ℝ) (hs : ∀ v w, ⟪B v,w⟫ = ⟪v,B w⟫)
    (ht : L B = (Module.finrank ℝ E : ℝ))
    (hq : ∀ v, L (schRank (B v) (B v)) = ⟪B v,v⟫) (v : E) :
    let q := schQuad c B v
    L (fderiv ℝ (gradient (schPotential c B)) v) =
      2*c*((Module.finrank ℝ E : ℝ) * schCut q + 2*q*deriv schCut q) := by
  intro q
  rw [schPotential_hessian c hs,map_add,map_smul,map_smul,ht,hq,smul_eq_mul,smul_eq_mul]
  unfold q schQuad
  ring

variable [MeasurableSpace E] (μ : Measure E)

theorem schRadius_identity {c r : ℝ} (hc : 0 < c) (hr : 0 < r)
    (hs : ∀ v w, ⟪B v,w⟫ = ⟪v,B w⟫)
    (ht : L B = (Module.finrank ℝ E : ℝ))
    (hq : ∀ v, L (schRank (B v) (B v)) = ⟪B v,v⟫)
    (hp : 0 < ∫ v, schProfile c B v ∂μ) (x w : E) :
    let k := fun z => schPotential c B (r⁻¹ • (z-x))
    let A := -r / (2*c*(r^Module.finrank ℝ E * ∫ v, schProfile c B v ∂μ))
    HasDerivAt (fun t => schDilation μ (schProfile c B) x t w)
      (A * L (fderiv ℝ (gradient k) w)) r := by
  intro k A
  have h := schRadius_raw (Module.finrank ℝ E) c B (w-x) hr hp
  dsimp only at h
  unfold schDilation k A
  rw [schPull_hessian ((schPotential_smooth c B).of_le (by norm_num)),map_smul,
    smul_eq_mul,schPotential_trace c hs ht hq]
  convert h using 1
  field_simp

end P21481
