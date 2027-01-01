import P21481.CentralSliceIntegral
import P21481.AxisSplitting
import P21481.FiberHaar
import P21481.ProjectedBallBetween
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem central_slice_comparison (μ : Measure E) [μ.IsAddHaarMeasure] (V : Submodule ℝ E)
    (κ : Measure Vᗮ) [κ.IsAddHaarMeasure] {c : ℝ} (hc : 0 < c) :
    ∃ A > (0:ℝ), ∃ B > (0:ℝ), ∀ K : Set E, IsCompact K → Convex ℝ K → (0:E) ∈ K →
      closedBall 0 (c * diam K) ⊆ V.orthogonalProjectionOnto '' K →
      let S := κ.real (Vᗮ.subtype ⁻¹' K)
      A * S * (diam K)^Module.finrank ℝ V ≤ μ.real K ∧
      μ.real K ≤ B * S * (diam K)^Module.finrank ℝ V := by
  let ν : Measure V := Measure.addHaar
  obtain ⟨σ,hσ,hf,h⟩ := central_slice_integral μ V ν κ
  have hp := ENNReal.toReal_pos hσ.ne' hf
  have hv : 0 < ν.real (ball 0 1) := ENNReal.toReal_pos (measure_ball_pos ν _ one_pos).ne'
    measure_ball_ne_top
  let n := Module.finrank ℝ Vᗮ
  let k := Module.finrank ℝ V
  refine ⟨σ.toReal * (1/2:ℝ)^n * (c/2)^k * ν.real (ball 0 1),by positivity,
    σ.toReal * ν.real (ball 0 1) / (c/(1+c))^n,by positivity,?_⟩
  intro K hk hcv hz hball S
  have hbound (x : E) (hx : x ∈ K) : ‖x‖ ≤ diam K := by
    simpa using dist_le_diam_of_mem hk.isBounded hx hz
  have ho : V.orthogonalProjectionOnto '' K ⊆ closedBall 0 (diam K) := by
    rintro _ ⟨x,hx,rfl⟩
    exact mem_closedBall_zero_iff.mpr ((V.norm_orthogonalProjectionOnto_apply_le x).trans (hbound x hx))
  have he : parallelSlice V K 0 = Vᗮ.subtype ⁻¹' K := by
    ext x
    simp [parallelSlice]
  have hs : κ (Vᗮ.subtype ⁻¹' K) ≠ ∞ := by
    have hsub : Vᗮ.subtype ⁻¹' K ⊆ closedBall 0 (diam K) :=
      fun x hx => mem_closedBall_zero_iff.mpr (hbound x hx)
    exact ((measure_mono hsub).trans_lt measure_closedBall_lt_top).ne
  obtain ⟨hl,hu⟩ := h K hk hcv c _ hc hball ho
  rw [he] at hl hu
  have hlo := ENNReal.toReal_mono (hk.measure_lt_top (μ:=μ)).ne hl
  have hup := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top hf hs)
    measure_closedBall_lt_top.ne) hu
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : 0 ≤ (1/2:ℝ)^Module.finrank ℝ Vᗮ),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (c/(1+c))^Module.finrank ℝ Vᗮ),← measureReal_def] at hlo hup
  rw [ν.addHaar_real_closedBall 0 (by positivity),show c*diam K/2 = c/2*diam K by ring,
    mul_pow] at hlo
  rw [ν.addHaar_real_closedBall 0 diam_nonneg] at hup
  change σ.toReal * ((1/2:ℝ)^n*S) * ((c/2)^k * diam K^k * ν.real (ball 0 1)) ≤ μ.real K at hlo
  change (c/(1+c))^n * μ.real K ≤ σ.toReal * S * (diam K^k * ν.real (ball 0 1)) at hup
  constructor
  · exact le_trans (le_of_eq (by ring)) hlo
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀' (by positivity)]
  exact hup.trans (le_of_eq (by ring))

end P21481
