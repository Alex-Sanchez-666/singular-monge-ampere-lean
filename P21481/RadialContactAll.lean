import P21481.AngularTraceAE
import Mathlib.Analysis.InnerProductSpace.Trace
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem radial_contact_all (μ : Measure E) [μ.IsAddHaarMeasure] (K : NonemptyCompacts E)
    (ha : ∀ᵐ θ : sphere (0:E) 1 ∂μ.toSphere, bodyGain K θ 0 • (θ:E) ∈ (K:Set E))
    {x : E} (hx : x ≠ 0) :
    bodyGain K (polarUnit x) 0 • polarUnit x ∈
      slopes univ (fun z => bodyGain K z 0) x := by
  have hc : Continuous (fun θ : sphere (0:E) 1 => bodyGain K θ 0 • (θ:E)) :=
    ((bodyGain_rank_continuous K 0).comp continuous_subtype_val).smul continuous_subtype_val
  have he := closure_minimal (Subset.refl _) (K.isCompact.isClosed.preimage hc)
  let θ : sphere (0:E) 1 := ⟨polarUnit x,by simp [polarUnit_norm hx]⟩
  have hm : bodyGain K (polarUnit x) 0 • polarUnit x ∈ (K:Set E) :=
    he ((Measure.dense_of_ae ha) θ)
  refine (bodyGain_of_contact K hm ?_).2
  intro z hz
  have hu : ⟪polarUnit x,z⟫ ≤ bodyGain K (polarUnit x) 0 := by
    simpa [real_inner_comm (polarUnit x) z] using
      (bodyGain_greatest K (polarUnit x) 0).2 ⟨z,hz,rfl⟩
  have hw := mul_le_mul_of_nonneg_left hu (norm_nonneg x)
  rw [← real_inner_smul_left,polarUnit_recover] at hw
  rw [real_inner_smul_right,show ⟪x,polarUnit x⟫ = ‖x‖ by
    rw [polarUnit,real_inner_smul_right,real_inner_self_eq_norm_sq,sq,
      inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hx)],mul_comm]
  exact hw

end P21481
