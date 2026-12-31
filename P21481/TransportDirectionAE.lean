import P21481.HomogeneousBallOfSoftPosition
import P21481.SoftPositionTest
import P21481.AngularTraceAE
import Mathlib.Analysis.InnerProductSpace.Trace
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped Pointwise
variable [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem transport_direction_ae (μ : Measure E) [μ.IsAddHaarMeasure]
    {G : E → ℝ} {w : E → ℝ≥0∞} {c : ℝ≥0∞}
    (hm : (μ.withDensity w).map (gradient G) = c • singularRadialMeasure μ)
    {P : E → Prop} (ha : ∀ᵐ θ : sphere (0:E) 1 ∂μ.toSphere, P θ) :
    ∀ᵐ y ∂μ.withDensity w, P (polarUnit (gradient G y)) := by
  classical
  apply ae_of_ae_map (gradient_measurable G).aemeasurable (p := fun x => P (polarUnit x))
  rw [hm]
  apply Measure.ae_smul_measure
  obtain ⟨N,hsub,hN,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp ha)
  obtain ⟨s,hs,hpre⟩ := hN
  let B := s ∪ (sphere (0:E) 1)ᶜ
  have hB : MeasurableSet B := hs.union (isClosed_sphere.measurableSet.compl)
  let f : E → ℝ≥0∞ := fun x => if polarUnit x ∈ B then 1 else 0
  have hu : Measurable (polarUnit : E → E) := by unfold polarUnit; fun_prop
  have hf : Measurable f := Measurable.ite (hu hB) measurable_const measurable_const
  have hi : ∫⁻ x, f x ∂singularRadialMeasure μ = 0 := by
    rw [singular_polar_integral μ f hf]
    have he : (∫⁻ θ : sphere (0:E) 1, ∫⁻ r in Ioi (0:ℝ), f (r • (θ:E)) ∂volume ∂μ.toSphere) = 0 := by
      apply (lintegral_eq_zero_iff (by fun_prop)).mpr
      filter_upwards [ae_iff.mpr (show μ.toSphere {θ | ¬ θ ∉ N} = 0 by simpa using hz)] with θ hθ
      have hn : (θ:E) ∉ B := by
        rw [← hpre] at hθ
        exact fun h => h.elim (fun h' => hθ h') (fun h' => h' θ.property)
      apply (lintegral_eq_zero_iff (by fun_prop)).mpr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hθ' : polarUnit (θ:E) = θ := by simp [polarUnit]
      simp [f,polarUnit_scale (mem_Ioi.mp hr),hθ',hn]
    rw [he,mul_zero]
  filter_upwards [(lintegral_eq_zero_iff hf).mp hi] with x hx
  have hx' : polarUnit x ∉ B := by simpa [f] using hx
  have hsp : polarUnit x ∈ sphere (0:E) 1 := by
    by_contra h
    exact hx' (Or.inr h)
  by_contra hn
  have hmem : (⟨polarUnit x,hsp⟩ : sphere (0:E) 1) ∈ N := hsub hn
  rw [← hpre] at hmem
  exact hx' (Or.inl hmem)

end P21481
