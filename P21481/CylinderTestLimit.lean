import P21481.CylinderLimitSplit
import P21481.ProjectedMass
import P21481.ProjectedCylinder
import P21481.ProjectedLIntegral
import P21481.CompactTestBound
import P21481.AxisStretch
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem cylinder_test_limit (V : Submodule ℝ E) (hv : 2 ≤ Module.finrank ℝ V)
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0)) :
    CompactTestLimit (fun i => (singularRadialMeasure μ).map
      (V.starProjection + b i • Vᗮ.starProjection))
      ((singularRadialMeasure μ).map V.starProjection) := by
  let D := fun i => V.starProjection + b i • Vᗮ.starProjection
  have hd : Tendsto D atTop (𝓝 V.starProjection) := by
    simpa [D] using (hb.smul_const Vᗮ.starProjection).const_add V.starProjection
  have hdom (i : ℕ) (x : E) : ‖V.starProjection x‖ ≤ 1 * ‖D i x‖ := by
    have hz : V.starProjection (Vᗮ.starProjection x) = 0 :=
      congrArg V.subtype (V.orthogonalProjectionOnto_apply_of_mem_orthogonal
        (Vᗮ.starProjection_apply_mem x))
    have he : V.starProjection (D i x) = V.starProjection x := by
      change V.starProjection (V.starProjection x + b i • Vᗮ.starProjection x) = _
      rw [map_add,map_smul,hz,smul_zero,add_zero,
        V.starProjection_eq_self_iff.mpr (V.starProjection_apply_mem x)]
    rw [one_mul,← he]
    exact V.norm_starProjection_apply_le _
  have hr : LinearMap.range V.starProjection.toLinearMap = V := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact V.starProjection_apply_mem y
    intro hx
    exact ⟨x,V.starProjection_eq_self_iff.mpr hx⟩
  intro g hg hcs _
  obtain ⟨M,hM,hm⟩ := compact_test_bound hg hcs
  obtain ⟨R,_,hR⟩ := (show IsCompact (tsupport g) from hcs).isBounded.exists_pos_norm_le
  refine projected_lintegral_limit (singularRadialMeasure μ) D V.starProjection hd
    (R:=R) zero_le_one hM (Eventually.of_forall hdom)
    (projected_cylinder_finite μ _ (by rwa [hr]) _) (by fun_prop)
    (Eventually.of_forall fun _ => (ENNReal.continuous_ofReal.comp hg).continuousAt) hm ?_
  intro x hx
  have h : g x = 0 := by
    by_contra hn
    exact hx.not_ge (hR x (subset_closure (show x ∈ Function.support g from hn)))
  simp [h]

end P21481
