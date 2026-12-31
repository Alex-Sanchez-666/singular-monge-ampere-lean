import P21481.IntegralSphereLinear
import P21481.AngularSquareSplit
import P21481.AngularTraceAE
import Mathlib.Analysis.InnerProductSpace.Trace
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem tangent_const_zero (μ : Measure E) [μ.IsAddHaarMeasure] {m : E}
    (ht : ∀ᵐ θ : sphere (0:E) 1 ∂μ.toSphere, ⟪(θ:E),m⟫ = 0) : m = 0 := by
  have hc : Continuous (fun θ : sphere (0:E) 1 => ⟪(θ:E),m⟫) := by fun_prop
  have he : (fun θ : sphere (0:E) 1 => ⟪(θ:E),m⟫) = fun _ => 0 :=
    Measure.eq_of_ae_eq (μ := μ.toSphere) ht hc continuous_const
  by_contra hn
  have hp := norm_pos_iff.mpr hn
  let x : sphere (0:E) 1 := ⟨‖m‖⁻¹ • m, by
    simp [norm_smul,hp.ne']⟩
  have h := congrFun he x
  change ⟪‖m‖⁻¹ • m,m⟫ = 0 at h
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq] at h
  exact (by positivity : 0 < ‖m‖⁻¹ * ‖m‖^2).ne' h

end P21481
