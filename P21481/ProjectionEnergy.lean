import P21481.VarianceLemma
import P21481.AeDiffConvexInterior
open Metric Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

theorem projection_energy (a : F) (e : E) (he : ‖e‖ = 1)
    (J : E →ₗ[ℝ] F) (T Q : E →ₗ[ℝ] E) (hq : ∀ v, Q v = ⟪a,J v⟫ • e) :
    LinearMap.trace ℝ E (Q.comp (T.comp (LinearMap.adjoint Q))) =
      ⟪LinearMap.adjoint J a,T (LinearMap.adjoint J a)⟫ := by
  have ha : LinearMap.adjoint Q e = LinearMap.adjoint J a := by
    apply ext_inner_right ℝ
    intro v
    rw [LinearMap.adjoint_inner_left,LinearMap.adjoint_inner_left,hq,
      real_inner_smul_right,real_inner_self_eq_norm_sq,he]
    ring
  let f := (innerSL ℝ a).toLinearMap.comp (J.comp (T.comp (LinearMap.adjoint Q)))
  have hf : Q.comp (T.comp (LinearMap.adjoint Q)) = f.smulRight e := by
    ext v
    exact hq _
  rw [hf,LinearMap.trace_smulRight]
  change ⟪a,J (T (LinearMap.adjoint Q e))⟫ = _
  rw [ha,LinearMap.adjoint_inner_left]

theorem rectangular_trace_sum {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ F)
    (J : E →ₗ[ℝ] F) (T : E →ₗ[ℝ] E) (hp : ∀ v, 0 ≤ ⟪v,T v⟫) :
    (∑ i, ENNReal.ofReal ⟪LinearMap.adjoint J (b i), T (LinearMap.adjoint J (b i))⟫) =
      ENNReal.ofReal (LinearMap.trace ℝ F (J.comp (T.comp (LinearMap.adjoint J)))) := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hp _),LinearMap.trace_eq_sum_inner _ b]
  simp only [LinearMap.comp_apply,LinearMap.adjoint_inner_left]

end P21481
