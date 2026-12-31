import P21481.ViewCoordinates
open Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem symmetric_view_limit (L D : ℕ → E ≃ₗ[ℝ] E) (a : ℕ → ℝ)
    (hl : ∀ i, LinearMap.adjoint (L i).toLinearMap = (L i).toLinearMap)
    (ha : ∀ i x, D i x = a i • LinearMap.adjoint (L i).toLinearMap x)
    (φ : ℕ → ℕ) (Q : E →L[ℝ] E)
    (hd : Tendsto (fun i => (D (φ i)).toContinuousLinearEquiv.toContinuousLinearMap)
      atTop (𝓝 Q)) : LinearMap.adjoint Q.toLinearMap = Q.toLinearMap := by
  apply LinearMap.ext
  intro x
  apply ext_inner_left ℝ
  intro y
  rw [LinearMap.adjoint_inner_right]
  have h (z : E) : Tendsto (fun i => D (φ i) z) atTop (𝓝 (Q z)) :=
    ((show Continuous (fun F : E →L[ℝ] E => F z) by fun_prop).tendsto Q).comp hd
  apply tendsto_nhds_unique ((h y).inner tendsto_const_nhds)
  apply (tendsto_const_nhds.inner (h x)).congr'
  filter_upwards with i
  rw [ha,ha,real_inner_smul_right,real_inner_smul_left,LinearMap.adjoint_inner_right,hl]

end P21481
