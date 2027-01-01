import P21481.UniformDeterminantGrowth
import P21481.UniformLongGrowth
import P21481.LateAxisEntry
import P21481.ChartProjectedMember
import P21481.UniformThinTest
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem rotate_principal_lengths {L : E ≃ₗ[ℝ] E} {d : ℕ}
    (p : PrincipalFrame L d) (R : E ≃ₗᵢ[ℝ] E) :
    ∃ r : PrincipalFrame (L.trans R.toLinearEquiv) d, r.l = p.l := by
  let μ : Measure E := Measure.addHaar
  have hpre : R.toLinearEquiv ⁻¹' ball (0:E) 1 = ball (0:E) 1 := by
    ext x
    simp
  have hvol := real_preimage_volume μ R.toLinearEquiv (ball 0 1)
  rw [hpre] at hvol
  have hpos : 0 < μ.real (ball (0:E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ _ one_pos).ne' measure_ball_ne_top
  have hu : volumeFactor R.toLinearEquiv = 1 :=
    mul_right_cancel₀ hpos.ne' (hvol.symm.trans (one_mul _).symm)
  refine ⟨⟨p.v,p.w.map R,p.l,p.order,p.pos,?_,?_,?_⟩,rfl⟩
  · intro i
    change R (L (p.v i)) = p.l i • R (p.w i)
    rw [p.forward,map_smul]
  · intro i
    apply ext_inner_left ℝ
    intro x
    rw [LinearMap.adjoint_inner_right,OrthonormalBasis.map_apply,← p.backward]
    rw [LinearMap.adjoint_inner_right]
    exact R.inner_map_map _ _
  · change |LinearMap.det (R.toLinearEquiv.toLinearMap.comp L.toLinearMap)| = _
    rw [LinearMap.det_comp,abs_mul]
    change volumeFactor R.toLinearEquiv * volumeFactor L = _
    rw [hu,one_mul,p.product]

end P21481
