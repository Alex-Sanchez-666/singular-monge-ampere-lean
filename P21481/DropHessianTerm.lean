import P21481.FullPotential
import P21481.WeightedVarianceOfSmoothGlobal
import P21481.GradientHessian
open Metric Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem full_hessian_positive {U V : E → ℝ} (hu : ConvexOn ℝ univ U) (hv : ConvexOn ℝ univ V)
    (su : ContDiff ℝ 2 U) (sv : ContDiff ℝ 2 V) {δ : ℝ} (hd : 0 < δ)
    (x v : E) (hn : v ≠ 0) : 0 < ⟪fderiv ℝ (gradient (fullPotential U V δ)) x v,v⟫ := by
  rw [fullPotential_hessian su sv,inner_add_left,inner_add_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  exact add_pos_of_nonneg_of_pos (add_nonneg (convex_hessian_nonneg hu su x v)
    (convex_hessian_nonneg hv sv x v)) (mul_pos hd (pow_pos (norm_pos_iff.mpr hn) _))

theorem drop_hessian_term {U V : E → ℝ} (hu : ConvexOn ℝ univ U) (hv : ConvexOn ℝ univ V)
    (su : ContDiff ℝ 2 U) (sv : ContDiff ℝ (⊤ : ENat) V) {δ : ℝ} (hd : 0 < δ)
    (x : E) (T : E →ₗ[ℝ] E) (ht : ∀ v, T (fderiv ℝ (gradient (fullPotential U V δ)) x v) = v)
    (w : E) : ⟪w,T w⟫ ≤ ⟪w,shiftedInverse (fderiv ℝ (gradient V) x).toLinearMap δ w⟫ := by
  let C := (fderiv ℝ (gradient V) x).toLinearMap
  let D : E →ₗ[ℝ] E := C + δ • LinearMap.id
  have sv' : ContDiff ℝ 2 V := sv.of_le (by simp)
  have hp : ∀ v, 0 ≤ ⟪C v,v⟫ := convex_hessian_nonneg hv sv' x
  have hs : D.IsSymmetric := by
    intro a b
    change ⟪C a + δ • a,b⟫ = ⟪a,C b + δ • b⟫
    rw [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
    exact congrArg (fun z => z + δ * ⟪a,b⟫) ((gradient_hessian_form (sv.contDiffAt (x := x))).1 a b)
  refine inverse_form_antitone D (fderiv ℝ (gradient (fullPotential U V δ)) x).toLinearMap
    _ T hs ?_ (shiftedInverse_apply hd hp) ht ?_ w
  · intro v
    change 0 ≤ ⟪C v + δ • v,v⟫
    rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
    exact add_nonneg (hp v) (by positivity)
  · intro v
    change ⟪C v + δ • v,v⟫ ≤ ⟪fderiv ℝ (gradient (fullPotential U V δ)) x v,v⟫
    rw [fullPotential_hessian su sv',add_assoc,inner_add_left (fderiv ℝ (gradient U) x v)]
    exact le_add_of_nonneg_left (convex_hessian_nonneg hu su x v)

end P21481
