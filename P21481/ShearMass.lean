import P21481.ShearComparison
import P21481.VolumeFactor
import Mathlib.Analysis.InnerProductSpace.Adjoint
open Set MeasureTheory
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

theorem shear_mass (S : E ≃ₗ[ℝ] E) (b : E) (c : ℝ) {D G : Set E} {V : E → ℝ}
    (hG : IsOpen G) (hK : IsCompact (closure G))
    (hD : closure G ⊆ D) (hT : MapsTo S (closure G) D)
    (hc : ConvexOn ℝ D V) (hv : ContinuousOn V (closure G))
    (hi : ∀ x ∈ G, V x < V (S x) + ⟪b,x⟫ + c)
    (hb : ∀ x ∈ frontier G, V (S x) + ⟪b,x⟫ + c ≤ V x) :
    ENNReal.ofReal (volumeFactor S) * μ (slopeImage D V (S '' G)) ≤ μ (slopeImage D V G) := by
  let A := S.toLinearMap.adjoint
  have hin := shear_comparison S.toLinearMap A (fun p x => LinearMap.adjoint_inner_left S.toLinearMap x p)
    b c hG hK hD hT hc hv hi hb
  have h := shear_volume_comparison μ A b (slopeImage D V (S '' G)) _ hin
  let v := stdOrthonormalBasis ℝ E
  have ha : LinearMap.det A = LinearMap.det S.toLinearMap := by
    unfold A
    rw [← LinearMap.det_toMatrix v.toBasis,LinearMap.toMatrix_adjoint v v,
      Matrix.det_conjTranspose,LinearMap.det_toMatrix]
    simp
  rw [μ.addHaar_image_linearMap A,ha] at h
  exact h
end P21481
