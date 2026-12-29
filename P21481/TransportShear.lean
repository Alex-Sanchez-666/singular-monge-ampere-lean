import P21481.VolumeFactor
open Set
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem transport_shear (T S : E ≃ₗ[ℝ] E) (G : Set E) :
    ∃ A : E ≃ₗ[ℝ] E, volumeFactor A = volumeFactor S ∧
      A '' (T '' G) = T '' (S '' G) ∧ ∀ x, A (T x) = T (S x) := by
  let A := (T.symm.trans S).trans T
  have he (x : E) : A (T x) = T (S x) := by simp [A]
  refine ⟨A,?_,?_,he⟩
  · exact congrArg abs (LinearMap.det_conj S.toLinearMap T)
  rw [image_image,image_image]
  simp only [he]
end P21481
