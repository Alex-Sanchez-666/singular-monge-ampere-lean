import P21481.SchauderMatrix
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

variable (L : (E →L[ℝ] E) →L[ℝ] ℝ)

/-- The inverse has contraction equal to the dimension, even if L
has a nontrivial skew part. -/
theorem schMatrix_trace (B : E →L[ℝ] E)
    (hs : ∀ v w, ⟪B v,w⟫ = ⟪v,B w⟫)
    (hi : ∀ v, schMatrix L (B v) = v) :
    L B = (Module.finrank ℝ E : ℝ) := by
  let b := stdOrthonormalBasis ℝ E
  have h₁ : (∑ i, schRank (b i) (B (b i))) = B := by
    ext v
    simp only [sum_apply,schRank_apply]
    simpa only [map_sum,map_smul] using congrArg B (b.sum_repr' v)
  have h₂ : (∑ i, schRank (B (b i)) (b i)) = B := by
    ext v
    simp only [sum_apply,schRank_apply,hs]
    exact b.sum_repr' (B v)
  have h (i : Fin (Module.finrank ℝ E)) :
      L (schRank (B (b i)) (b i)) + L (schRank (b i) (B (b i))) = 2 := by
    have hh := schMatrix_inner L (B (b i)) (b i)
    rw [hi,real_inner_self_eq_norm_sq,b.orthonormal.norm_eq_one] at hh
    linarith
  have ht := Finset.sum_congr (rfl : Finset.univ = (Finset.univ : Finset (Fin (Module.finrank ℝ E))))
    (fun i _ => h i)
  rw [Finset.sum_add_distrib,← map_sum,← map_sum,h₂,h₁] at ht
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  linarith

end P21481
