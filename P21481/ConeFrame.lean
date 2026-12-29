import P21481.AxisProduct
open Set
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem cone_frame {n : ℕ} (hn : n < Module.finrank ℝ E) :
    ∃ (V : Submodule ℝ E) (e : E), Module.finrank ℝ V = n ∧ ‖e‖ = 1 ∧ e ∈ Vᗮ := by
  let b := stdOrthonormalBasis ℝ E
  let i : Fin (Module.finrank ℝ E) := ⟨n,hn⟩
  let u := Fin.castLEEmb hn.le
  let V := Submodule.span ℝ (range (b ∘ u))
  refine ⟨V,b i,?_,b.orthonormal.1 i,?_⟩
  · simpa using finrank_span_eq_card (b.orthonormal.linearIndependent.comp u u.injective)
  have ht : V ≤ LinearMap.ker (innerSL ℝ (b i)).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change ⟪b i,b (u j)⟫ = 0
    apply b.orthonormal.2
    intro h
    have he : n = j.val := congrArg Fin.val h
    exact j.isLt.ne he.symm
  exact (V.mem_orthogonal' (b i)).mpr fun _ hv => ht hv
end P21481
