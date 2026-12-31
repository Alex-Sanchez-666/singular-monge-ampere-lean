import P21481.PositiveRankDecomposition
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem spectral_bounds {A : E →L[ℝ] E} (hs : A.toLinearMap.IsSymmetric)
    (hn : ∀ v, 0 ≤ ⟪A v,v⟫) {B : ℝ} (hb : ‖A‖ ≤ B) :
    A.det = ∏ i, hs.eigenvalues rfl i ∧
    ∀ i, 0 ≤ hs.eigenvalues rfl i ∧ hs.eigenvalues rfl i ≤ B := by
  refine ⟨?_,?_⟩
  · simpa only [RCLike.ofReal_real_eq_id,id_eq] using hs.det_eq_prod_eigenvalues rfl
  intro i
  let b := hs.eigenvectorBasis rfl
  have he : A (b i) = (hs.eigenvalues rfl i : ℝ) • b i := hs.apply_eigenvectorBasis rfl i
  have h := hn (b i)
  rw [he,real_inner_smul_left,real_inner_self_eq_norm_sq,b.orthonormal.1 i,one_pow,mul_one] at h
  have hh := A.le_opNorm (b i)
  rw [he,norm_smul,b.orthonormal.1 i,mul_one,mul_one,Real.norm_of_nonneg h] at hh
  exact ⟨h,hh.trans hb⟩

theorem factor_lower_bound {d : ℕ} {f : Fin d → ℝ} {a B : ℝ} (hb : 0 < B)
    (h : ∀ i, 0 ≤ f i ∧ f i ≤ B) (hp : a ≤ ∏ i, f i) (i : Fin d) :
    a / B^(d-1) ≤ f i := by
  rw [div_le_iff₀ (by positivity)]
  refine hp.trans ?_
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)]
  apply mul_le_mul_of_nonneg_left _ (h i).1
  have ht := Finset.prod_le_prod₀ (s := Finset.univ.erase i) (f := f) (g := fun _ => B)
    (fun j _ => (h j).1) (fun j _ => (h j).2)
  simpa [Finset.prod_const,Finset.card_erase_of_mem] using ht

end P21481
