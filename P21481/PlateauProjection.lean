import P21481.DyadicPlateau
import P21481.Views
open TopologicalSpace Metric Set Filter Topology
open scoped Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem plateau_projection {W : Submodule ℝ E} {P : ℝ → ℝ} {β : ℝ}
    (B : ℝ → Set E) (hP : AntitoneOn P (Ioi 0))
    (hd : ∀ n : ℤ, P (2 ^ n) = P 1)
    (hr : ∀ a b : ℝ, 0 < a → a ≤ b → (∀ t ∈ Icc a b, P t = P a) →
      a ^ (-β) • (W.orthogonalProjectionOnto '' B a) =
      b ^ (-β) • (W.orthogonalProjectionOnto '' B b))
    {v : ℝ} (hv : 0 < v) :
    W.orthogonalProjectionOnto '' B v =
      v ^ β • (W.orthogonalProjectionOnto '' B 1) := by
  have he (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :=
    hr a b ha hab (fun _ ht => (dyadic_plateau hP hd (ha.trans_le ht.1)).trans
      (dyadic_plateau hP hd ha).symm)
  have hs : v ^ (-β) • (W.orthogonalProjectionOnto '' B v) =
      (1:ℝ) ^ (-β) • (W.orthogonalProjectionOnto '' B 1) :=
    (le_total v 1).elim (he _ _ hv) (fun h => (he _ _ one_pos h).symm)
  rw [Real.one_rpow, one_smul, Real.rpow_neg hv.le] at hs
  rw [← hs, smul_inv_smul₀ (Real.rpow_pos_of_pos hv β).ne']

end P21481
