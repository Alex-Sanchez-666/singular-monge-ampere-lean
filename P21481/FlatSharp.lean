import P21481.FlatExponent
import P21481.RayRealization
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {X : Set E} {m y z x : E} {s a r : ℝ}

variable {e : E}

theorem flat_projection_lower {d j l k : ℕ} (hl : l+j = d) (hk : k+2*j = d)
    (hk' : 0 < k) (he : ‖e‖ = 1) (hn : -e ∈ outerNormals X 0)
    (hb : 0 < ⟪e,y⟫) (hp : (‖y‖^2)^l ≤ ⟪e,y⟫^k) :
    ‖y‖ ^ flatExponent d j ≤
      ‖(Submodule.span ℝ (outerNormals X 0)).orthogonalProjectionOnto y‖ := by
  let K := Submodule.span ℝ (outerNormals X 0)
  have hi : e ∈ K := by
    simpa using K.neg_mem (show -e ∈ K from Submodule.subset_span hn)
  have hq : ⟪e,y⟫ ≤ ‖K.orthogonalProjectionOnto y‖ := by
    rw [real_inner_comm,← K.inner_orthogonalProjectionOnto_eq_of_mem_right ⟨e,hi⟩ y]
    exact (real_inner_le_norm _ _).trans (by simp [he])
  apply le_trans _ hq
  apply le_of_pow_le_pow_left₀ hk'.ne' hb.le
  have heq : flatExponent d j * k = ((2*l:ℕ):ℝ) := by
    have hk0 : (0:ℝ) < k := by exact_mod_cast hk'
    have hk1 : (k:ℝ) + 2*j = d := by exact_mod_cast hk
    have hl1 : (l:ℝ) + j = d := by exact_mod_cast hl
    rw [flatExponent,show (d:ℝ)-2*j = k by linarith,div_mul_cancel₀ _ hk0.ne']
    push_cast
    linarith
  rw [← Real.rpow_mul_natCast (norm_nonneg _),heq,Real.rpow_natCast,pow_mul]
  exact hp

theorem ray_flat_lower {a : ℕ} (ha : 0 < a) (he : ‖e‖ = 1) (hy : y ∈ rayDomain e a) :
    ‖y‖ ^ flatExponent (a+3) 1 ≤
      ‖(Submodule.span ℝ (outerNormals (rayDomain e a) 0)).orthogonalProjectionOnto y‖ := by
  apply flat_projection_lower (l:=a+2) (k:=a+1) (by omega) (by omega) (by omega) he _ hy.1
  · exact (rayDomain_lower ha he hy.1).trans
      (mul_le_of_le_one_left (pow_nonneg hy.1.le _) hy.2.le)
  intro z hz
  rw [sub_zero,inner_neg_left]
  exact neg_nonpos.mpr hz.1.le
end P21481
