import P21481.RestrictedAxes
import P21481.ConeCorrection
import P21481.ConeWall
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] {d k : ℕ} {e : E} {b C η l v : ℝ}

theorem shear_contraction {L T S : E ≃ₗ[ℝ] E} (p : PrincipalFrame L d)
    {t : ℝ} (ht : 0 < t) (hp : ∀ x y : E, ⟪L y,T x⟫ = t*⟪y,x⟫)
    (i j : Fin d) (hij : i.val+1 = j.val) (he : e ∈ shortSpace p.v j.val)
    (hu : ‖e‖ = 1) {K : Set E} (P : ConeCorrection p.v j.val e b C K)
    (hb : 0 < b) (hC : 0 ≤ C) (hη : 0 < η) (hl : 0 < l) (hl' : l < 1)
    (hg : (4*b+C)*(p.l j/p.l i) ≤ l)
    (hS : ∀ x, S x = η • (x + (1-l) • P.A x))
    {x : E} (hx : ‖x‖ ≤ 4*b*⟪e,x⟫) :
    ‖T (S x)‖ ≤ (2*η*l)*‖T x‖ := by
  have hq := short_test_bound p hp j he hu x
  have hlong (m : Fin d) (hm : i < m) : ⟪p.v m,x+P.A x⟫ = 0 := by
    rw [inner_add_right,P.short m (by omega),add_neg_cancel]
  have h1 := long_rank_bound p ht hp i hlong
  have h2 : ‖x+P.A x‖ ≤ (4*b+C)*⟪e,x⟫ := by
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add hx (P.bound x hx))
  have h3 : ‖T (x+P.A x)‖ ≤ l * ‖T x‖ := by
    apply (h1.trans (mul_le_mul_of_nonneg_left h2 (div_pos ht (p.pos i)).le)).trans
    calc
      _ = ((4*b+C)/p.l i)*(t*⟪e,x⟫) := by ring
      _ ≤ ((4*b+C)/p.l i)*(p.l j*‖T x‖) :=
        mul_le_mul_of_nonneg_left hq (div_nonneg (by positivity) (p.pos i).le)
      _ = ((4*b+C)*(p.l j/p.l i))*‖T x‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hg (norm_nonneg _)
  have heq : x+(1-l) • P.A x = l • x + (1-l) • (x+P.A x) := by
    rw [smul_add,← add_assoc,← add_smul,show l+(1-l)=1 by ring,one_smul]
  rw [hS,heq,map_smul,map_add,map_smul,map_smul,norm_smul,Real.norm_of_nonneg hη.le]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) hη.le).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hl.le,Real.norm_of_nonneg (sub_nonneg.mpr hl'.le)]
  have h4 := mul_le_of_le_one_left (norm_nonneg (T (x+P.A x))) (show 1-l ≤ 1 by linarith)
  linarith [mul_le_mul_of_nonneg_left (h4.trans h3) hη.le]
end P21481
