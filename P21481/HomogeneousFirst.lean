import P21481.HomogeneousHessian
open Set Filter Topology
open scoped ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : Set E} {x y v : E}

theorem homogeneous_first {f : E → ℝ} (hs : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ f z)
    (hh : ∀ z, ∀ r : ℝ, 0 < r → f (r • z) = r^2*f z)
    (x v : E) {r : ℝ} (hr : 0 < r) :
    lineFirst f (r • x) v = r*lineFirst f x v := by
  by_cases hd : DifferentiableAt ℝ f x
  · have hd' : DifferentiableAt ℝ f (r • x) := by
      by_cases hx : x = 0
      · simpa [hx] using hd
      exact (hs _ (smul_ne_zero hr.ne' hx)).differentiableAt (by simp)
    have hj (y u : E) (hy : DifferentiableAt ℝ f y) :
        HasDerivAt (fun t : ℝ => f (y+t • u)) (lineFirst f y u) 0 := by
      have hv : HasDerivAt (fun t : ℝ => y+t • u) u 0 := by
        simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add y
      exact hy.hasFDerivAt.comp_hasDerivAt_of_eq 0 hv (by simp)
    have h := (hj _ (r • v) hd').unique (((hj x v hd).const_mul (r^2)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => by
        change f (r • x+t • r • v) = r^2*f (x+t • v)
        rw [← hh _ _ hr,smul_add,smul_comm r t]))
    unfold lineFirst at *
    rw [map_smul,smul_eq_mul] at h
    apply mul_left_cancel₀ hr.ne'
    linarith only [h]
  have hx : x = 0 := by
    by_contra hn
    exact hd ((hs _ hn).differentiableAt (by simp))
  subst x
  simp [lineFirst,fderiv_zero_of_not_differentiableAt hd]
end P21481
