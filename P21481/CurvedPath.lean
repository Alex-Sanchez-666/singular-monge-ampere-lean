import P21481.CurvedSection
open Set Filter Topology
open scoped ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : Set E} {x y v : E}

theorem curved_path_positive {y u s v : E} {g p q : ℝ} {ρ : E → ℝ}
    (hg : 0 < g) (hv : v ≠ 0)
    (h1 : g • u + p • y = v)
    (h2 : (g • s + p • u) + (p • u + q • y) = 0)
    (hr : 0 < lineFirst ρ y y)
    (ht : ∀ z : E, z ≠ 0 → lineFirst ρ y z = 0 → 0 < lineSecond ρ y z)
    (hu : lineFirst ρ y u = 0)
    (hs : lineSecond ρ y u + lineFirst ρ y s = 0) :
    0 < g*q + p*p := by
  have h3 := congrArg (fderiv ℝ ρ y) h2
  unfold lineFirst at hu hr hs
  simp only [map_add,map_smul,smul_eq_mul,hu,mul_zero,zero_add,add_zero,map_zero] at h3
  have he : q*fderiv ℝ ρ y y = g*lineSecond ρ y u := by
    linarith only [h3,congrArg (g * ·) hs]
  by_cases h : u = 0
  · have hp : p ≠ 0 := by
      intro h'
      apply hv
      rw [← h1,h,h',smul_zero,zero_smul,add_zero]
    have hq : q = 0 := by
      simp only [h,lineSecond,map_zero,mul_zero] at he
      exact (mul_eq_zero.mp he).resolve_right hr.ne'
    rw [hq,mul_zero,zero_add,← sq]
    exact sq_pos_of_ne_zero hp
  have hq : 0 < q := pos_of_mul_pos_left (he.symm ▸ mul_pos hg (ht u h hu)) hr.le
  exact add_pos_of_pos_of_nonneg (mul_pos hg hq) (mul_self_nonneg _)
end P21481
