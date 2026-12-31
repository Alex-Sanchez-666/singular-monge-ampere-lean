import P21481.DyadicGauge
open TopologicalSpace Metric Set Filter Topology
open scoped Pointwise RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem gauge_power_euler {D K : Set E} {G : E → ℝ} {d : ℕ}
    (ho : IsOpen D) (he : ∀ z ∈ D, G z = gauge K z ^ (d+1))
    {x y : E} (hy : y ∈ D) (hx : x ∈ slopes D G y) :
    ⟪x,y⟫ = (d+1:ℝ) * G y := by
  have hm : IsLocalMin (fun t : ℝ => t ^ (d+1) * G y - t * ⟪x,y⟫) 1 := by
    have ht : Continuous (fun t : ℝ => t • y) := by fun_prop
    have hd : ∀ᶠ t : ℝ in 𝓝 1, t • y ∈ D :=
      ht.continuousAt.eventually (ho.mem_nhds (by simpa using hy))
    filter_upwards [hd, Ioi_mem_nhds (show (0:ℝ) < 1 by norm_num)] with t hty ht0
    have h := hx _ hty
    rw [inner_sub_right,real_inner_smul_right,he _ hty,
      gauge_smul_of_nonneg (show 0 ≤ t from le_of_lt ht0),smul_eq_mul,mul_pow,← he _ hy] at h
    simp only [one_pow,one_mul]
    linarith
  have h := hm.hasDerivAt_eq_zero (((hasDerivAt_pow (d+1) (1:ℝ)).mul_const (G y)).sub
    ((hasDerivAt_id' (1:ℝ)).mul_const ⟪x,y⟫))
  simp only [Nat.cast_add,Nat.cast_one,one_pow,mul_one,one_mul] at h
  linarith

end P21481
