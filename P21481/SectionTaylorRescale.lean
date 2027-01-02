import P21481.SectionScaledLimit
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D A : Set E} {u f : E → ℝ} {x z p : E} {h r s R a b : ℝ}


theorem section_taylor_rescale {q t K B κ η y : ℝ}
    (ht : 0 < t) (hk : 0 < κ) (hK : 0 < K) (hB : 0 ≤ B)
    (hq : 0 ≤ q) (hs : q ≤ η*κ/((B+1)*K))
    (hd : κ*q^2 ≤ t*K*y^2) : t⁻¹ * (B*q^3) ≤ η*y^2 := by
  have h1 : B*q*K ≤ η*κ := by
    have hm := (le_div_iff₀ (by positivity : 0 < (B+1)*K)).mp hs
    linarith only [hm,mul_nonneg hq hK.le]
  rw [inv_mul_le_iff₀ ht]
  apply (mul_le_mul_iff_right₀ hk).mp
  calc
    _ = B*q*(κ*q^2) := by ring
    _ ≤ B*q*(t*K*y^2) := mul_le_mul_of_nonneg_left hd (by positivity)
    _ = B*q*K*(t*y^2) := by ring
    _ ≤ η*κ*(t*y^2) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := by ring
end P21481
