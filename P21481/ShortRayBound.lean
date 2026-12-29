import P21481.ContactDimension
open Set Metric Filter Topology
open scoped RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {D : Set E} {u : E → ℝ}

variable {d : ℕ}

omit [FiniteDimensional ℝ E] in
theorem short_ray_bound (hc : ConvexOn ℝ D u) (h0 : (0:E) ∈ D) (hu : u 0 = 0)
    {w p : E} (hw : ‖w‖ = 1) {r ε t : ℝ} (hr : 0 < r) (he : 0 < ε)
    (ht : 0 ≤ t) (ht' : ε^d*t ≤ 1) (hx : (r^d) • w ∈ D)
    (hp : p ∈ slopes D u ((r^d) • w)) (hsmall : ‖p‖ ≤ ε^2*r) :
    t • w ∈ tangentDomain d (ε*r) D ∧ tangentScale d (ε*r) u (t • w) ≤ ε*t := by
  have hs := hp 0 h0
  rw [hu,zero_sub,inner_neg_right,real_inner_smul_right] at hs
  have hi := (real_inner_le_norm p w).trans (by simpa [hw] using hsmall : ‖p‖*‖w‖ ≤ ε^2*r)
  have hb : u ((r^d) • w) ≤ r^d * (ε^2*r) := by
    linarith [mul_le_mul_of_nonneg_left hi (show 0 ≤ r^d by positivity)]
  have ha : 0 ≤ ε^d*t := by positivity
  have hsum : ε^d*t + (1-ε^d*t) = 1 := by ring
  have hD := hc.1 hx h0 ha (sub_nonneg.mpr ht') hsum
  have h := hc.2 hx h0 ha (sub_nonneg.mpr ht') hsum
  have heq : (ε*r)^d • (t • w) = (ε^d*t) • ((r^d) • w) := by
    rw [smul_smul,smul_smul,mul_pow,mul_right_comm]
  simp only [hu,smul_zero,add_zero,smul_eq_mul,mul_zero] at hD h
  change (ε*r)^d • (t • w) ∈ D ∧ u ((ε*r)^d • (t • w)) / ((ε*r)^d*(ε*r)) ≤ ε*t
  rw [heq,div_le_iff₀ (by positivity)]
  refine ⟨hD,h.trans ((mul_le_mul_of_nonneg_left hb ha).trans ?_)⟩
  rw [mul_pow]
  exact le_of_eq (by ring)
end P21481
