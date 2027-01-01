import P21481.NestedAxes
import P21481.NextAxisBound
open Set Metric
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {d : ℕ} [NeZero d] {L M : E ≃ₗ[ℝ] E}

theorem nested_axis_contraction (p : PrincipalFrame L d) (r : PrincipalFrame M d)
    (k : Fin d) (hk : 0 < k) {B C q : ℝ} (hb : 0 < B) (hc : 0 < C) (hq : 0 < q)
    {K S : Set E} {a b : E} (hi : closedBall a 1 ⊆ L ⁻¹' K) (hn : K ⊆ S)
    (ho : M ⁻¹' S ⊆ closedBall b B)
    (hl : ∀ i < k, q * p.l i ≤ B * r.l i)
    (hv : volumeFactor M ≤ C * q^k.val * volumeFactor L)
    (hbig : 2 * (C * B^(d-1)) * B ≤ q) :
    r.l k / r.l 0 ≤ (p.l k / p.l 0) / 2 := by
  have h := next_axis_bound p r k hb hc hq (nested_axes p r hb.le hi hn ho) hl hv
  have ht := (mul_le_mul_of_nonneg_right hbig (p.pos 0).le).trans (hl 0 hk)
  have h0 : 2 * (C * B^(d-1)) * p.l 0 ≤ r.l 0 := by
    apply le_of_mul_le_mul_left _ hb
    linarith
  rw [div_le_iff₀ (r.pos 0)]
  calc
    _ ≤ C * B^(d-1) * p.l k := h
    _ = p.l k / p.l 0 / 2 * (2 * (C * B^(d-1)) * p.l 0) := by
      have := p.pos 0
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h0 (half_pos (div_pos (p.pos k) (p.pos 0))).le

end P21481
