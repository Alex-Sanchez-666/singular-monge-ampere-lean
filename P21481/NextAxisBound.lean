import P21481.SpectralBounds
import P21481.PrincipalFrame
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {d : ℕ} {L M : E ≃ₗ[ℝ] E}

/-- Cancel growth in the first k axes against the determinant estimate. -/
theorem next_axis_bound (p : PrincipalFrame L d) (r : PrincipalFrame M d)
    (k : Fin d) {B C q : ℝ} (hb : 0 < B) (hc : 0 < C) (hq : 0 < q)
    (hn : ∀ i, p.l i ≤ B * r.l i)
    (hl : ∀ i < k, q * p.l i ≤ B * r.l i)
    (hv : volumeFactor M ≤ C * q^k.val * volumeFactor L) :
    r.l k ≤ C * B^(d-1) * p.l k := by
  let f := fun i => (if i ∈ Finset.Iio k then q else 1) * p.l i / r.l i
  have h (i) : 0 ≤ f i ∧ f i ≤ B := by
    have ht := p.pos i
    have hu := r.pos i
    unfold f
    constructor
    · split <;> positivity
    rw [div_le_iff₀ hu]
    split_ifs with hi
    · exact hl i (Finset.mem_Iio.mp hi)
    rw [one_mul]
    exact hn i
  have hp : 1 / C ≤ ∏ i, f i := by
    unfold f
    rw [Finset.prod_div_distrib,Finset.prod_mul_distrib,Fintype.prod_ite_mem,
      Finset.prod_const,Fin.card_Iio,← p.product,← r.product,
      div_le_div_iff₀ hc (volumeFactor_pos M),one_mul]
    convert hv using 1
    ring
  have ht := factor_lower_bound hb h hp k
  simp only [f,Finset.mem_Iio,lt_self_iff_false,ite_false,one_mul] at ht
  have hk := r.pos k
  field_simp at ht
  linarith

end P21481
