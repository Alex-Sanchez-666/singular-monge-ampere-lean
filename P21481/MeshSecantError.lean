import P21481.SecondSecantBound
open Set
namespace P21481

/-- Sum the secant errors on a fine enough partition. Only the linear
part of the error survives refinement. -/
theorem mesh_secant_error {G : ℝ → ℝ} {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c)
    (h : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      G t - G s ≤ |t-s| * b + (t-s)^2 * c) : |G 1 - G 0| ≤ 2*b := by
  obtain ⟨n,hn⟩ := exists_nat_gt (c/b)
  have hn' : 0 < (n:ℝ) := (div_nonneg hc hb.le).trans_lt hn
  let d := (n:ℝ)⁻¹
  have hd : 0 < d := inv_pos.mpr hn'
  have hnd : (n:ℝ)*d = 1 := mul_inv_cancel₀ hn'.ne'
  have hd' : d*c ≤ b := by
    rw [show d*c = c/n by rw [div_eq_inv_mul]]
    exact (div_le_iff₀ hn').mpr (by linarith [(div_lt_iff₀ hb).mp hn])
  have hi (i : ℕ) (hle : i ≤ n) :
      |G (i*d) - G 0| ≤ (i:ℝ)*d*(2*b) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hmem (j : ℕ) (hj : j ≤ n) : (j:ℝ)*d ∈ Icc (0:ℝ) 1 :=
        ⟨by positivity,(mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hd.le).trans hnd.le⟩
      have hie := Nat.le_of_succ_le hle
      have h₁ := h _ (hmem i hie) _ (hmem _ hle)
      have h₂ := h _ (hmem _ hle) _ (hmem i hie)
      have he : ((i+1:ℕ):ℝ)*d - i*d = d := by push_cast; ring
      rw [he,abs_of_pos hd] at h₁
      rw [show (i:ℝ)*d - ((i+1:ℕ):ℝ)*d = -d by linarith,abs_neg,abs_of_pos hd,neg_sq] at h₂
      have hu := ih hie
      rw [abs_le] at hu ⊢
      push_cast at h₁ h₂ ⊢
      constructor <;> linarith [mul_le_mul_of_nonneg_left hd' hd.le]
  simpa only [hnd,one_mul] using hi n le_rfl
end P21481
