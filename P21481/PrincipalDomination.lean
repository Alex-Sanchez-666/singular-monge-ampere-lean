import P21481.AxisNorm
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ}

theorem principal_domination (v : OrthonormalBasis (Fin d) ℝ E)
    (w : ℕ → OrthonormalBasis (Fin d) ℝ E) (l : ℕ → Fin d → ℝ)
    (D : ℕ → E →L[ℝ] E) (Q : E →L[ℝ] E)
    (hD : Tendsto D atTop (𝓝 Q)) (ha : ∀ n i, D n (v i) = l n i • w n i) :
    ∀ᶠ n in atTop, ∀ x, ‖Q x‖ ≤ 2 * ‖D n x‖ := by
  have ht (x : E) : Tendsto (fun n => ‖D n x‖) atTop (𝓝 ‖Q x‖) :=
    (((show Continuous (fun S : E →L[ℝ] E => S x) by fun_prop).tendsto Q).comp hD).norm
  have he (n : ℕ) (x : E) : ‖D n x‖ ^ 2 =
      ∑ i, (‖D n (v i)‖ * ⟪v i,x⟫)^2 := by
    rw [show ‖D n x‖ ^ 2 = ∑ i, (l n i * ⟪v i,x⟫)^2 from
      axis_norm_sq (A:=(D n).toLinearMap) (v:=v) (w:=w n) (l:=l n) (ha n) x]
    apply Finset.sum_congr rfl
    intro i _
    rw [ha,norm_smul,Real.norm_eq_abs,(w n).orthonormal.1,mul_one,mul_pow,mul_pow,sq_abs]
  have hq (x : E) : ‖Q x‖ ^ 2 = ∑ i, (‖Q (v i)‖ * ⟪v i,x⟫)^2 := by
    apply tendsto_nhds_unique ((ht x).pow 2)
    simp_rw [he]
    exact tendsto_finsetSum _ fun i _ => ((ht (v i)).mul tendsto_const_nhds).pow 2
  have hall : ∀ᶠ n in atTop, ∀ i, ‖Q (v i)‖ ≤ 2 * ‖D n (v i)‖ := by
    apply eventually_all.mpr
    intro i
    rcases (norm_nonneg (Q (v i))).eq_or_lt with h|h
    · exact Eventually.of_forall fun n => h ▸ (by positivity : 0 ≤ 2 * ‖D n (v i)‖)
    filter_upwards [(ht (v i)).eventually (Ioi_mem_nhds (show ‖Q (v i)‖ / 2 < ‖Q (v i)‖ by linarith))]
      with n hn
    change ‖Q (v i)‖ / 2 < ‖D n (v i)‖ at hn
    linarith
  filter_upwards [hall] with n hn
  intro x
  apply le_of_sq_le_sq _ (by positivity)
  rw [hq,mul_pow,he,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_pow,mul_pow,← mul_assoc,← mul_pow (2:ℝ) ‖D n (v i)‖]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hn i) 2) (sq_nonneg _)
end P21481
