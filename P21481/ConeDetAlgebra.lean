import P21481.ConeRankBounds
open Set
open scoped RealInnerProductSpace
namespace P21481

theorem cone_det_algebra {n l a : ℕ} {H L A b δ : ℝ}
    (hl : l = a+n+2) (hb : 0 < b) (hδ : 0 < δ) (hL : 0 < L)
    (hh : H = L*b) (ha : A^l = L*b^(a+1)) :
    H^(l+n+1) / (A^l*b^(2+2*n)*δ*(δ^((l:ℝ)⁻¹))^n) =
      (L/δ^((l:ℝ)⁻¹))^(l+n) := by
  let t := δ^((l:ℝ)⁻¹)
  have ht : t^l = δ := Real.rpow_inv_natCast_pow hδ.le (by omega)
  have hp : 0 < t := Real.rpow_pos_of_pos hδ _
  have he : b^(l+n+1) = b^(a+1)*b^(2+2*n) := by rw [← pow_add]; congr 1; omega
  change H^(l+n+1) / (A^l*b^(2+2*n)*δ*t^n) = (L/t)^(l+n)
  rw [ha,hh,mul_pow,he,pow_succ L (l+n),div_pow,pow_add t,ht]
  field_simp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {e y : E} {W : Set V}

theorem cone_scale_power {a l n : ℕ} (hl : l = a+n+2)
    (ho : IsOpen W) (hc : Convex ℝ W) (h0 : 0 ∈ W) (hy : y ∈ sectionCone e W) :
    let δ := 1-gaugeSq W (sectionAngle V e y)
    (rayMono e l a y)^(l+n+1) / ((‖y‖^2)^l*⟪e,y⟫^(2+2*n)*δ*(δ^((l:ℝ)⁻¹))^n) =
      (coneScale e l a W y)^(l+n) := by
  intro δ
  have hd : 0 < δ := sub_pos.mpr ((gaugeSq_sublevel ho hc h0 _).mp hy.2)
  have hb := hy.1
  apply cone_det_algebra hl hb hd (show 0 < angularWeight e l a y from
    div_pos (rayMono_pos hb _ _) hb)
  · rw [angularWeight,div_mul_cancel₀ _ hb.ne']
  rw [angularWeight,rayMono,inv_pow,pow_succ]
  field_simp
  rw [pow_succ ⟪e,y⟫ a,mul_assoc]
end P21481
