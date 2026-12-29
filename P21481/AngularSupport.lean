import P21481.AngularStrict
import P21481.AngularGradient
import P21481.GradientSlope
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {e x y : E} {W : Set V}
variable {l a : ℕ} {f : V → ℝ} {D : V → V}

theorem angularRank_pair (l a : ℕ) (f : V → ℝ) (D : V → V) (hb : 0 < ⟪e,y⟫) :
    ⟪angularRank e l a f D y,y⟫ = (2*(l:ℝ)-a)*angularPotential e l a f y := by
  have hn := ray_ne_zero hb
  unfold angularRank
  dsimp only
  rw [real_inner_smul_left,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    angularTerm_pair a f D hb,angularWeight,angularPotential]
  field_simp
  ring

theorem angular_support (ha : 0 < a) (hl : a < l)
    (hp : ∀ w ∈ W, 0 < f w) (hc : ConcaveOn ℝ W (inverseRoot a f))
    (hw : IsOpen W) (hf : ∀ w ∈ W, HasFDerivAt f (innerSL ℝ (D w)) w)
    (hx : x ∈ sectionCone e W) (hy : y ∈ insert 0 (sectionCone e W)) (hne : y ≠ x) :
    angularPotential e l a f x + ⟪angularRank e l a f D x,y-x⟫ <
      angularPotential e l a f y := by
  rcases hy with rfl|hy
  · have h1 : (1:ℝ) < 2*(l:ℝ)-a := by
      have h2 : (a:ℝ)+1 ≤ l := by exact_mod_cast hl
      linarith [Nat.cast_nonneg (α:=ℝ) a]
    have h3 : 0 < angularPotential e l a f x := mul_pos (rayMono_pos hx.1 _ _) (hp _ hx.2)
    have hl' : 0 < l := by omega
    have hz : angularPotential e l a f 0 = 0 := by simp [angularPotential,rayMono,hl'.ne']
    rw [hz,zero_sub,inner_neg_right,angularRank_pair l a f D hx.1]
    linarith [mul_lt_mul_of_pos_right h1 h3]
  have h := angularPotential_strict e ha hl hp hc
  have hd := angularPotential_deriv l a hx.1 (hf _ hx.2)
  have hs := gradient_slope (sectionCone_open e hw) h.convexOn hx hd.differentiableAt
  have hg : HasGradientAt (angularPotential e l a f) (angularRank e l a f D x) x := hd
  rw [hg.gradient] at hs
  have hmid := hs _ (h.1 hx hy (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num))
  have hj := h.2 hx hy (Ne.symm hne) (by norm_num : (0:ℝ) < 1/2)
    (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  rw [inner_sub_right,inner_add_right,real_inner_smul_right,real_inner_smul_right] at hmid
  rw [inner_sub_right]
  simp only [smul_eq_mul] at hj
  linarith
end P21481
