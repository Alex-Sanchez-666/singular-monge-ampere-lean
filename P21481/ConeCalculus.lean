import P21481.ConeFactor
import P21481.AngularClosure
import P21481.AngularScale
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {e x y : E} {W : Set V}
variable {l a : ℕ} {f : V → ℝ} {D : V → V}

open scoped ContDiff
variable {k : V → ℝ} {τ : ℝ}

theorem conePotential_calculus (l : ℕ) (ha : 0 < a) (τ : ℝ)
    (he : ‖e‖ = 1) (ho : e ∈ Vᗮ)
    (hw : IsOpen W) (hc : Convex ℝ W) (h0 : 0 ∈ W) (hk : ContDiffOn ℝ ∞ k W)
    (hy : y ∈ sectionCone e W) :
    let w := sectionAngle V e y
    let g := coneFactor a τ k
    let F := angularRank e l a g (coneFactorD a τ k)
    HasFDerivAt (angularPotential e l a g) (innerSL ℝ (F y)) y ∧
      ‖F y‖^2 = (angularWeight e l a y)^2 *
        (((a:ℝ)+τ*k w)^2 + τ^2 * ‖gradient (angularIntegral a k) w‖^2 +
          4*(l:ℝ)*((l:ℝ)-a)*(⟪e,y⟫^2/‖y‖^2)*(g w)^2) := by
  intro w g F
  refine ⟨angularPotential_deriv l a hy.1 (coneFactor_deriv a τ hy.2 hw hc h0 hk),?_⟩
  unfold F g
  rw [angularRank_sq l a _ _ he ho hy.1,coneFactor_euler ha τ hy.2 hw hc h0 hk,
    coneFactorD,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]

theorem conePotential_sublevel {d : ℕ} (hd : 2*l = d+(a+1)) (hl : a ≤ l)
    (ha : 0 < a) (ht : 0 < τ) (he : ‖e‖ = 1) (ho : e ∈ Vᗮ)
    (hw : IsOpen W) (hc : Convex ℝ W) (h0 : 0 ∈ W) (hk : ContDiffOn ℝ ∞ k W)
    (hp : ∀ w ∈ W, 0 ≤ k w) (hb : ∀ M : ℝ, IsClosed {w ∈ W | k w ≤ M}) :
    let F := angularRank e l a (coneFactor a τ k) (coneFactorD a τ k)
    let X := rankSublevel (sectionCone e W) F
    (∀ z ∈ sectionCone e W, ∀ r : ℝ, 0 < r → F (r • z) = r^d • F z) ∧
      Bornology.IsBounded X ∧ closure X ⊆ insert 0 (sectionCone e W) := by
  intro F X
  have hpos : ∀ w ∈ W, 1 ≤ angularEuler a (coneFactor a τ k) (coneFactorD a τ k) w := by
    intro w h
    rw [coneFactor_euler ha τ h hw hc h0 hk]
    exact le_add_of_le_of_nonneg (by exact_mod_cast ha) (mul_nonneg ht.le (hp w h))
  refine ⟨fun z _ r hr => angularRank_scale (by omega) _ _ _ _ hr,
    angularSublevel_bounded hd he ho hl hpos, angularSublevel_closure hd he ho hl hpos ?_⟩
  intro M
  convert hb ((M-a)/τ) using 1
  ext w
  simp only [mem_ofPred_eq]
  apply and_congr_right
  intro h
  rw [coneFactor_euler ha τ h hw hc h0 hk,le_div_iff₀ ht]
  constructor <;> intro hi <;> linarith
end P21481
