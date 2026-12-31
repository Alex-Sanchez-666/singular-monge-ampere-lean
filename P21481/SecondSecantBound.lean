import P21481.HomogeneousPairAE
import P21481.PolarUnit
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Second-order Taylor expansion at a single point, with no regularity
requirement on any punctured neighborhood. -/
def SecondExpansion (f : E → ℝ) (x p : E) (A : E →L[ℝ] E) : Prop :=
  A.toLinearMap.IsSymmetric ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ v in 𝓝 (0:E),
    |f (x+v) - f x - ⟪p,v⟫ - ⟪A v,v⟫ / 2| ≤ ε * ‖v‖^2

def SlopeExpansion (D : Set E) (f : E → ℝ) (x p : E) (A : E →L[ℝ] E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ v in 𝓝 (0:E), ∀ q ∈ slopes D f (x+v),
    ‖q - p - A v‖ ≤ ε * ‖v‖

theorem second_secant_bound {f : E → ℝ} {D : Set E} {A : E →L[ℝ] E}
    {x p q v w : E} {δ : ℝ} (hs : A.toLinearMap.IsSymmetric)
    (hq : q ∈ slopes D f (x+v)) (hw : x+(v+w) ∈ D)
    (h₁ : |f (x+v) - f x - ⟪p,v⟫ - ⟪A v,v⟫ / 2| ≤ δ * ‖v‖^2)
    (h₂ : |f (x+(v+w)) - f x - ⟪p,v+w⟫ - ⟪A (v+w),v+w⟫ / 2| ≤ δ * ‖v+w‖^2) :
    ⟪q-p-A v,w⟫ ≤ δ * (‖v‖^2 + ‖v+w‖^2) + ‖A‖ * ‖w‖^2 / 2 := by
  have h := hq _ hw
  rw [show x+(v+w)-(x+v) = w by abel] at h
  have ha : ⟪A w,v⟫ = ⟪A v,w⟫ := (hs w v).trans (real_inner_comm _ _)
  have hb : ⟪A w,w⟫ ≤ ‖A‖ * ‖w‖ * ‖w‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (A.le_opNorm w) (norm_nonneg w))
  have hu := (abs_le.mp h₂).2
  rw [map_add,inner_add_left,inner_add_right,inner_add_right,inner_add_right,ha] at hu
  rw [inner_sub_left,inner_sub_left]
  linarith only [h,(abs_le.mp h₁).1,hu,hb]

end P21481
