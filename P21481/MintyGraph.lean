import P21481.AlexandrovExpansion
import P21481.GradientSlope
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {D : Set E} {u : E → ℝ}

/-- Monotonicity of the subgradient graph controls its inverse after adding the identity. -/
theorem minty_distance {x z p q : E} (hx : x ∈ D) (hz : z ∈ D)
    (hp : p ∈ slopes D u x) (hq : q ∈ slopes D u z) :
    dist x z ≤ dist (x+p) (z+q) := by
  rw [dist_eq_norm,dist_eq_norm]
  by_cases h : x-z = 0
  · rw [h,norm_zero]; exact norm_nonneg _
  have hh := hp z hz
  rw [← neg_sub x z,inner_neg_right] at hh
  have hm : 0 ≤ ⟪p-q,x-z⟫ := by
    rw [inner_sub_left]
    linarith [hq x hx]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr h)
  refine le_trans ?_ (real_inner_le_norm (x+p-(z+q)) (x-z))
  rw [show x+p-(z+q) = x-z+(p-q) by abel,inner_add_left,real_inner_self_eq_norm_sq]
  nlinarith

def mintyDomain (D : Set E) (u : E → ℝ) : Set E :=
  {y | ∃ x ∈ D, ∃ p ∈ slopes D u x, y = x+p}

/-- No choice of an extension outside the rotated graph is needed. -/
theorem minty_inverse (D : Set E) (u : E → ℝ) :
    ∃ T : E → E, LipschitzOnWith 1 T (mintyDomain D u) ∧
      ∀ x ∈ D, ∀ p ∈ slopes D u x, T (x+p) = x := by
  classical
  let S := mintyDomain D u
  let T := fun y : E => if h : y ∈ S then Classical.choose h else (0:E)
  have hT (y : E) (hy : y ∈ S) :
      T y ∈ D ∧ ∃ p ∈ slopes D u (T y), y = T y+p := by
    simp only [T,dite_eq_left hy]
    exact Classical.choose_spec hy
  refine ⟨T,?_,?_⟩
  · rw [lipschitzOnWith_iff_dist_le_mul]
    intro y hy w hw
    obtain ⟨hx,p,hp,he⟩ := hT y hy
    obtain ⟨hz,q,hq,he'⟩ := hT w hw
    have h := minty_distance hx hz hp hq
    rw [← he,← he'] at h
    simpa using h
  intro x hx p hp
  obtain ⟨hz,q,hq,he⟩ := hT (x+p) ⟨x,hx,p,hp,rfl⟩
  have h := minty_distance hz hx hq hp
  rw [← he,dist_self] at h
  exact dist_le_zero.mp h
end P21481
