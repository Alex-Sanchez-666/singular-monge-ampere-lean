import P21481.SectionUniformBounds
import P21481.PackedVolumeLe
import P21481.DepthTiltSlopes
import P21481.BoundaryNormal
import P21481.CompactModulusSubsequence
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u ρ : E → ℝ} {D : Set E} {x z p : E} {r R : ℝ}


theorem section_polar_ball (hout : D ⊆ ball z R) (hx : x ∈ D)
    (hr : 0 < r) : ball (0:E) r ⊆ {q | ∀ y ∈ D, ⟪q,y-x⟫ ≤ r * (2*R)} := by
  intro q hq y hy
  have hd : ‖y-x‖ ≤ 2*R := by
    rw [← dist_eq_norm]
    linarith [dist_triangle_right y x z,mem_ball.mp (hout hy),mem_ball.mp (hout hx)]
  exact (real_inner_le_norm q _).trans
    (mul_le_mul (mem_ball_zero_iff.mp hq).le hd (norm_nonneg _) hr.le)

theorem section_polar_convex (D : Set E) (x : E) (t : ℝ) :
    Convex ℝ {q : E | ∀ y ∈ D, ⟪q,y-x⟫ ≤ t} := by
  intro p hp q hq a b ha hb he y hy
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hp y hy) ha)
    (mul_le_mul_of_nonneg_left (hq y hy) hb)).trans_eq (by rw [← add_mul,he,one_mul])

variable [FiniteDimensional ℝ E]

theorem section_polar_inradius (ho : IsOpen D) (hc : Convex ℝ D) (hx : x ∈ D)
    {t L : ℝ} (hL : 0 < L)
    (hb : ∀ q : E, (∀ y ∈ D, ⟪q,y-x⟫ ≤ t) → ‖q‖ < L) :
    ball x (t/L) ⊆ D := by
  intro y hy
  by_contra hn
  obtain ⟨n,hN,hn'⟩ := boundary_normal ho hc ⟨x,hx⟩ hn
  have hp := norm_pos_iff.mpr hn'
  let q := (L/‖n‖) • n
  have he : ‖q‖ = L := by
    unfold q
    rw [norm_smul,Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ hp.ne']
  apply (hb q _).ne he
  intro w hw
  have hq : ⟪q,w-y⟫ ≤ 0 := by
    unfold q
    rw [real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (hN w hw)
  have hi := real_inner_le_norm q (y-x)
  rw [he,← dist_eq_norm] at hi
  rw [inner_sub_right] at hq hi ⊢
  linarith [(lt_div_iff₀ hL).mp (mem_ball.mp hy)]
end P21481
