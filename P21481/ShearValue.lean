import P21481.ShearInterpolation
import P21481.Support
import P21481.Restriction
import P21481.ConeCorrection
import P21481.ConeWall
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] {d k : ℕ} {e : E} {b C η l v : ℝ}

theorem shear_value {D : Set E} {u : E → ℝ} (hc : ConvexOn ℝ D u)
    (hz : (0:E) ∈ D) (hu : u 0 = 0) {a : E} (hi : closedBall a 1 ⊆ sectionAt D u 1)
    {B : OrthonormalBasis (Fin d) ℝ E}
    (P : ConeCorrection B k e b C {z | a+z ∈ sectionAt D u v})
    (hb : 1 ≤ b) (hv : 2 < v) (he : 0 < η) (he' : η ≤ 1/2) (hs : η*C ≤ 1)
    (hl : 0 < l) (hl' : l < 1) (S : E ≃ₗ[ℝ] E)
    (hS : ∀ x, S x = η • (x + (1-l) • P.A x))
    {x : E} (hx : x ∈ closedCone b v e) (hxD : x ∈ D) (hSx : S x ∈ interior D) :
    tiltedValue u a (S x) ≤ tiltedValue u a x/2 + 1 + ⟪e,x⟫ := by
  have hn : (slopes D u (S x)).Nonempty := by
    rw [← slopes_restrict hc interior_subset (by simpa using hSx : S x ∈ interior (interior D))]
    exact slopes_nonempty isOpen_interior (hc.subset interior_subset hc.1.interior) hSx
  obtain ⟨y,hy⟩ := hn
  let m := ⟪y,S x⟫ - u (S x)
  have hym : y ∈ sectionAt D u m := by
    intro z hz'
    have hh := hy z hz'
    rw [inner_sub_right] at hh
    unfold m
    linarith
  have hm : 0 ≤ m := by simpa [hu] using hym 0 hz
  have hq : 0 ≤ ⟪e,x⟫ := by nlinarith [hx.1,norm_nonneg x]
  have hV := (norm_nonneg x).trans (tilted_norm hi x hxD)
  have hP : ⟪y-a,x⟫ ≤ tiltedValue u a x-1+m := by
    rw [inner_sub_left]
    unfold tiltedValue
    linarith [hym x hxD]
  have H (w : E) (hw : w ∈ sectionAt D u v) : ⟪w-a,P.A x⟫ ≤ C*⟪e,x⟫ :=
    P.support x hx.1 _ (by change a+(w-a) ∈ sectionAt D u v; simpa using hw)
  have ha := hi (mem_closedBall_self zero_le_one)
  have h := shear_scalar he he' hl hl' hb hs hv hq hx.2 hm hV hP
    (fun h => H y (sectionAt_mono h hym)) (fun h => interpolate_support ha hv h hym H)
  have heq : tiltedValue u a (S x) = 1+η*(⟪y-a,x⟫+(1-l)*⟪y-a,P.A x⟫)-m := by
    rw [← real_inner_smul_right,← inner_add_right,← real_inner_smul_right,← hS,inner_sub_left]
    unfold tiltedValue m
    ring
  rw [heq]
  exact h
end P21481
