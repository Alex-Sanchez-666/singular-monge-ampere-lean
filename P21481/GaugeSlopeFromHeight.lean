import P21481.AngularInverseAE
import P21481.RadialTrace
import P21481.GaugeUpdateEnergy
import P21481.SupportHessianSphere
import P21481.BallSupport
open TopologicalSpace Set Metric Filter Topology
open scoped RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem gauge_slope_from_height (K : NonemptyCompacts E) {D : Set E} {G : E → ℝ} {d : ℕ}
    (ho : IsOpen D)
    (hd : D = interior {z | ∃ t : ℝ, 0 < t ∧ z ∈ t • (K:Set E)})
    (hg : ∀ z ∈ D, G z = gauge (K:Set E) z ^ (d+1))
    (he : ∀ t : ℝ, 0 < t → t • (K:Set E) =
      {z | (z,t^(d+1)) ∈ closure {p : E × ℝ | p.1 ∈ D ∧ G p.1 ≤ p.2}})
    {y x : E} (hy : y ∈ D) (hp : 0 < gauge (K:Set E) y) (hx : x ∈ slopes D G y) :
    ((d+1:ℝ) * gauge (K:Set E) y ^ d)⁻¹ • x ∈ slopes D (gauge (K:Set E)) y := by
  obtain ⟨Y,hY,hyy,hm⟩ := gauge_level_contact he hp hy (hg _ hy) hx
  have hu := gauge_power_euler ho hg hy hx
  rw [hg y hy,pow_succ] at hu
  let a := (d+1:ℝ) * gauge (K:Set E) y ^ d
  have ha : 0 < a := by unfold a; positivity
  have hxy : ⟪x,y⟫ = a * gauge (K:Set E) y := by unfold a; linarith
  have he' : ⟪x,Y⟫ = a := by
    have h : ⟪x,y⟫ = gauge (K:Set E) y * ⟪x,Y⟫ :=
      (congrArg (fun z => ⟪x,z⟫) hyy).trans (real_inner_smul_right _ _ _)
    exact mul_left_cancel₀ hp.ne' (by linarith)
  intro z hz
  have hl := gauge_support_bound (fun w hw => (hm w hw).trans_eq he')
    (interior_subset (s := {w : E | ∃ t : ℝ, 0 < t ∧ w ∈ t • (K:Set E)})
      (hd.subset hz)) ha
  change _ + ⟪a⁻¹ • x,z-y⟫ ≤ _
  rw [real_inner_smul_left,inner_sub_right,hxy,mul_sub,inv_mul_cancel_left₀ ha.ne']
  linarith

end P21481
