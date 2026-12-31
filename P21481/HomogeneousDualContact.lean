import P21481.ClosedEpigraphDualBound
import P21481.PowerDualMax
import P21481.DualRadius
import P21481.SupportHessianSphere
import P21481.BallSupport
open TopologicalSpace Set Metric Filter Topology
open scoped RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem homogeneous_dual_contact (K : NonemptyCompacts E) {D : Set E} {G : E → ℝ} {d : ℕ}
    (hn : 0 < d) (hf : FiniteConjugate D G) (hne : D.Nonempty)
    (hd : D = interior {z | ∃ t : ℝ, 0 < t ∧ z ∈ t • (K:Set E)})
    (hg : ∀ z ∈ D, G z = gauge (K:Set E) z ^ (d+1))
    (he : ∀ t : ℝ, 0 < t → t • (K:Set E) =
      {z | (z,t^(d+1)) ∈ closure {p : E × ℝ | p.1 ∈ D ∧ G p.1 ≤ p.2}})
    {x Y : E} (hY : Y ∈ (K:Set E)) (hy : ⟪x,Y⟫ = bodyGain K x 0)
    (hh : 0 < bodyGain K x 0) :
    let a := dualRadius d (bodyGain K x 0)
    openConjugate D G x = a * bodyGain K x 0 - a^(d+1) ∧
    a • Y ∈ slopes univ (openConjugate D G) x := by
  intro a
  have ha : 0 < a := by unfold a dualRadius; positivity
  have hr : bodyGain K x 0 = (d+1:ℝ) * a^d := by
    unfold a dualRadius
    rw [Real.rpow_inv_natCast_pow (by positivity) hn.ne',mul_div_cancel₀ _ (by positivity)]
  have hm : a • Y ∈ a • (K:Set E) := ⟨Y,hY,rfl⟩
  rw [he a ha] at hm
  have hl (z : E) : ⟪a • Y,z⟫ - a^(d+1) ≤ openConjugate D G z :=
    closed_epigraph_dual_bound hf hm z
  have hv : openConjugate D G x = ⟪a • Y,x⟫ - a^(d+1) := by
    refine le_antisymm ?_ (hl x)
    let : Nonempty D := hne.to_subtype
    apply ciSup_le
    intro z
    have hmax (w : E) (hw : w ∈ (K:Set E)) : ⟪x,w⟫ ≤ bodyGain K x 0 := by
      rw [real_inner_comm]
      simpa using (bodyGain_greatest K x 0).2 ⟨w,hw,rfl⟩
    have hb := gauge_support_bound hmax
      (interior_subset (s := {w : E | ∃ t : ℝ, 0 < t ∧ w ∈ t • (K:Set E)}) (hd.subset z.property)) hh
    rw [inv_mul_le_iff₀ hh,real_inner_comm] at hb
    rw [real_inner_smul_left,real_inner_comm x Y,hy,hg _ z.property]
    linarith [power_dual_max hn ha (gauge_nonneg (s := (K:Set E)) (z:E)) hr]
  constructor
  · rw [hv,real_inner_smul_left,real_inner_comm x Y,hy]
  · intro z _
    rw [hv,inner_sub_right]
    linarith [hl z]

end P21481
