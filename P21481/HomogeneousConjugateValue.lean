import P21481.HomogeneousDualContact
import P21481.SupportHessianSphere
import P21481.BallSupport
open TopologicalSpace Set Metric Filter Topology
open scoped RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem homogeneous_conjugate_value (K : NonemptyCompacts E) {D : Set E} {G : E → ℝ} {d : ℕ}
    (hn : 0 < d) (hf : FiniteConjugate D G) (hne : D.Nonempty)
    (hd : D = interior {z | ∃ t : ℝ, 0 < t ∧ z ∈ t • (K:Set E)})
    (hg : ∀ z ∈ D, G z = gauge (K:Set E) z ^ (d+1))
    (he : ∀ t : ℝ, 0 < t → t • (K:Set E) =
      {z | (z,t^(d+1)) ∈ closure {p : E × ℝ | p.1 ∈ D ∧ G p.1 ≤ p.2}})
    {x : E} (hh : 0 < bodyGain K x 0) :
    openConjugate D G x = (d:ℝ) *
      (bodyGain K x 0 / (d+1:ℝ)) ^ (((d:ℝ)+1) / (d:ℝ)) := by
  obtain ⟨Y,hY,hy,_⟩ := support_contact_ray K x
  have h := (homogeneous_dual_contact K hn hf hne hd hg he hY hy hh).1
  let a := dualRadius d (bodyGain K x 0)
  have hp : 0 < bodyGain K x 0 / (d+1:ℝ) := by positivity
  have ha : a^d = bodyGain K x 0 / (d+1:ℝ) := Real.rpow_inv_natCast_pow hp.le hn.ne'
  have hu : (bodyGain K x 0 / (d+1:ℝ)) ^ (((d:ℝ)+1) / (d:ℝ)) = a^(d+1) := by
    unfold a dualRadius
    rw [← Real.rpow_mul_natCast hp.le]
    push_cast
    rw [div_eq_mul_inv ((d:ℝ)+1),mul_comm ((d:ℝ)+1)]
  rw [hu,h]
  change a * bodyGain K x 0 - a^(d+1) = _
  rw [pow_succ,ha]
  field_simp
  ring

end P21481
