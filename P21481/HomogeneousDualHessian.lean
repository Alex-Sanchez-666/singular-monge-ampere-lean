import P21481.HomogeneousDualContact
import P21481.DualSelectionChain
import P21481.SupportHessianSphere
import P21481.BallSupport
open TopologicalSpace Set Metric Filter Topology
open scoped RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

theorem homogeneous_dual_hessian (K : NonemptyCompacts E) {D : Set E} {G : E → ℝ} {d : ℕ}
    (hn : 0 < d) (hf : FiniteConjugate D G) (hne : D.Nonempty)
    (hd : D = interior {z | ∃ t : ℝ, 0 < t ∧ z ∈ t • (K:Set E)})
    (hg : ∀ z ∈ D, G z = gauge (K:Set E) z ^ (d+1))
    (he : ∀ t : ℝ, 0 < t → t • (K:Set E) =
      {z | (z,t^(d+1)) ∈ closure {p : E × ℝ | p.1 ∈ D ∧ G p.1 ≤ p.2}})
    {x y : E} {A B : E →L[ℝ] E}
    (hh : 0 < bodyGain K x 0)
    (hF : DifferentiableAt ℝ (fun z => bodyGain K z 0) x)
    (ha : SecondExpansion (fun z => bodyGain K z 0) x
      (gradient (fun z => bodyGain K z 0) x) A)
    (hb : SecondExpansion (openConjugate D G) x y B) :
    let Y := gradient (fun z => bodyGain K z 0) x
    let a := dualRadius d (bodyGain K x 0)
    ∀ v, B v = a • A v + (a / ((d:ℝ) * bodyGain K x 0) * ⟪Y,v⟫) • Y := by
  choose Y hY hy hs using support_contact_ray K
  have hsl (z : E) : Y z ∈ slopes univ (fun w => bodyGain K w 0) z := by
    simpa using hs z 1 one_pos
  have heq := gradient_eq_slope isOpen_univ (mem_univ _) hF (hsl x)
  dsimp only
  rw [heq] at ha ⊢
  refine dual_selection_chain (h := fun z => bodyGain K z 0) (d := d) hh hF ha hb hsl ?_
  filter_upwards [hF.continuousAt.eventually (Ioi_mem_nhds hh)] with z hz
  exact (homogeneous_dual_contact K hn hf hne hd hg he (hY z) (hy z) hz).2

end P21481
