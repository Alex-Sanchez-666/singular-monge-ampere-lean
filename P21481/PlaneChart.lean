import P21481.NormalizedAlternatives
import P21481.SingletonPoint
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {f : E → ℝ}

def planeChart (e w : E) (z : ℝ × ℝ) : E := z.1 • e + z.2 • w

def planeGradient (f : E → ℝ) (e w v : E) (z : ℝ × ℝ) :=
  ⟪gradient f (planeChart e w z),v⟫

theorem plane_gradient_support (hc : ConvexOn ℝ univ f) (hd : Differentiable ℝ f)
    (e w : E) (x y u v : ℝ) :
    f (planeChart e w (x,y)) + planeGradient f e w e (x,y)*(u-x) +
      planeGradient f e w w (x,y)*(v-y) ≤ f (planeChart e w (u,v)) := by
  have h := gradient_slope isOpen_univ hc (mem_univ (planeChart e w (x,y)))
    (hd _) (planeChart e w (u,v)) (mem_univ _)
  have he : planeChart e w (u,v) - planeChart e w (x,y) = (u-x) • e + (v-y) • w := by
    simp only [planeChart,sub_smul]
    abel
  rw [he,inner_add_right,real_inner_smul_right,real_inner_smul_right] at h
  unfold planeGradient
  linarith only [h]

theorem plane_gradient_continuous (hc : ConvexOn ℝ univ f) (hd : Differentiable ℝ f)
    (e w v : E) : Continuous (planeGradient f e w v) := by
  have hg : Continuous (gradient f) := by
    apply continuousOn_univ.mp
    apply continuous_gradient_singletons isOpen_univ hc (subset_refl _)
    intro x hx
    refine ⟨gradient f x,Set.ext fun p => ?_⟩
    constructor
    · exact fun hp => (gradient_eq_slope isOpen_univ hx (hd x) hp).symm
    intro hp
    rw [Set.mem_singleton_iff.mp hp]
    exact gradient_slope isOpen_univ hc hx (hd x)
  have h : Continuous (planeChart e w) := by unfold planeChart; fun_prop
  exact (hg.comp h).inner continuous_const

end
end P21481
