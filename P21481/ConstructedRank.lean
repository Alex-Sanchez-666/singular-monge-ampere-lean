import P21481.SupportConjugate
import P21481.GradientSlope
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X : Set E} {H : E → ℝ} {F : E → E}

theorem strict_support_injective
    (hs : ∀ y ∈ X, ∀ z ∈ X, z ≠ y → H y + ⟪F y,z-y⟫ < H z) :
    InjOn F X := by
  intro y hy z hz he
  by_contra hn
  have h := hs y hy z hz (Ne.symm hn)
  have h' := hs z hz y hy hn
  rw [he,inner_sub_right] at h
  rw [inner_sub_right] at h'
  linarith

variable [FiniteDimensional ℝ E]

theorem constructed_dual (hB : Bornology.IsBounded X) (h0 : H 0 = 0)
    (hn : ∀ y ∈ X, 0 ≤ H y) (hr : MapsTo F X (ball 0 1))
    (hs : ∀ y ∈ X, F y ∈ slopes (insert 0 X) H y) :
    EqOn (dualBall (supportConjugate X H)) H X := by
  intro y hy
  obtain ⟨he,hp⟩ := support_conjugate_pair hB h0 hn hy (hs y hy)
  rw [dualBall_eq_of_slope (support_conjugate_convex hB h0 hn) (hr hy) hp,he,sub_sub_cancel]

theorem constructed_rank (ho : IsOpen X) (hB : Bornology.IsBounded X) (h0 : H 0 = 0)
    (hn : ∀ y ∈ X, 0 ≤ H y) (hr : MapsTo F X (ball 0 1))
    (hs : ∀ y ∈ X, F y ∈ slopes (insert 0 X) H y)
    (hd : ∀ y ∈ X, DifferentiableAt ℝ H y) :
    EqOn (gradient (dualBall (supportConjugate X H))) F X := by
  intro y hy
  have h : dualBall (supportConjugate X H) =ᶠ[nhds y] H :=
    Filter.eventuallyEq_of_mem (ho.mem_nhds hy) (constructed_dual hB h0 hn hr hs)
  have hdiff := (hd y hy).congr_of_eventuallyEq h
  have hp := (support_conjugate_pair hB h0 hn hy (hs y hy)).2
  exact gradient_eq_slope isOpen_univ (mem_univ y) hdiff
    (dualBall_slope (support_conjugate_convex hB h0 hn) (hr hy) hp)
end P21481
