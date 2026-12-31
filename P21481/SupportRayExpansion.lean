import P21481.SupportHessianSphere
import P21481.BallSupport
open TopologicalSpace Set Metric Filter Topology
open scoped RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

theorem support_ray_expansion (K : NonemptyCompacts E) {x : E} {p : E} {A : E →L[ℝ] E}
    (hx : x ≠ 0) (hd : DifferentiableAt ℝ (fun z => bodyGain K z 0) x)
    (ha : SecondExpansion (fun z => bodyGain K z 0) x p A) :
    let h := fun z => bodyGain K z 0
    let θ := polarUnit x
    let Y := gradient h θ
    gradient h x = Y ∧ p = Y ∧
      SecondExpansion h θ Y (‖x‖ • A) ∧ (‖x‖ • A) θ = 0 ∧ ⟪θ,Y⟫ = h θ := by
  intro h θ Y
  have hr := norm_pos_iff.mpr hx
  obtain ⟨z,_,he,hz⟩ := support_contact_ray K θ
  have h₁ : z ∈ slopes univ h θ := by simpa using hz 1 one_pos
  have h₂ : z ∈ slopes univ h x := by
    simpa only [θ,polarUnit_recover] using hz ‖x‖ hr
  have hY : Y = z := gradient_eq_slope isOpen_univ (mem_univ _)
    (support_diff_direction K hr hd) h₁
  have hp := ha.slope_eq isOpen_univ (mem_univ _) h₂
  have hs : SecondExpansion h θ z (‖x‖ • A) := by
    refine second_expansion_on_ray hr (fun w => by simp [h,bodyGain_radial K w hr.le]) ?_
    rw [show ‖x‖ • θ = x from polarUnit_recover x,hp]
    exact ha
  rw [hY]
  exact ⟨gradient_eq_slope isOpen_univ (mem_univ _) hd h₂,hp.symm,hs,
    radial_kernel_of_contact hs hz,he⟩

end P21481
