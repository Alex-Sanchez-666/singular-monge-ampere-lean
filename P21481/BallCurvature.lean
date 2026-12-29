import P21481.SectionGeometry
import P21481.KernelBase
import P21481.JetOperations
open Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


theorem ball_positive_curvature : PositiveBoundaryCurvature (ball (0:E) 1) := by
  let ρ := fun z : E => (-3:ℝ) + 1 * kernelBase z
  have hs : ContDiff ℝ ∞ ρ := contDiff_const.add (contDiff_const.mul kernelBase_smooth)
  have hj (y v : E) : lineFirst ρ y v = 1*(2*⟪y,v⟫) ∧
      lineSecond ρ y v = 1*(2*‖v‖^2) :=
    jet_unique isOpen_univ (smooth_line_jet isOpen_univ hs.contDiffOn)
      (affine_jet (kernelBase_jet univ) (-3) 1) (fun _ _ => rfl) (mem_univ y) v
  have hf (z : E) (h : z ∈ frontier (ball (0:E) 1)) : ‖z‖ = 1 := by
    exact mem_sphere_zero_iff_norm.mp (frontier_ball_subset_sphere h)
  intro y hy
  refine ⟨ρ,hs.contDiffAt,Eventually.of_forall ?_,?_,?_⟩
  · intro z
    constructor
    · intro hz
      rw [mem_ball_zero_iff] at hz
      unfold ρ kernelBase
      nlinarith [norm_nonneg z]
    intro hz
    unfold ρ kernelBase
    rw [hf z hz]
    norm_num
  · intro he
    have hh := (hj y y).1
    rw [lineFirst,he,zero_apply,real_inner_self_eq_norm_sq,hf y hy] at hh
    norm_num at hh
  intro u hu _
  rw [(hj y u).2]
  positivity
end P21481
