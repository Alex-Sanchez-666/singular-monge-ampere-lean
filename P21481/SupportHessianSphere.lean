import P21481.AERayWitness
import P21481.SecondExpansionOnRay
import P21481.RadialKernelOfContact
import P21481.SupportContactRay
import P21481.InverseHessiansAE
import P21481.SingularPolar
import P21481.HomogeneousPairAE
import P21481.PolarUnit
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open MeasureTheory TopologicalSpace
open scoped ENNReal

variable [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem support_hessian_sphere (μ : Measure E) [μ.IsAddHaarMeasure]
    (alex : AlexandrovExpansion μ) (K : NonemptyCompacts E) :
    let h := fun x => bodyGain K x 0
    ∀ᵐ θ : sphere (0:E) 1 ∂μ.toSphere,
      ∃ H : E →L[ℝ] E, SecondExpansion h (θ:E) (gradient h θ) H ∧
      H θ = 0 ∧ (∀ v, 0 ≤ ⟪H v,v⟫) ∧ gradient h θ ∈ (K:Set E) ∧
      ⟪(θ:E),gradient h θ⟫ = h θ := by
  intro h
  have hc : ConvexOn ℝ univ h := support_convex_univ K
  filter_upwards [ae_ray_witness μ ((alex _ _ isOpen_univ hc).and
    (ae_diff_convex_interior μ hc))] with θ hθ
  obtain ⟨r,hr,h₁,h₂⟩ := hθ
  obtain ⟨p,A,ha⟩ := h₁ (mem_univ _)
  have hs : SecondExpansion h (θ:E) p (r • A) :=
    second_expansion_on_ray hr (fun z => by simp [h,bodyGain_radial K z hr.le]) ha
  have hd : DifferentiableAt ℝ h (θ:E) := by
    have ht := support_diff_direction K hr (h₂ (by simp))
    rwa [inv_smul_smul₀ hr.ne'] at ht
  obtain ⟨Y,hy,he,hw⟩ := support_contact_ray K θ
  have hp : Y ∈ slopes univ h (θ:E) := by simpa using hw 1 one_pos
  have hY := gradient_eq_slope isOpen_univ (mem_univ _) hd hp
  rw [← hs.slope_eq isOpen_univ (mem_univ _) hp] at hs
  rw [hY]
  exact ⟨_,hs,radial_kernel_of_contact hs hw,hs.nonneg isOpen_univ (mem_univ _) hp,hy,he⟩

end P21481
