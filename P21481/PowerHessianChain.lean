import P21481.LocalSlopeSelectionDerivative
import P21481.AngularInverseAE
import P21481.RadialTrace
import P21481.GaugeUpdateEnergy
import P21481.SupportHessianSphere
import P21481.BallSupport
open TopologicalSpace Set Metric Filter Topology
open scoped RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

theorem power_hessian_chain {D : Set E} {G V : E → ℝ} {y x z : E}
    {A C : E →L[ℝ] E} {a : ℝ} (ho : IsOpen D) (hy : y ∈ D)
    (hc : ConvexOn ℝ D G) (hp : 0 < G y) (hd : DifferentiableAt ℝ G y)
    (hx : gradient G y = x)
    (hA : SecondExpansion G y x A) (hC : SecondExpansion V y z C)
    (hs : ∀ u ∈ D, 0 < G u → ∀ p ∈ slopes D G u,
      (a * G u ^ (a-1)) • p ∈ slopes D V u) :
    ∀ v, C v = (a * G y ^ (a-1)) •
      (A v + ((a-1) / G y * ⟪x,v⟫) • x) := by
  classical
  have hsel (u : E) : ∃ p, u ∈ D → p ∈ slopes D G u := by
    by_cases hu : u ∈ D
    · obtain ⟨p,hp'⟩ := slopes_nonempty ho hc hu
      exact ⟨p,fun _ => hp'⟩
    exact ⟨0,fun h => (hu h).elim⟩
  choose X hX using hsel
  have h1 := local_slope_selection_derivative ho hy hA (Y := X)
    (by filter_upwards [ho.mem_nhds hy] with u hu using hX u hu)
  have h2 := local_slope_selection_derivative ho hy hC
    (Y := fun u => (a * G u ^ (a-1)) • X u) (by
      filter_upwards [ho.mem_nhds hy,hd.continuousAt.eventually (Ioi_mem_nhds hp)] with u hu hpu
      exact hs _ hu hpu _ (hX u hu))
  have he := hA.slope_eq ho hy (hX y hy)
  have h3 := (((hd.hasGradientAt.hasFDerivAt.rpow_const (p := a-1)
    (Or.inl hp.ne')).const_mul a).smul h1)
  have h4 := h2.unique h3
  intro v
  rw [h4,smul_add,smul_smul]
  simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,
    smul_eq_mul,hx,he,InnerProductSpace.toDual_apply_apply]
  rw [smul_smul,Real.rpow_sub hp (a-1) 1,Real.rpow_one]
  congr 2
  field_simp

end P21481
