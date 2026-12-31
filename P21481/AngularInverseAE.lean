import P21481.HomogeneousDualHessian
import P21481.SupportRayExpansion
import P21481.AngularNormalization
import P21481.SupportHessianSphere
import P21481.BallSupport
open TopologicalSpace Set Metric Filter Topology
open scoped RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open MeasureTheory
open scoped ENNReal
variable [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

/-- Inverse Hessian in support coordinates for almost every transported pair. -/
theorem angular_inverse_ae (μ : Measure E) [μ.IsAddHaarMeasure]
    (alex : AlexandrovExpansion μ) (K : NonemptyCompacts E) {D : Set E} {G : E → ℝ} {d : ℕ}
    {w : E → ℝ≥0∞} {c : ℝ≥0∞}
    (ho : IsOpen D) (hc : ConvexOn ℝ D G) (hw : ∀ z ∉ D, w z = 0)
    (hm : (μ.withDensity w).map (gradient G) = c • singularRadialMeasure μ)
    (hd : D = interior {z | ∃ t : ℝ, 0 < t ∧ z ∈ t • (K:Set E)})
    (hg : ∀ z ∈ D, G z = gauge (K:Set E) z ^ (d+1))
    (he : ∀ t : ℝ, 0 < t → t • (K:Set E) =
      {z | (z,t^(d+1)) ∈ closure {p : E × ℝ | p.1 ∈ D ∧ G p.1 ≤ p.2}})
    (hn : 0 < d) (hf : FiniteConjugate D G) (hne : D.Nonempty) :
    let h := fun x => bodyGain K x 0
    ∀ᵐ y ∂μ.withDensity w,
      let x := gradient G y
      let θ := polarUnit x
      let Y := gradient h θ
      let r := ‖x‖
      let ρ := gauge (K:Set E) y
      0 < r ∧ 0 < ρ ∧ 0 < h θ ∧ y = ρ • Y ∧ ⟪θ,Y⟫ = h θ ∧
      r = (d+1:ℝ) * ρ^d / h θ ∧
      ∃ A B H : E →L[ℝ] E, SecondExpansion G y x A ∧
        SecondExpansion (openConjugate D G) x y B ∧ SecondExpansion h θ Y H ∧
        (∀ v ≠ 0, 0 < ⟪A v,v⟫) ∧ (∀ v, A (B v) = v) ∧ (∀ v, B (A v) = v) ∧
        H θ = 0 ∧ ∀ v, B v = (ρ/r) • (H v + ((1 / ((d:ℝ)*h θ)) * ⟪Y,v⟫) • Y) := by
  intro h
  have ha : (μ.withDensity w).map (gradient G) ≪ μ := by
    rw [hm]
    exact (show c • singularRadialMeasure μ ≪ singularRadialMeasure μ from
      fun s hs => by rw [Measure.smul_apply,hs,smul_zero]).trans
        (withDensity_absolutelyContinuous _ _)
  have hK : ConvexOn ℝ univ h := support_convex_univ K
  filter_upwards [homogeneous_pair_ae μ K ho hc hw hm hd hg he,
    inverse_hessians_ae μ alex ho hc hw hm hf hne,
    transport_pair_regular μ ho hc hw hm hK,
    ae_of_ae_map (gradient_measurable G).aemeasurable (ha.ae_le (alex _ _ isOpen_univ hK))]
    with y hy hi ht hu
  obtain ⟨hr,_,hp,hh,hyY,heq,_⟩ := hy
  obtain ⟨A,B,hA,hB,hba,hab,hpos,_⟩ := hi
  obtain ⟨p,L,hL⟩ := hu (mem_univ _)
  have hx := ht.2.2.2.1
  have hdiff := ht.2.2.2.2
  obtain ⟨hY,hpY,hH,hzero,hs⟩ := support_ray_expansion K hx hdiff hL
  refine ⟨hr,hp,hh,hyY,hs,heq,A,B,‖gradient G y‖ • L,hA,hB,hH,hpos,hab,hba,hzero,?_⟩
  have hval : h (gradient G y) = ‖gradient G y‖ * h (polarUnit (gradient G y)) := by
    have hu' := bodyGain_radial K (polarUnit (gradient G y)) hr.le 0
    rw [polarUnit_recover,sub_zero] at hu'
    exact hu'
  have hpos' : 0 < h (gradient G y) := hval.trans_gt (mul_pos hr hh)
  have hlin : p = gradient h (gradient G y) := hpY.trans hY.symm
  rw [hlin] at hL
  have hbi := homogeneous_dual_hessian K hn hf hne hd hg he hpos' hdiff hL hB
  dsimp only at hbi
  unfold h at hval
  rw [hval,hY] at hbi
  exact angular_normalization hn hr hh hp heq _ L B hbi

end P21481
