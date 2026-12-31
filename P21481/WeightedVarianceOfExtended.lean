import P21481.ConvexCollar
import P21481.ConvexLocalExtension
import P21481.VectorLocalExtension
import P21481.SecondExpansionLocal
import P21481.ExtendedVarianceBound
import P21481.WeightedVarianceOfCompact
import P21481.WeightedVarianceBound
import P21481.ClipCenter
import P21481.PositionFatou
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem compact_variance_of_extended (μ : Measure E)
    (h : ExtendedVarianceBound μ) : CompactVarianceBound μ := by
  intro D A w V Z B ha hc hn hs ho hv _ hw hwc hz he
  obtain ⟨K,hk,hkc,hi,hd⟩ := convex_collar ha hc ho hs
  have kn : K.Nonempty := ((hn.mono interior_subset).mono hi).mono interior_subset
  obtain ⟨F,L,hf,hL,ef⟩ := convex_local_extension hk hkc kn ho hd hv
  obtain ⟨U,M,hu,hM,eu⟩ := convex_local_extension hk hkc kn ho hd hwc.neg
  obtain ⟨G,N,hN,eg⟩ := vector_local_extension hk hd hz
  have hm : (μ.withDensity (fun x => ENNReal.ofReal (Real.exp (-U x)))).restrict A =
      (μ.withDensity w).restrict A := by
    rw [restrict_withDensity ha.measurableSet,restrict_withDensity ha.measurableSet]
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem ha.measurableSet] with x hx
    have ht : U x = -Real.log (w x).toReal := (eu x (hi hx)).self_of_nhds
    obtain ⟨hp,htop⟩ := hw x (hs hx)
    rw [ht,neg_neg,Real.exp_log (ENNReal.toReal_pos hp.ne' htop),ENNReal.ofReal_toReal htop]
  have hh := h A U F G B ha hc hn hu hf ⟨M,hM⟩ ⟨L,hL⟩ ⟨N,hN⟩
  rw [hm] at hh
  have ha' : ∀ᵐ y ∂(μ.withDensity w).restrict A, y ∈ A :=
    ae_restrict_mem ha.measurableSet
  refine Exists.elim (hh ?_) ?_
  · filter_upwards [ha',he] with y hy hy'
    obtain ⟨C,T,hc',hp,ht,hb⟩ := hy'
    have ey := ef y (hi hy)
    refine ⟨C,T,?_,hp,ht,?_⟩
    · rw [ey.gradient_eq]
      exact hc'.local_eq ey
    · simp only [ey.self_of_nhds,(eg y (hi hy)).fderiv_eq]
      exact hb
  · intro a hbound
    refine ⟨a,le_trans (le_of_eq (lintegral_congr_ae ?_)) hbound⟩
    filter_upwards [ha'] with y hy
    rw [(ef y (hi hy)).self_of_nhds,(eg y (hi hy)).self_of_nhds]

theorem weighted_variance_of_extended (μ : Measure E)
    (h : ExtendedVarianceBound μ) : WeightedVarianceBound μ :=
  weighted_variance_of_compact μ (compact_variance_of_extended μ h)

end P21481
