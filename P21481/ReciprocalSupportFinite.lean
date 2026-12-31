import P21481.SupportDiffDirection
import P21481.DirectionCutoffIntegral
import P21481.GaugeCutoffMem
import P21481.HomogeneousPairAE
import P21481.PolarUnit
import P21481.SingularPolar
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem reciprocal_support_finite (μ : Measure E) [μ.IsAddHaarMeasure]
    (K : NonemptyCompacts E) {D : Set E} {G : E → ℝ} {d : ℕ}
    {w : E → ℝ≥0∞} {c : ℝ≥0∞}
    (ho : IsOpen D) (hc : ConvexOn ℝ D G) (hw : ∀ z ∉ D, w z = 0)
    (hm : (μ.withDensity w).map (gradient G) = c • singularRadialMeasure μ)
    (hd : D = interior {z | ∃ t : ℝ, 0 < t ∧ z ∈ t • (K:Set E)})
    (hg : ∀ z ∈ D, G z = gauge (K:Set E) z ^ (d+1))
    (he : ∀ t : ℝ, 0 < t → t • (K:Set E) =
      {z | (z,t^(d+1)) ∈ closure {p : E × ℝ | p.1 ∈ D ∧ G p.1 ≤ p.2}})
    (hp : 0 < c) (hk : μ.withDensity w (D ∩ (K:Set E)) ≠ ∞) :
    (∫⁻ θ, ENNReal.ofReal ((bodyGain K (θ:E) 0)⁻¹) ∂μ.toSphere) ≠ ∞ := by
  let H := fun x : E => (bodyGain K x 0)⁻¹
  have hH : Measurable H := (bodyGain_rank_continuous K 0).measurable.inv
  let A := {x | ‖x‖ < H (polarUnit x)}
  have hu : Measurable (polarUnit : E → E) := by unfold polarUnit; fun_prop
  have ha : MeasurableSet A := measurableSet_lt measurable_norm (hH.comp hu)
  have hle : ((μ.withDensity w).map (gradient G)) A ≤ μ.withDensity w (D ∩ (K:Set E)) := by
    rw [Measure.map_apply (gradient_measurable G) ha]
    apply measure_mono_ae
    filter_upwards [homogeneous_pair_ae μ K ho hc hw hm hd hg he,
      transport_pair_regular μ ho hc hw hm (support_convex_univ K)] with y hy hz ha'
    exact ⟨hz.1, gauge_cutoff_mem K hg he hz.1 hy.2.2.2.1 hy.2.2.2.2.2.1 ha'⟩
  rw [hm,Measure.smul_apply,smul_eq_mul] at hle
  have heq : singularRadialMeasure μ A =
      sphereFactor μ * ∫⁻ θ, ENNReal.ofReal ((bodyGain K (θ:E) 0)⁻¹) ∂μ.toSphere :=
    direction_cutoff_integral μ hH
  have hs : 0 < sphereFactor μ := ENNReal.ofReal_pos.mpr (density_constant_pos μ)
  intro ht
  rw [heq,ht,ENNReal.mul_top hs.ne',ENNReal.mul_top hp.ne'] at hle
  exact hk (top_unique hle)

end P21481
