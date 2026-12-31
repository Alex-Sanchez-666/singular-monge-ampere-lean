import P21481.WeightedVarianceBound
import P21481.HomogeneousBallOfFreeCenters
import P21481.SoftPositionEnergyAE
import P21481.SecondExpansionTraceEq
import P21481.TransportDirectionAE
import P21481.JointWeightFinite
import P21481.WeightedEnergyLe
import P21481.PositiveGaugePositionMem
import P21481.SoftErrorMeasurable
import P21481.HomogeneousBallOfSoftPosition
import P21481.SoftPositionTest
import P21481.AngularTraceAE
import Mathlib.Analysis.InnerProductSpace.Trace
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped Pointwise
variable [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

/-- The remaining variance input is the general open-domain inequality.
The variance proposition remains an explicit premise. -/
theorem homogeneous_ball_of_weighted_variance (μ : Measure E) [μ.IsAddHaarMeasure]
    (alex : AlexandrovExpansion μ) (K : NonemptyCompacts E) {D : Set E} {G : E → ℝ} {d : ℕ}
    {w : E → ℝ≥0∞} {c : ℝ≥0∞}
    (ho : IsOpen D) (hc : ConvexOn ℝ D G) (hw : ∀ z ∉ D, w z = 0)
    (hm : (μ.withDensity w).map (gradient G) = c • singularRadialMeasure μ)
    (hd : D = interior {z | ∃ t : ℝ, 0 < t ∧ z ∈ t • (K:Set E)})
    (hg : ∀ z ∈ D, G z = gauge (K:Set E) z ^ (d+1))
    (he : ∀ t : ℝ, 0 < t → t • (K:Set E) =
      {z | (z,t^(d+1)) ∈ closure {p : E × ℝ | p.1 ∈ D ∧ G p.1 ≤ p.2}})
    (hp : 0 < c) (hfin : c ≠ ∞) (hf : μ.withDensity w (D ∩ (K:Set E)) ≠ ∞)
    (bl : WeightedVarianceBound μ) (hwmeas : Measurable w)
    (hwpos : ∀ x ∈ D, 0 < w x ∧ w x ≠ ∞)
    (hwlog : ConcaveOn ℝ D (fun x => Real.log (w x).toReal))
    (hconj : FiniteConjugate D G) (hne : D.Nonempty)
    (hK : Convex ℝ (K:Set E)) (hn : 1 < d) (hk : Module.finrank ℝ E ≤ d) :
    Module.finrank ℝ E = d ∧ ∃ r : ℝ, 0 < r ∧ (K:Set E) = closedBall 0 r := by
  apply homogeneous_ball_of_free_centers μ alex K ho hc hw hm hd hg he hp hfin hf hK hn hk
  intro T _ htp _ ha b hb hbd
  let g := gauge (K:Set E)
  let u := fun y => polarUnit (gradient G y)
  let V := fun y => g y ^ b
  let W := fun y => ENNReal.ofReal (Real.exp (-(V y)))
  let S := fun y => bodyGain K (u y) 0 / (b * g y ^ b) * T (u y)
  have hb' : 0 < b := by linarith
  have hn' : 0 < d := by omega
  have hv := gauge_power_convex K ho hc hd hg he hb.le
  have hi := joint_weight_finite μ K ho hc hw hm hd hg he hn' hp hfin hf hb'
  obtain ⟨R,hR⟩ := K.isCompact.exists_bound_of_continuousOn
    (show ContinuousOn (fun y => y) (K:Set E) from continuousOn_id)
  obtain ⟨M,_,hM⟩ := soft_position_test K ho hc hd hg he
  let η := fun n : ℕ => (1:ℝ) / (n+1:ℝ)
  have hη (n : ℕ) : 0 < η n := by unfold η; positivity
  have ht : Tendsto η atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => mem_Ioi.mpr (hη n)⟩
  refine ⟨η,ENNReal.ofReal (R^2),hη,ht,ENNReal.ofReal_ne_top,?_⟩
  intro n
  let Z := fun y => (g y + η n)⁻¹ • y
  let err := fun y => ENNReal.ofReal (Real.exp (-(g y^b)) * softRadialError b (η n) (g y))
  let B := fun y => W y * ENNReal.ofReal (S y) + ENNReal.ofReal (R^2) * err y
  have herr : AEMeasurable err (μ.withDensity w) :=
    soft_error_measurable μ K ho hc hw hm hd hg he b (η n)
  have hsplit : (∫⁻ y, B y ∂μ.withDensity w) =
      (∫⁻ y, W y * ENNReal.ofReal (S y) ∂μ.withDensity w) +
      ENNReal.ofReal (R^2) * ∫⁻ y, err y ∂μ.withDensity w := by
    unfold B
    rw [lintegral_add_right' _ (show AEMeasurable (fun y => ENNReal.ofReal (R^2) * err y) (μ.withDensity w) from aemeasurable_const.mul herr),lintegral_const_mul'' _ herr]
  rw [← hsplit]
  apply bl D w V Z B ho hv hwmeas hw hwpos hwlog hi ⟨M,(hM _ (hη n)).1⟩ (hM _ (hη n)).2
  filter_upwards [soft_position_energy_ae μ alex K ho hc hw hm hd hg he hn' hconj hne hb (hη n),
    transport_direction_ae μ hm (P := fun x => ∃ H : E →L[ℝ] E, SecondExpansion (fun z => bodyGain K z 0) x (gradient (fun z => bodyGain K z 0) x) H ∧ T x = LinearMap.trace ℝ E H.toLinearMap) ha,transport_pair_regular μ ho hc hw hm (support_convex_univ K)]
    with y hy hty hreg
  obtain ⟨hr,hh,H,C,L,hH,hC,hpos,hL,htr⟩ := hy
  obtain ⟨H',hH',hT⟩ := hty
  refine ⟨C,L,hC,hpos,hL,?_⟩
  rw [htr,hH.trace_eq hH',← hT]
  have hs : 0 ≤ S y := mul_nonneg (div_nonneg hh.le
    (mul_pos hb' (Real.rpow_pos_of_pos hr _)).le) (htp _)
  have hz := hR _ (positive_gauge_position_mem K hg he hreg.1 hr)
  exact weighted_energy_le hr (hη n) hs (softRadialError_bound hb (hη n).le hr).1
    (norm_nonneg _) hz (Real.exp_pos _).le

end P21481
