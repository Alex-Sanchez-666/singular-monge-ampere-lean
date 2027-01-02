import P21481.DirCompetitor
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {K S : Set E} {h u : E → ℝ} {L : ℝ≥0}
variable [MeasurableSpace E] [BorelSpace E] (μ ν : Measure E)

variable [μ.IsAddHaarMeasure] [IsFiniteMeasure ν]

theorem dir_minimal_variation [Nontrivial E] (ho : IsOpen S)
    (hb : Bornology.IsBounded S) (hne : S.Nonempty) (hc : Convex ℝ S)
    (hbL : ∀ x ∈ closure S, ‖x‖ ≤ L)
    (hh : DirAdmissible μ (L+L) h)
    (hm : ∀ k, DirAdmissible μ (L+L) k → dirCost μ ν (closure S) h ≤ dirCost μ ν (closure S) k)
    (hν : ν Sᶜ = 0) (g : E → ℝ) (hg : ContinuousOn g (closure S))
    (A : Set E) (ha : IsCompact A) (hs : A ⊆ interior (closure S))
    (h0 : ∀ x ∈ closure S, x ∉ A → g x = 0)
    (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) :
    (∫ x, g x ∂ν) * t ≤ ∫ y,
      openConjugate (closure S) (fun x => dirPrimal (closure S) h x - t * g x) y -
      openConjugate (closure S) (dirPrimal (closure S) h) y ∂μ := by
  let K := closure S
  let v := dirPrimal K h
  let w := fun x => v x - t * g x
  let k := dirExcess K w
  have hk : IsCompact K := hb.isCompact_closure
  have hn : K.Nonempty := hne.closure
  have hv : ContinuousOn v K := dir_primal_continuous μ ho hb hc hne hh.1 hh.2.2
    hh.2.1.uniformContinuous
  have hz : ∀ x ∈ K, x ∉ interior K → v x = 0 := by
    intro x hx hx'
    exact dir_zero_trace μ ho hb hc hne hh.1 hh.2.2 hh.2.1.uniformContinuous
      ⟨hx,fun h => hx' (interior_mono subset_closure h)⟩
  have he := dir_excess_integrable μ hk hn hh.1 hh.2.2 hv hz
  have hw : ContinuousOn w K := hv.sub (continuousOn_const.mul hg)
  have hkt : DirAdmissible μ (L+L) k :=
    dir_competitor μ hk hn hbL hv hz he hg ha hs h0 (by rwa [abs_of_pos ht])
  have h1 := integral_mono he hh.2.2 (fun y => dir_excess_primal_le hk hh.1 y hn)
  have h2 := setIntegral_mono_on (μ:=ν)
    ((dir_primal_continuous μ ho hb hc hne hkt.1 hkt.2.2 hkt.2.1.uniformContinuous).integrableOn_compact hk)
    (hw.integrableOn_compact hk) hk.measurableSet
    (fun _ hx => dir_primal_excess_le hk hw hx)
  have h3 : (∫ x in K, w x ∂ν) = (∫ x in K, v x ∂ν) - t * ∫ x, g x ∂ν := by
    have hsν : ∀ᵐ x ∂ν, x ∈ K := (ae_iff.mpr hν : ∀ᵐ x ∂ν, x ∈ S).mono
      (fun _ hx => subset_closure hx)
    unfold w
    rw [integral_sub (hv.integrableOn_compact hk) ((hg.integrableOn_compact hk).const_mul t),
      integral_const_mul,Measure.restrict_eq_self_of_ae_mem hsν]
  have h4 : (∫ y, openConjugate K w y - openConjugate K v y ∂μ) =
      (∫ y, k y ∂μ) - ∫ y, dirExcess K v y ∂μ := by
    rw [← integral_sub hkt.2.2 he]
    apply integral_congr_ae
    filter_upwards with y
    simp only [k,dirExcess]
    ring
  change _ ≤ ∫ y, openConjugate K w y - openConjugate K v y ∂μ
  rw [h4]
  have h5 := hm k hkt
  unfold dirCost at h5
  change (∫ x in K, dirPrimal K k x ∂ν) ≤ ∫ x in K, w x ∂ν at h2
  change (∫ y, h y ∂μ) + (∫ x in K, v x ∂ν) ≤
    (∫ y, k y ∂μ) + ∫ x in K, dirPrimal K k x ∂ν at h5
  change (∫ y, dirExcess K v y ∂μ) ≤ ∫ y, h y ∂μ at h1
  linarith
end P21481
