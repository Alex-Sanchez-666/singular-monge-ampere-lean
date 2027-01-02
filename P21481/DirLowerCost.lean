import P21481.DirFatou
import P21481.DirCost
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {K S : Set E} {h u : E → ℝ} {L : ℝ≥0}
variable [MeasurableSpace E] [BorelSpace E] (μ ν : Measure E)
variable [μ.IsAddHaarMeasure] [IsFiniteMeasure ν]

theorem dir_cost_lower (ho : IsOpen S) (hb : Bornology.IsBounded S)
    (hne : S.Nonempty) (hc : Convex ℝ S) {F : ℕ → E → ℝ}
    (hh : ∀ n, DirAdmissible μ L (F n))
    {M a b : ℝ} (hM : ∀ n, F n 0 ≤ M)
    (ht : ∀ x, Tendsto (fun i => F i x) atTop (𝓝 (h x)))
    (hn : ∀ x, 0 ≤ h x) (hl : LipschitzWith L h)
    (ha : Tendsto (fun n => dirCost μ ν (closure S) (F n)) atTop (𝓝 a))
    (hb' : Tendsto (fun n => ∫ y, F n y ∂μ) atTop (𝓝 b)) :
    DirAdmissible μ L h ∧ dirCost μ ν (closure S) h ≤ a := by
  obtain ⟨hi,hi'⟩ := dir_fatou μ (F:=F) (fun n => (hh n).2.2)
    (fun n => Eventually.of_forall (hh n).1) hb' hl.continuous.aestronglyMeasurable
    (Eventually.of_forall hn)
    (Eventually.of_forall fun y => (ENNReal.tendsto_ofReal (ht y)).liminf_eq.ge)
  let K := closure S
  have hk : IsCompact K := hb.isCompact_closure
  have h0 : h 0 ≤ M := le_of_tendsto (ht 0) (Eventually.of_forall hM)
  have hv (k : E → ℝ) (h' : DirAdmissible μ L k) :
      IntegrableOn (dirPrimal K k) K ν :=
    (dir_primal_continuous μ ho hb hc hne h'.1 h'.2.2
      h'.2.1.uniformContinuous).integrableOn_compact hk
  have hp (k : E → ℝ) (h' : DirAdmissible μ L k) (h0' : k 0 ≤ M) :
      ∀ᵐ x ∂ν.restrict K, 0 ≤ dirPrimal K k x + M := by
    filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
    linarith [(dir_primal_bounds hk h'.1 hx).1]
  have h' : DirAdmissible μ L h := ⟨hn,hl,hi⟩
  have hcst : IntegrableOn (fun _ => M) K ν := integrableOn_const (measure_ne_top _ _)
  have he (k : E → ℝ) (hu : DirAdmissible μ L k) :
      (∫ x in K, dirPrimal K k x + M ∂ν) =
        dirCost μ ν K k - (∫ y, k y ∂μ) + ν.real K * M := by
    rw [integral_add (hv k hu) hcst,setIntegral_const,smul_eq_mul]
    unfold dirCost
    ring
  have hlim : Tendsto (fun i => ∫ x in K, dirPrimal K (F i) x + M ∂ν)
      atTop (𝓝 (a-b+ν.real K*M)) :=
    ((ha.sub hb').add_const _).congr' (Eventually.of_forall fun n => (he _ (hh n)).symm)
  have hbound := (dir_fatou (ν.restrict K)
    (F:=fun n x => dirPrimal K (F n) x + M) (h:=fun x => dirPrimal K h x + M)
    (fun n => (hv _ (hh n)).add hcst) (fun n => hp _ (hh n) (hM n)) hlim
    ((hv _ h').add hcst).aestronglyMeasurable (hp _ h' h0)
    ((ae_restrict_mem hk.measurableSet).mono fun _ hx =>
      dir_primal_liminf hk (fun n => (hh n).1) ht hx M)).2
  rw [he _ h'] at hbound
  refine ⟨h',?_⟩
  change dirCost μ ν K h ≤ a
  linarith
end P21481
