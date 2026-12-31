import P21481.WeightedCopyBound
import P21481.PatchStepBounds
import P21481.ConeWeightContraction
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E]
open scoped ENNReal

theorem weighted_patch_packing (μ : Measure E) [μ.IsAddHaarMeasure]
    {O : Set E} (ho : IsOpen O) (hc : Convex ℝ O)
    (hs : ∀ t : ℝ, 0 < t → ∀ z ∈ closure O, t • z ∈ closure O)
    {w : E → ℝ≥0∞} {α : ℝ} (ha : 0 < α) (hm : Measurable w)
    (hw : ConcaveOn ℝ O (fun z => (w z).toReal ^ α)) (hf : ∀ z ∈ O, w z ≠ ∞)
    {S T L : Set E} {e a v m : E} {H : ℝ} (N : ℕ)
    (hH : 0 < H) (hv : ⟪v,a-e⟫ = H)
    (hstep : ∀ z ∈ S, -(N:ℝ)*⟪v,z-e⟫ ≤ H/4)
    (hT : T ⊆ closure O)
    (hsub : ∀ p : E, (∀ z ∈ S, ⟪p,z-e⟫ ≤ H/2) → m+p ∈ T)
    (hL : ∀ p ∈ L, (1/32:ℝ) • (p-m) ∈ polarPatch S e a H) :
    N * (ENNReal.ofReal ((1/64:ℝ)^α⁻¹) * ∫⁻ p in L ∩ O, w p ∂μ) ≤
      ENNReal.ofReal (((1/32:ℝ)^Module.finrank ℝ E)⁻¹) * ∫⁻ p in T ∩ O, w p ∂μ := by
  let f (i : ℕ) := ((fun x : E => x-m + (i:ℝ) • v) ⁻¹' polarPatch S e a H) ∩ O
  have hd : (Finset.range N : Set ℕ).PairwiseDisjoint f := by
    rw [pairwiseDisjoint_iff]
    rintro i _ j _ ⟨x,hi,hj⟩
    rcases lt_trichotomy i j with h|h|h
    · exact (patch_separated hH hv h hi.1 hj.1).elim
    · exact h
    exact (patch_separated hH hv h hj.1 hi.1).elim
  have hme (i : ℕ) (_ : i ∈ Finset.range N) : MeasurableSet (f i) :=
    ((polarPatch_closed S e a H).measurableSet.preimage
      ((measurable_id.sub_const m).add_const _)).inter ho.measurableSet
  have hb (i : ℕ) (hi : i ∈ Finset.range N) : f i ⊆ T ∩ O := by
    intro x hx
    refine ⟨?_,hx.2⟩
    have hx' : x-m + (i:ℝ) • v ∈ polarPatch S e a H := hx.1
    rw [show x = m + (x-m) by abel]
    apply hsub
    intro z hz
    have hh := hx'.2 z hz
    rw [inner_add_left,real_inner_smul_left] at hh
    linarith [(patch_step_bounds hH hstep hi hz).1]
  have hu := lintegral_mono_set (μ := μ) (f := w) (iUnion₂_subset hb)
  rw [lintegral_biUnion_finset hd hme] at hu
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu zero_le)
  rw [Finset.mul_sum,← nsmul_eq_mul,← Finset.card_range N,← Finset.sum_const,Finset.card_range]
  apply Finset.sum_le_sum
  intro i hi
  let b := (31/32:ℝ) • (m + (-(32/31*(i:ℝ))) • v)
  have hcl : b ∈ closure O := by
    apply hs _ (by norm_num) _ (hT (hsub _ ?_))
    intro z hz
    rw [real_inner_smul_left]
    exact (patch_step_bounds hH hstep hi hz).2
  apply weighted_copy_bound μ hm (hme i hi) b
  intro p hp
  obtain ⟨ho',hw'⟩ := cone_weight_contraction ho hc hs ha hw hf hp.2 hcl
  refine ⟨⟨?_,ho'⟩,hw'⟩
  change (1/32:ℝ) • p + b - m + (i:ℝ) • v ∈ polarPatch S e a H
  rw [show (1/32:ℝ) • p + b - m + (i:ℝ) • v = (1/32:ℝ) • (p-m) by
    dsimp [b]
    module]
  exact hL p hp.1

end P21481
