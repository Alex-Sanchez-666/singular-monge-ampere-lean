import P21481.RealPreimageVolume
import P21481.MovingRealVolume
import P21481.ChartProjectedMember
import P21481.UniformThinTest
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem affine_section_ratio (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : ℕ → E → ℝ) (t : ℕ → ℝ) (ht : ∀ i, 0 < t i) (hn : ∀ i x, 0 ≤ f i x)
    (L : ℕ → E ≃ₗ[ℝ] E) (A : ℕ → Ioi (0:ℝ) → NonemptyCompacts E)
    (B : C(Ioi (0:ℝ),NonemptyCompacts E))
    (ha : ∀ i v, (A i v : Set E) = L i ⁻¹' sectionAt univ (f i) (t i*v.val))
    (hb : TendstoLocallyUniformly A B atTop)
    (hint : (interior (B baseHeight : Set E)).Nonempty) (v : ℝ) (hv : 0 < v) :
    Tendsto (fun i => μ.real (sectionAt univ (f i) (v*t i)) /
      μ.real (sectionAt univ (f i) (t i))) atTop
      (𝓝 (μ.real (positiveFamily (X:=NonemptyCompacts E) B v : Set E) / μ.real (positiveFamily (X:=NonemptyCompacts E) B 1 : Set E))) := by
  have hl (w : Ioi (0:ℝ)) : Tendsto (fun i => μ.real (A i w : Set E)) atTop
      (𝓝 (μ.real (B w : Set E))) := by
    apply moving_real_volume μ (hb.tendstoLocallyUniformlyOn.tendsto_at (mem_univ w))
    · intro i
      rw [ha]
      exact (sectionAt_convex _ _ _).linear_preimage (L i).toLinearMap
    intro i
    rw [ha,mem_preimage,map_zero]
    intro z _
    rw [inner_zero_left]
    linarith [hn i z,mul_pos (ht i) (show 0 < w.val from w.property)]
  have hp : 0 < μ.real (B baseHeight : Set E) :=
    ENNReal.toReal_pos ((isOpen_interior.measure_pos μ hint).trans_le
      (measure_mono interior_subset)).ne' (B baseHeight).isCompact.measure_lt_top.ne
  rw [positiveFamily_apply _ hv,positiveFamily_apply _ one_pos]
  refine ((hl ⟨v,hv⟩).div (hl baseHeight) hp.ne').congr fun i => ?_
  change μ.real (A i ⟨v,mem_Ioi.mpr hv⟩ : Set E) / μ.real (A i baseHeight : Set E) = _
  rw [ha,ha,show (⟨v,mem_Ioi.mpr hv⟩ : Ioi (0:ℝ)).val = v from rfl,show baseHeight.val = 1 from rfl,mul_one,mul_comm v,
    real_preimage_volume μ (L i) (sectionAt univ (f i) (t i*v)),
    real_preimage_volume μ (L i) (sectionAt univ (f i) (t i)),
    mul_div_mul_left _ _ (volumeFactor_pos (L i)).ne']

end P21481
