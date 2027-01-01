import P21481.AffineSectionRatio
import P21481.ChartLimitCoordinates
import P21481.AffineProjectedMember
import P21481.AffinePlateauRound
import P21481.PositiveFamily
import P21481.ProjectedPlateauRound
import P21481.RoundViewScale
import P21481.ProjectedEquation
import P21481.DyadicRoundSections
import P21481.PlateauScale
import P21481.ScalarRoundLimit
import P21481.ScalarPlateauLimits
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable [Nontrivial E]

theorem chart_projected_volume (μ : Measure E) [μ.IsAddHaarMeasure]
    (bm : ∀ W : Submodule ℝ E, OpenBrunnMinkowski (Measure.addHaar : Measure W))
    (hd : 1 < Module.finrank ℝ E)
    (f : ℕ → E → ℝ) (t : ℕ → ℝ) (ht : ∀ i, 0 < t i)
    (hc : ∀ i, ConvexOn ℝ univ (f i)) (hn : ∀ i z, 0 ≤ f i z) (h0 : ∀ i, f i 0 = 0)
    (ν : ℕ → Measure E)
    (hν : ∀ i S, MeasurableSet S → ν i S = μ (slopeImage univ (f i) S))
    {ε : ℕ → ℝ} (hε : ∀ i, ε i ≤ 1/2) (he : Tendsto ε atTop (𝓝 0))
    (hmass : ∀ i S, MeasurableSet S →
      ENNReal.ofReal (1-ε i) * singularRadialMeasure μ S ≤ ν i S ∧
      ν i S ≤ ENNReal.ofReal (1+ε i) * singularRadialMeasure μ S)
    {X : C(Ioi (0:ℝ),NonemptyCompacts E)}
    {Y : ℕ → C(Ioi (0:ℝ),NonemptyCompacts E)}
    (hy : ∀ i, PhysicalChart (f i) (t i) (Y i)) (hty : Tendsto Y atTop (𝓝 X))
    (hlt : longDimension X < Module.finrank ℝ E) :
    ∃ (B : ℝ → NonemptyCompacts E) (W : Submodule ℝ E), ProjectedMember μ X B W ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ v > 0,
        Tendsto (fun n => μ.real (sectionAt univ (f (φ n)) (v*t (φ n))) /
          μ.real (sectionAt univ (f (φ n)) (t (φ n)))) atTop
          (𝓝 (μ.real (B v : Set E) / μ.real (B 1 : Set E))) := by
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨L,T,D,p,hL,hpair,_,hadj,_,_,_,_,_,hσ,φ,Q,m,A,B,hφ,hQ,hnQ,hD,hm,hb,hA,hB,
    hint,ρ,hlaw,⟨α,hα⟩,hweak⟩ := affine_views μ rfl hd f t ε ht hε hc hn h0 he ν hν hmass
  let l := fun i => (p (φ i)).l 0
  have hscale (i x) : D (φ i) x = (l i)⁻¹ • L (φ i) x := by
    rw [hadj,hL]
    rfl
  have hD' : Tendsto (fun i => (l i)⁻¹ •
      (L (φ i)).toContinuousLinearEquiv.toContinuousLinearMap) atTop (𝓝 Q) := by
    refine hD.congr fun i => ?_
    ext x
    exact hscale i x
  obtain ⟨ha,_,hx⟩ := chart_limit_coordinates (fun i => hy (φ i))
    (hty.comp hφ.tendsto_atTop) (L ∘ φ) l (fun i => (p (φ i)).pos 0) A hA B hB Q hnQ hD'
    (hint _).2
  refine ⟨positiveFamily B,LinearMap.range Q.toLinearMap,?_,φ,hφ,?_⟩
  · exact affine_projected_member μ bm (f ∘ φ) (t ∘ φ)
      (fun i => ht (φ i)) (fun i => hc (φ i)) (fun i => hn (φ i)) (fun i => h0 (φ i))
      rfl rfl (L ∘ φ) (T ∘ φ) (fun i => hpair (φ i))
      A B hA hB (fun v => (hint v).2) Q hQ hnQ hm hlaw hα
      (fun i => (ENNReal.ofReal (volumeFactor (L (φ i))))⁻¹ • (ν (φ i)).map (T (φ i)).symm)
      hweak (fun i s hs => (hσ (φ i) s hs).symm) _ (inv_pos.mpr ha) X hx hlt

  exact affine_section_ratio μ (f ∘ φ) (t ∘ φ) (fun i => ht (φ i))
    (fun i => hn (φ i)) (L ∘ φ) A B hA hB (hint _).2

end P21481
