import P21481.UniformVolumeGrowth
import P21481.FrameVolumeBounds
import P21481.ChartProjectedMember
import P21481.UniformThinTest
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem uniform_determinant_growth [Nontrivial E] {μ : Measure E} [μ.IsAddHaarMeasure]
    (bm : ∀ W : Submodule ℝ E, OpenBrunnMinkowski (Measure.addHaar : Measure W))
    (hd : 1 < Module.finrank ℝ E)
    (u : ℕ → EntirePotential μ) {ε : ℕ → ℝ} (he : ∀ i, ε i ≤ 1/2)
    (ht : Tendsto ε atTop (𝓝 0)) (hp : ∀ i, (u i).Pinched (ε i))
    {d : ℕ} [NeZero d] (k : Fin d)
    {s : ℕ → ℝ} (hs : ∀ i, 0 < s i) {B : ℝ} (hb : 0 < B)
    (hm : ∀ X ∈ lateFamily (fun i => rotatedInputs (u i)) s, k.val ≤ longDimension X)
    (hr : ∀ X ∈ lateFamily (fun i => rotatedInputs (u i)) s, longDimension X = k.val →
      ∀ v, (X v : Set E) = (Submodule.span ℝ (sectionDomain X)).subtype ''
        closedBall 0 ((1/2)*v.val^((k.val:ℝ)+1)⁻¹))
    (hlt : k.val < Module.finrank ℝ E)
    (hprof : ∀ X ∈ lateFamily (fun i => rotatedInputs (u i)) s, longDimension X = k.val →
      ∀ G W, ProjectedMember μ X G W → ∀ v > 0,
        μ.real (G v : Set E) / μ.real (G 1 : Set E) = v^((k.val:ℝ)/((k.val:ℝ)+1)))
    {v : ℝ} (hv : 0 < v) :
    let U := fun i => rotatedInputs (u i)
    ∃ N : ℕ, ∃ T > (1:ℝ), ∃ η > (0:ℝ), ∀ i ≥ N, ∀ f ∈ U i, ∀ t ≥ T*s i,
      (∃ A, PhysicalChart f t A) →
      ∀ (L : E ≃ₗ[ℝ] E) (p : PrincipalFrame L d) (a : E),
        let K := sectionAt univ f t
        Bornology.IsBounded K → closedBall a 1 ⊆ L ⁻¹' K → L ⁻¹' K ⊆ closedBall 0 B →
        p.l k / p.l 0 ≤ η →
        ∀ (M : E ≃ₗ[ℝ] E) (b : E),
          let J := sectionAt univ f (v*t)
          closedBall b 1 ⊆ M ⁻¹' J → M ⁻¹' J ⊆ closedBall 0 B →
          volumeFactor M ≤ (2*B^Module.finrank ℝ E*8^k.val) *
            (v^((k.val:ℝ)+1)⁻¹/8)^k.val * volumeFactor L := by
  intro U
  obtain ⟨N,T,hT,η,hη,hg⟩ :=
    uniform_volume_growth bm hd u he ht hp k hs hb hm hr hlt hprof hv
  refine ⟨N,T,hT,η,hη,?_⟩
  intro i hi f hf t hti hc L p a K hbd hin hout hsmall M b J hin' hout'
  have hvol := hg i hi f hf t hti hc L p a hbd hin hout hsmall
  have hdet := determinant_of_volume_ratio μ L M hb (by positivity) hin hout hin' hout' hvol
  have heq : (2*B^Module.finrank ℝ E*8^k.val) * (v^((k.val:ℝ)+1)⁻¹/8)^k.val =
      B^Module.finrank ℝ E * (2*(v^((k.val:ℝ)+1)⁻¹)^k.val) := by
    rw [div_pow,mul_assoc (2*B^Module.finrank ℝ E), mul_div_cancel₀ _ (by positivity : (8:ℝ)^k.val ≠ 0)]
    ring
  rw [heq]
  exact hdet

end P21481
