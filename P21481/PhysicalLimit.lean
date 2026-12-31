import P21481.BodyImageLimit
import P21481.CompactDiameter
import P21481.ImageDiameterRatio
import P21481.Views
open TopologicalSpace Metric Set Filter Topology
open scoped Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]


/-- Physical sections in the original metric, on the subsequence of affine views. -/
theorem physical_limit
    (L : ℕ → E ≃ₗ[ℝ] E) (l : ℕ → ℝ) (hl : ∀ i, 0 < l i)
    (K : ℕ → Ioi (0:ℝ) → Set E) (B : ℕ → Ioi (0:ℝ) → NonemptyCompacts E)
    (hb : ∀ i v, (B i v : Set E) = L i ⁻¹' K i v)
    (f : C(Ioi (0:ℝ), NonemptyCompacts E)) (hB : TendstoLocallyUniformly B f atTop)
    (Q : E →L[ℝ] E) (hq : ‖Q‖ = 1)
    (hD : Tendsto (fun i => (l i)⁻¹ • (L i).toContinuousLinearEquiv.toContinuousLinearMap)
      atTop (𝓝 Q))
    (hi : (interior (f ⟨1,show (0:ℝ) < 1 by norm_num⟩ : Set E)).Nonempty) :
    let u : Ioi (0:ℝ) := ⟨1,show (0:ℝ) < 1 by norm_num⟩
    let a := fun i => diam (K i u)
    let m := diam (bodyImage Q (f u) : Set E)
    let R := m⁻¹ • Q
    let N := fun i => (a i)⁻¹ • (L i).toContinuousLinearEquiv.toContinuousLinearMap
    0 < m ∧ Tendsto (fun i => a i / l i) atTop (𝓝 m) ∧
    Tendsto N atTop (𝓝 R) ∧
    (∀ i v, (bodyImage (N i) (B i v) : Set E) = (a i)⁻¹ • K i v) ∧
    TendstoLocallyUniformly (fun i v => bodyImage (N i) (B i v))
      (fun v => bodyImage R (f v)) atTop ∧
    diam (bodyImage R (f u) : Set E) = 1 := by
  intro u a m R N
  have hm : 0 < m := image_diameter_pos Q hq _ hi
  have hu := (bodyImage_limit f.continuous hB hD).tendstoLocallyUniformlyOn.tendsto_at
    (mem_univ u)
  have hr : Tendsto (fun i => a i / l i) atTop (𝓝 m) := by
    refine (compact_diam_continuous.continuousAt.tendsto.comp hu).congr' ?_
    exact Eventually.of_forall fun i => image_diameter_ratio _ _ _ (hb i u) (hl i)
  have hn : Tendsto N atTop (𝓝 R) := by
    refine ((hr.inv₀ hm.ne').smul hD).congr' (Eventually.of_forall fun i => ?_)
    dsimp [N]
    rw [smul_smul, inv_div, div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ (hl i).ne', one_mul]
  refine ⟨hm,hr,hn,fun i v => image_of_normalized_body _ _ _ (hb i v) _,
    bodyImage_limit f.continuous hB hn, ?_⟩
  have he : (bodyImage R (f u) : Set E) = m⁻¹ • (bodyImage Q (f u) : Set E) := by
    change (fun x => m⁻¹ • Q x) '' (f u : Set E) =
      (fun x : E => m⁻¹ • x) '' (Q '' (f u : Set E))
    rw [image_image]
  rw [he,diam_smul₀,Real.norm_of_nonneg (by positivity)]
  exact inv_mul_cancel₀ hm.ne'

end P21481
