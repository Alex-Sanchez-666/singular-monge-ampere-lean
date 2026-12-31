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

theorem round_view_scale (μ : Measure E) [μ.IsAddHaarMeasure]
    (L D : ℕ → E ≃ₗ[ℝ] E) (Q : E →L[ℝ] E)
    (hd : 1 < Module.finrank ℝ E) (hn : ‖Q‖ = 1)
    {t l : ℕ → ℝ} (ht : ∀ i, 0 < t i) (hl : ∀ i, 0 < l i)
    (he : ∀ i x, D i x = (l i)⁻¹ • L i x)
    (hq : Tendsto (fun i => (D i).toContinuousLinearEquiv.toContinuousLinearMap) atTop (𝓝 Q))
    {m : ℝ} (hm : 0 < m)
    (hb : Tendsto (fun i => (ENNReal.ofReal (t i / l i) * angularMoment μ
      (D i:E →ₗ[ℝ] E)).toReal / volumeFactor (L i)) atTop (𝓝 m))
    (K : ℕ → Ioi (0:ℝ) → Set E) (A : ℕ → Ioi (0:ℝ) → NonemptyCompacts E)
    (B : C(Ioi (0:ℝ),NonemptyCompacts E))
    (ha : ∀ i v, (A i v:Set E) = L i ⁻¹' K i v)
    (hA : TendstoLocallyUniformly A B atTop)
    (hi : (interior (B ⟨1,show (0:ℝ) < 1 by norm_num⟩ : Set E)).Nonempty)
    {β : ℝ} (hβ : β = ((Module.finrank ℝ E:ℝ)+1)⁻¹)
    (hr : ∀ a : ℝ, 0 < a → diam (bodyImage (a • Q) (B ⟨1,show (0:ℝ) < 1 by norm_num⟩) : Set E) = 1 →
      LinearMap.range Q.toLinearMap = ⊤ ∧
      ∀ v, (bodyImage (a • Q) (B v) : Set E) = v.val ^ β • closedBall 0 (1/2)) :
    ∃ (r : ℝ) (F : ℕ → Ioi (0:ℝ) → NonemptyCompacts E) (g : Ioi (0:ℝ) → NonemptyCompacts E),
      0 < r ∧ TendstoLocallyUniformly F g atTop ∧
      (∀ i v, (F i v : Set E) = (t i ^ β)⁻¹ • K i v) ∧
      ∀ v, (g v : Set E) = closedBall 0 (r * v.val ^ β) := by
  let b := diam (bodyImage Q (B ⟨1,show (0:ℝ) < 1 by norm_num⟩) : Set E)
  have hp : 0 < b := image_diameter_pos Q hn _ hi
  have hdia : diam (bodyImage (b⁻¹ • Q) (B ⟨1,show (0:ℝ) < 1 by norm_num⟩) : Set E) = 1 := by
    have h : (bodyImage (b⁻¹ • Q) (B ⟨1,show (0:ℝ) < 1 by norm_num⟩) : Set E) =
        b⁻¹ • (bodyImage Q (B ⟨1,show (0:ℝ) < 1 by norm_num⟩) : Set E) := by
      change (fun x => b⁻¹ • Q x) '' _ = (fun x : E => b⁻¹ • x) '' (Q '' _)
      rw [image_image]
    rw [h,diam_smul₀,Real.norm_of_nonneg (inv_pos.mpr hp).le]
    exact inv_mul_cancel₀ hp.ne'
  obtain ⟨hfull,hround⟩ := hr _ (inv_pos.mpr hp) hdia
  obtain ⟨c,hc,hs⟩ := plateau_scale μ L D Q hfull hd ht hl he hq hm hb
  rw [← hβ] at hs
  let N := fun i => b⁻¹ • (D i).toContinuousLinearEquiv.toContinuousLinearMap
  have hN : Tendsto N atTop (𝓝 (b⁻¹ • Q)) := tendsto_const_nhds.smul hq
  have hm' : Tendsto (fun i => b*l i / l i) atTop (𝓝 b) := by
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun i => (mul_div_cancel_right₀ b (hl i).ne').symm)
  have him (i v) : (bodyImage (N i) (A i v) : Set E) = (b*l i)⁻¹ • K i v := by
    change (fun x => b⁻¹ • D i x) '' (A i v:Set E) = _
    rw [ha]
    simp only [he,smul_smul,← mul_inv]
    exact (image_image (fun x : E => (b*l i)⁻¹ • x) (L i) _).symm.trans
      (by rw [Set.image_preimage_eq _ (L i).surjective]; rfl)
  exact scalar_round_limit K _ _ (bodyImage_continuous.comp (continuous_const.prodMk B.continuous))
    (bodyImage_limit B.continuous hA hN) (fun i => mul_pos hp (hl i)) hl him hp hc hm' hs hround

end P21481
