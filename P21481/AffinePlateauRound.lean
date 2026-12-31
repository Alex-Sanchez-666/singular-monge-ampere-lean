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

theorem affine_plateau_round (μ : Measure E) [μ.IsAddHaarMeasure]
    (alex : ∀ W : Submodule ℝ E, AlexandrovExpansion (Measure.addHaar : Measure W))
    (bl : ∀ W : Submodule ℝ E, ScalarBrascampLieb (Measure.addHaar : Measure W))
    (bm : ∀ W : Submodule ℝ E, OpenBrunnMinkowski (Measure.addHaar : Measure W))
    (hd : 1 < Module.finrank ℝ E)
    (f : ℕ → E → ℝ) (t : ℕ → ℝ) (ht : ∀ i, 0 < t i)
    (hc : ∀ i, ConvexOn ℝ univ (f i)) (hn : ∀ i z, 0 ≤ f i z) (h0 : ∀ i, f i 0 = 0)
    (ν : ℕ → Measure E)
    (hν : ∀ i S, MeasurableSet S → ν i S = μ (slopeImage univ (f i) S))
    (K : ℕ → ℝ → NonemptyCompacts E)
    (hK : ∀ i v, 0 < v → (K i v:Set E) = sectionAt univ (f i) (t i * v))
    {β γ : ℝ} (hβ : β = ((Module.finrank ℝ E:ℝ)+1)⁻¹) (hg : γ = 1-β)
    (hdy : ∀ n : ℤ, Tendsto (fun i =>
      sectionFunctional μ (ν i) (f i) (K i (2 ^ n)) β γ (t i * 2 ^ n) /
      sectionFunctional μ (ν i) (f i) (K i 1) β γ (t i)) atTop (𝓝 1))
    (L T : ℕ → E ≃ₗ[ℝ] E) (hp : ∀ i x y, ⟪L i y,T i x⟫ = t i * ⟪y,x⟫)
    (A : ℕ → Ioi (0:ℝ) → NonemptyCompacts E) (B : C(Ioi (0:ℝ),NonemptyCompacts E))
    (ha : ∀ i v, (A i v:Set E) = L i ⁻¹' sectionAt univ (f i) (t i*v.val))
    (hA : TendstoLocallyUniformly A B atTop)
    (hi : ∀ v, (interior (B v:Set E)).Nonempty)
    (Q : E →L[ℝ] E) (hQ : LinearMap.adjoint Q.toLinearMap = Q.toLinearMap)
    (hnQ : ‖Q‖ = 1) {m : ℝ} (hm : 0 < m)
    {ρ α : Measure E} (hlaw : ProjectedViewLaw μ Q m ρ)
    (hα : AngularRepresentation (LinearMap.range Q.toLinearMap) ρ α)
    (σ : ℕ → Measure E) (hs : CompactTestLimit σ ρ)
    (hσ : ∀ i S, MeasurableSet S →
      σ i S = μ (slopeImage univ (fun x => f i (T i x) / t i) S))
    (a : ℝ) (ha' : 0 < a)
    (hdiam : diam (bodyImage (a • Q) (B ⟨1,show (0:ℝ) < 1 by norm_num⟩) : Set E) = 1) :
    LinearMap.range Q.toLinearMap = ⊤ ∧
      ∀ v, (bodyImage (a • Q) (B v) : Set E) = v.val ^ β • closedBall 0 (1/2) := by
  let u := fun i x => f i (T i x) / t i
  let F := fun i => positiveFamily (A i)
  let G := positiveFamily B
  let P := fun i v => sectionFunctional μ (ν i) (f i) (K i v) β γ (t i*v)
  let s := fun i => volumeFactor (L i) / t i ^ γ
  have hu (i x) : 0 ≤ u i x := div_nonneg (hn i _) (ht i).le
  have hz (i) : u i 0 = 0 := by simp [u,h0]
  have hcu (i) : ConvexOn ℝ univ (u i) := by
    refine ⟨convex_univ,?_⟩
    intro x _ y _ b c hb hc' he
    simp only [u,map_add,map_smul,smul_eq_mul]
    rw [← mul_div_assoc,← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right ((hc i).2 (mem_univ _) (mem_univ _) hb hc' he) (ht i).le
  have hF (i v) (hv : 0 < v) : (F i v:Set E) = L i ⁻¹' sectionAt univ (f i) (t i*v) := by
    unfold F
    rw [positiveFamily_apply _ hv]
    exact ha _ _
  have hsec (i v) (hv : 0 < v) : (F i v:Set E) = sectionAt univ (u i) v := by
    rw [hF i v hv]
    simpa only [preimage_univ] using (sectionAt_coord_change (T i) (L i) (ht i) (hp i) univ (f i) v).symm
  have hlim (v) (hv : 0 < v) : Tendsto (fun i => F i v) atTop (𝓝 (G v)) :=
    (positiveFamily_limit hA).tendsto_at hv
  have hzero (i) : (0:E) ∈ (F i 1:Set E) := by
    rw [hsec i 1 one_pos]
    intro z _
    rw [inner_zero_left]
    linarith [hu i z]
  obtain ⟨C,hC⟩ := scalar_section_bound _ (hlim 1 one_pos) hzero
  have hb (i) : sectionAt univ (u i) 1 ⊆ closedBall 0 C := by
    rw [← hsec i 1 one_pos]
    exact hC i
  have hβp : 0 < β := by rw [hβ]; positivity
  have hgp : 0 ≤ γ := by rw [hg,hβ]; exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by simp))
  have he : (1 + 2*(Module.finrank ℝ E:ℝ))*β = 1 + γ := by
    rw [hg,hβ]
    field_simp
    ring
  have hin (v) (hv : 0 < v) : (interior (G v:Set E)).Nonempty := by
    unfold G
    rw [positiveFamily_apply _ hv]
    exact hi _
  have hdi : diam (bodyImage (a • Q) (G 1) : Set E) = 1 := by
    unfold G
    rw [positiveFamily_apply _ one_pos]
    exact hdiam
  have hl (v) (hv : 0 < v) : Tendsto (fun i => P i v / s i) atTop
      (𝓝 (limitFunctional μ α G β γ v)) := by
    refine (normalized_functional_limit μ hu hz hcu hb F G hsec hlim hs hα hσ β γ hv).congr'
      (Eventually.of_forall fun i => ?_)
    exact (section_functional_scale μ (T i) (L i) (ht i) (hp i) (K := K i v) (A := F i v)
      (by rw [hF i v hv,hK i v hv]) hv (hν i) (hσ i) β γ).symm
  have hr := projected_plateau_round u hu hz hb F G hsec hlim hα μ
    (positiveFamily_right B.continuous) hcu σ hs hσ hβp hg hgp he hin hlaw hQ hnQ hm
    Measure.addHaar Measure.addHaar ha' (alex _) (bl _) (bm _) hβ hd hdi P s hl
    (fun n => by simpa only [P,mul_one] using hdy n)
  refine ⟨hr.1,fun v => ?_⟩
  simpa only [G,positiveFamily_apply _ v.property] using hr.2 v.val v.property

end P21481
