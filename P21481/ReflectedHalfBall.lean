import P21481.NormalReflection
import P21481.ReflectionMargin
import P21481.HalfBallSlopeComparison
import P21481.NoExpandingReflection
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
open scoped ENNReal

theorem reflected_half_ball (μ : Measure E) [μ.IsAddHaarMeasure]
    {O : Set E} (ho : IsOpen O) (hc : Convex ℝ O)
    (hs : ∀ t : ℝ, 0 < t → ∀ z ∈ closure O, t • z ∈ closure O)
    {w : E → ℝ≥0∞} {α : ℝ} (ha : 0 < α) (hm : Measurable w)
    (hw : ConcaveOn ℝ O (fun z => (w z).toReal ^ α)) (hf : ∀ z ∈ O, w z ≠ ∞)
    {d : ℝ≥0∞} (hd : 0 < d) (hd' : d ≠ ∞)
    {F : E → ℝ} (hF : ConvexOn ℝ univ F)
    (hmass : ∀ A, MeasurableSet A → (∫⁻ z in slopeImage univ F A ∩ O, w z ∂μ) =
        d * singularRadialMeasure μ A)
    {e : E} (he : e ∈ O) (hen : ‖e‖ = 1)
    {S : E ≃ₗᵢ[ℝ] E} (hS : ∀ x, S x = x - (2*⟪e,x⟫) • e)
    {c : ℝ} (hgap : ∀ x : E, ‖x‖ = 1 → 0 ≤ ⟪e,x⟫ → F (S x) + c*⟪e,x⟫ ≤ F x) :
    ∃ M : ℝ, ∀ δ > (0:ℝ), ∀ x : E, ‖x‖ < 1 → 0 < ⟪e,x⟫ →
      (1+δ)*F (S x) + c*⟪e,x⟫ - δ*M ≤ F x := by
  obtain ⟨M,hM,hinc⟩ := reflection_margin hF ho he hen hs hS
  refine ⟨M,?_⟩
  intro δ hδ
  let V := fun x : E => (1+δ)*F (S x) + c*⟪e,x⟫ - δ*M
  have hfc := continuousOn_univ.mp (hF.continuousOn isOpen_univ)
  have hv : Continuous V := by unfold V; fun_prop
  have hb (x : E) (hx : ‖x‖ = 1) (ht : 0 ≤ ⟪e,x⟫) : V x ≤ F x := by
    unfold V
    linarith [hgap x hx ht,mul_le_mul_of_nonneg_left (hM (S x) (by simpa using hx.le)) hδ.le]
  have heq (x : E) (hx : ‖x‖ ≤ 1) (ht : ⟪e,x⟫ = 0) : V x ≤ F x := by
    unfold V
    rw [hS,ht,mul_zero,zero_smul,sub_zero]
    linarith [mul_le_mul_of_nonneg_left (hM x hx) hδ.le]
  let H := {x : E | ‖x‖ < 1 ∧ 0 < ⟪e,x⟫ ∧ F x < V x}
  obtain ⟨hop,hbd,hz,hsub⟩ := half_ball_slope_comparison hF hv hb heq
  have him : MeasurableSet (S '' H) :=
    S.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hop.measurableSet
  intro x hx ht
  by_contra! h
  refine no_expanding_reflection μ S (show 1 < 1+δ by linarith) (c • e) hm
    hop hbd hz hd hd' (hmass _ him) (hmass H hop.measurableSet) ?_ ⟨x,hx,ht,h⟩
  rintro p ⟨⟨_,⟨y,hy,rfl⟩,hp⟩,hpo⟩
  have hi := hinc δ hδ c y hy.1 hy.2.1 hy.2.2 p hp
  have hshift := cone_weight_shift ho hc hs ha hw hf hpo hi
  rw [show p + ((1+δ) • S p + c • e - p) = (1+δ) • S p + c • e by abel] at hshift
  exact ⟨⟨hsub ⟨y,hy,reflected_support hS hδ c M hp⟩,hshift.1⟩,hshift.2⟩

end P21481
