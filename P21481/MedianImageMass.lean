import P21481.MedianImageUpper
import P21481.MedianMovingDensity
open MeasureTheory Set Metric Filter Topology ProbabilityTheory
open scoped ENNReal Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]


omit [Nontrivial E] in
theorem median_image_mass {X : Set E} {p : E → ℝ} (ho : IsOpen X) (hx : Convex ℝ X)
    (hp : AEMeasurable p μ) (hz : ∀ y ∉ X, p y = 0)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C)
    {m : E} {b : ℝ} {ι : Type*} (F : Ultrafilter ι) {s : ι → ℝ}
    (hs : Tendsto s (F : Filter ι) (𝓝[>] 0)) (hw : MedianWeakStar μ X p m b s F)
    {V : ι → Set E} {v : ι → E → ℝ} {u : E → ℝ}
    (ht : ∀ z, Tendsto (fun i => v i z) (F : Filter ι) (𝓝 (u z)))
    (hD : ∀ z, ∀ᶠ i in (F : Filter ι), z ∈ V i)
    {A : Set E} (hk : IsCompact A) {M : ℝ}
    (hd : ∀ᶠ i in (F : Filter ι), ∀ z ∈ A,
      z ∈ V i ∧ (slopes (V i) (v i) z).Nonempty ∧ ∀ p ∈ slopes (V i) (v i) z, ‖p‖ ≤ M)
    (ha : IsCompact (slopeImage univ u A))
    (hm : ∀ᶠ i in (F : Filter ι), MeasurableSet (slopeImage (V i) (v i) A) ∧
      ∀ y ∈ slopeImage (V i) (v i) A, m+s i • y ∈ closure X)
    (hv : Tendsto (fun i => μ.real (slopeImage (V i) (v i) A)) (F : Filter ι)
      (𝓝 (μ.real (slopeImage univ u A))))
    {r : ℝ} (hr : ∀ᶠ i in (F : Filter ι),
      (∫ y in slopeImage (V i) (v i) A, p (m+s i • y) ∂μ) = r) :
    r = b * μ.real (slopeImage univ u A) := by
  have hu {O : Set E} (h : IsOpen O) (h' : slopeImage univ u A ⊆ O) := slope_image_eventually_subset F ht hD hk hd h h'
  apply tendsto_nhds_unique ((tendsto_const_nhds (x:=r)).congr' (hr.mono fun _ hi => hi.symm))
  refine median_moving_density ho hx hp hz hb hs hw (isCompact_closedBall (0:E) M) ha ?_
    (fun _ h h' => hu h h') hv
  filter_upwards [hm,hd] with i hi hi'
  refine ⟨hi.1,?_,hi.2⟩
  rintro y ⟨z,hz',hy⟩
  simpa using (hi' z hz').2.2 y hy
end P21481
