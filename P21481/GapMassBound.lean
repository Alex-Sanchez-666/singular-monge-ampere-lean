import P21481.GapMassStep
import P21481.GapMassRealStep
import P21481.ProjectionRigidityOfMoment
import P21481.RayCutMoment
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem gap_mass_bound (u : ℕ → E → ℝ)
    (hn : ∀ i z, 0 ≤ u i z) (h0 : ∀ i, u i 0 = 0)
    {C : ℝ} (hb : ∀ i, sectionAt univ (u i) 1 ⊆ closedBall (0:E) C)
    (A : ℕ → ℝ → NonemptyCompacts E) (B : ℝ → NonemptyCompacts E)
    (ha : ∀ i t, 0 < t → (A i t : Set E) = sectionAt univ (u i) t)
    (hA : ∀ t, 0 < t → Tendsto (fun i => A i t) atTop (𝓝 (B t)))
    {W : Submodule ℝ E} {ρ α : Measure E} (h : AngularRepresentation W ρ α)
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (ht : ∀ v > 0, Tendsto B (𝓝[>] v) (𝓝 (B v)))
    (hc : ∀ i, ConvexOn ℝ univ (u i))
    (σ : ℕ → Measure E) (hs : CompactTestLimit σ ρ)
    (hσ : ∀ i S, MeasurableSet S → σ i S = μ (slopeImage univ (u i) S))
    {v : ℝ} (hv : 0 < v) :
    gapMass μ B v ≠ ∞ ∧ (gapMass μ B v).toReal ≤ volumePrimitive μ B v / 2 := by
  have hm := limit_section_nested u A B ha hA
  have hconv := limit_height_convex hc h0 ha hA
  have hB (t : ℝ) (ht' : 0 < t) : Convex ℝ (B t : Set E) := by
    apply body_limit_convex (hA t ht')
    intro i
    rw [ha i t ht']
    exact sectionAt_convex _ _ _
  have hf (t : ℝ) (ht' : 0 < t) : gapMass μ B t ≤ ENNReal.ofReal t * μ (B t : Set E) := by
    simpa only [sub_zero,gapMass] using supportGap_layer μ hm hconv ht' (hB t ht')
      (B t).isCompact.measurableSet (Subset.refl _) (s := 0) (fun _ _ => Or.inl rfl)
  have hfin (t : ℝ) : ENNReal.ofReal t * μ (B t : Set E) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (B t).isCompact.measure_lt_top.ne
  have hne (t : ℝ) (ht' : 0 < t) := ne_top_of_le_ne_top (hfin t) (hf t ht')
  refine ⟨hne v hv,gap_mesh_bound (X := fun t => (gapMass μ B t).toReal)
    (M := fun t => μ.real (B t : Set E)) (J := volumePrimitive μ B) ?_
    (fun _ _ => ENNReal.toReal_nonneg) ?_ hv⟩
  · intro t ht'
    have he := ENNReal.toReal_mono (hfin t) (hf t ht')
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal ht'.le] at he
    exact he
  intro s t hs' hst
  obtain ⟨hcut,hmass,_⟩ := cutoff_lemma u hn h0 hb A B ha hA h μ hs' (ht s hs') hc σ hs hσ
  have hi := old_section_increment μ α B (gradient (limitHeight B)) hs' hst
    (limit_support_concave u hn hb A B ha hA) hcut hmass (B s).isCompact.measure_lt_top.ne
  have hh := gap_mass_step μ hm hconv hs' hst (hB t (hs'.trans hst)) hi
  have hu := gap_mass_real_step μ (B s).isCompact.measurableSet
    (B t).isCompact.measure_lt_top.ne (hm hs' (hs'.trans hst) hst.le) (hne s hs') hst hh
  linarith [volume_primitive_increment μ hm hs' hst]

end P21481
