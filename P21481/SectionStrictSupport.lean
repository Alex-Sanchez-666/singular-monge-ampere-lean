import P21481.SectionCompactnessMass
import P21481.OneSided
import P21481.ExposedTest
import P21481.AffineTilt
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {D A : Set E} {u : E → ℝ} {x y p : E}

theorem section_strict_of_support (ho : IsOpen D) (hc : ConvexOn ℝ D u)
    (hs : ∀ x ∈ D, ∀ p ∈ slopes D u x, ∀ y ∈ D, y ≠ x → u x + ⟪p,y-x⟫ < u y) :
    StrictConvexOn ℝ D u := by
  refine ⟨hc.1,?_⟩
  intro w hw z hz hne a b ha hb hab
  let v := a • w + b • z
  have hv : v ∈ D := hc.1 hw hz ha.le hb.le hab
  obtain ⟨q,hq⟩ := slopes_nonempty ho hc hv
  have he : a * (u v + ⟪q,w-v⟫) + b * (u v + ⟪q,z-v⟫) = u v := by
    rw [inner_sub_right,inner_sub_right]
    have h1 : ⟪q,v⟫ = a*⟪q,w⟫ + b*⟪q,z⟫ := by
      unfold v
      rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    linarith only [h1,congrArg (fun t : ℝ => t*u v) hab,congrArg (fun t : ℝ => t*⟪q,v⟫) hab]
  change u v < a*u w + b*u z
  by_cases h : w = v
  · have h' : z ≠ v := fun e => hne (h.trans e.symm)
    linarith only [he,mul_le_mul_of_nonneg_left (hq w hw) ha.le,
      mul_lt_mul_of_pos_left (hs v hv q hq z hz h') hb]
  linarith only [he,mul_lt_mul_of_pos_left (hs v hv q hq w hw h) ha,
    mul_le_mul_of_nonneg_left (hq z hz) hb.le]

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {a b : ℝ}

theorem section_strict_support (ho : IsOpen D) (hd : Bornology.IsBounded D)
    (hu : ZeroBoundaryConvex D u) (ha : 0 < a) (hb : 0 < b)
    (hm : ∀ A ⊆ D, MeasurableSet A →
      ENNReal.ofReal a * μ A ≤ μ (slopeImage D u A) ∧
      μ (slopeImage D u A) ≤ ENNReal.ofReal b * μ A)
    (hx : x ∈ D) (hn : u x < 0) (hp : p ∈ slopes D u x)
    (hy : y ∈ D) (hne : y ≠ x) : u x + ⟪p,y-x⟫ < u y := by
  by_contra! h
  let v := fun z => u z - 1 * (⟪p,z-x⟫ + u x)
  have hc : ConvexOn ℝ D v := affine_tilt_convex hu.1 _ _ _ _
  have hv : ContinuousOn v (closure D) := hu.2.1.sub
    (continuousOn_const.mul ((continuousOn_const.inner
      (continuousOn_id.sub continuousOn_const)).add continuousOn_const))
  have hvx : v x = 0 := by simp [v]
  have hvy : v y = 0 := by unfold v; linarith [hp y hy]
  have hnon (z : E) (hz : z ∈ D) : 0 ≤ v z := by unfold v; linarith [hp z hz]
  let Z := {z ∈ closure D | v z = 0}
  have hk : IsCompact Z := hd.isCompact_closure.of_isClosed_subset
    (hv.preimage_isClosed_of_isClosed isClosed_closure (isClosed_singleton : IsClosed ({0} : Set ℝ))) inter_subset_left
  have hbound : ∀ e ∈ Z, ∀ q, ExposesAt Z e q → ⟪-p,e⟫ ≤ u x - ⟪p,x⟫ := by
    intro e he q hq
    by_cases hei : e ∈ interior D
    · have heD := interior_subset hei
      have hz : ∃ z ∈ D, v z = 0 ∧ z ≠ e := by
        by_cases hxe : x = e
        · exact ⟨y,hy,hvy,hxe ▸ hne⟩
        exact ⟨x,hx,hvx,hxe⟩
      have heq (B : Set E) : μ (slopeImage D v B) = μ (slopeImage D u B) :=
        affine_tilt_mass μ D B u x p 1 (u x)
      exfalso
      apply one_sided_localization μ hc hnon hei he.2 hz ho hc.1
        (by rw [ho.interior_eq]) (subset_closure heD) ⟨x,hx,hvx⟩ _ _ q
      · exact fun z hz' => hq z ⟨subset_closure hz'.1,hz'.2⟩
      · intro K _ hK
        exact ⟨a,ha,fun B hB hs => by rw [heq]; exact (hm B (hs.trans hK) hB.measurableSet).1⟩
      · exact ⟨D,ho.mem_nhds heD,b,hb,fun B hB hs => by rw [heq]; exact (hm B hs hB.measurableSet).2⟩
    have hz : v e = 0 := he.2
    unfold v at hz
    rw [inner_sub_right] at hz
    rw [inner_neg_left]
    linarith [hu.2.2 e ⟨he.1,hei⟩]
  have hh := bound_of_exposed hk hbound x ⟨subset_closure hx,hvx⟩
  rw [inner_neg_left] at hh
  linarith
end P21481
