import P21481.SectionHeight
import P21481.HeightAscoli
open Set Metric Filter Topology TopologicalSpace
open scoped RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u : E → ℝ} {D : Set E} {v w R : ℝ}

variable [FiniteDimensional ℝ E]

noncomputable def heightBody (u : E → ℝ) (hu : ∀ z, 0 ≤ u z)
    (hb : sectionAt univ u 1 ⊆ closedBall (0:E) R)
    (t : Ioi (0:ℝ)) : NonemptyCompacts E where
  carrier := sectionAt univ u t.val
  isCompact' := (isCompact_closedBall _ _).of_isClosed_subset (sectionAt_isClosed _ _ _)
    (section_height_bound (fun z _ => hu z) hb t.property)
  nonempty' := ⟨0,fun z _ => by rw [inner_zero_left]; linarith [hu z,show 0 < t.val from t.property]⟩

theorem height_bodies_equicontinuous (f : ℕ → E → ℝ) (hr : 0 ≤ R)
    (hu : ∀ i z, 0 ≤ f i z)
    (hb : ∀ i, sectionAt univ (f i) 1 ⊆ closedBall (0:E) R) :
    Equicontinuous (fun i => heightBody (f i) (hu i) (hb i)) := by
  intro x
  let b := fun y : Ioi (0:ℝ) =>
    (1-min x.val y.val / max x.val y.val) * (max 1 (max x.val y.val) * R)
  have hx : 0 < x.val := x.property
  have hc : ContinuousAt b x := by
    unfold b
    have hd : max x.val x.val ≠ 0 := by simpa using hx.ne'
    fun_prop
  have he : b x = 0 := by simp [b,hx.ne']
  apply Metric.equicontinuousAt_of_continuity_modulus b (show Tendsto b (𝓝 x) (𝓝 0) by simpa only [he] using hc.tendsto)
  apply Eventually.of_forall
  intro y i
  have hy : 0 < y.val := y.property
  have h := section_height_distance (fun z _ => hu i z) (hb i) hr (lt_min hx hy)
    (min_le_max : min x.val y.val ≤ max x.val y.val)
  rcases le_total x.val y.val with hxy|hyx
  · rw [min_eq_left hxy,max_eq_right hxy] at h
    unfold b
    rw [min_eq_left hxy,max_eq_right hxy]
    exact h
  rw [min_eq_right hyx,max_eq_left hyx] at h
  unfold b
  rw [dist_comm,min_eq_right hyx,max_eq_left hyx]
  exact h

theorem height_bodies_subseq (f : ℕ → E → ℝ) (hr : 0 ≤ R)
    (hu : ∀ i z, 0 ≤ f i z)
    (hb : ∀ i, sectionAt univ (f i) 1 ⊆ closedBall (0:E) R) :
    ∃ (B : C(Ioi (0:ℝ),NonemptyCompacts E)) (φ : ℕ → ℕ), StrictMono φ ∧
      TendstoLocallyUniformly (fun i => heightBody (f (φ i)) (hu (φ i)) (hb (φ i))) B atTop := by
  apply height_ascoli _ (height_bodies_equicontinuous f hr hu hb)
  intro x
  exact ⟨_,NonemptyCompacts.isCompact_subsets_of_isCompact
    (isCompact_closedBall (0:E) (max 1 x.val * R)),fun i =>
      section_height_bound (fun z _ => hu i z) (hb i) x.property⟩
end P21481
