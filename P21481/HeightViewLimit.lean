import P21481.HeightInnerBall
import P21481.HeightBody
open Set Metric Filter Topology TopologicalSpace
open scoped RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u : E → ℝ} {D : Set E} {v w R : ℝ}

variable [FiniteDimensional ℝ E]

theorem height_view_limit (f : ℕ → E → ℝ) (hr : 0 ≤ R)
    (hu : ∀ i z, 0 ≤ f i z)
    (hb : ∀ i, sectionAt univ (f i) 1 ⊆ closedBall (0:E) R)
    (hi : ∀ i, ∃ a : E, closedBall a 1 ⊆ sectionAt univ (f i) 1) :
    ∃ (B : C(Ioi (0:ℝ),NonemptyCompacts E)) (φ : ℕ → ℕ) (b : E), StrictMono φ ∧
      TendstoLocallyUniformly (fun i => heightBody (f (φ i)) (hu (φ i)) (hb (φ i))) B atTop ∧
      ∀ t : Ioi (0:ℝ), Convex ℝ (B t : Set E) ∧
        closedBall (min t.val 1 • b) (min t.val 1) ⊆ (B t : Set E) ∧
        (interior (B t : Set E)).Nonempty ∧
        (B t : Set E) ⊆ closedBall (0:E) (max 1 t.val * R) := by
  choose a ha using hi
  obtain ⟨b,_,ψ,hψ,hb'⟩ := (isCompact_closedBall (0:E) R).tendsto_subseq
    (fun i => hb i (ha i (mem_closedBall_self zero_le_one)))
  obtain ⟨B,φ,hφ,ht⟩ := height_bodies_subseq (f ∘ ψ) hr (fun i => hu (ψ i)) (fun i => hb (ψ i))
  refine ⟨B,ψ ∘ φ,b,hψ.comp hφ,ht,?_⟩
  intro t
  let K := fun i => heightBody (f (ψ (φ i))) (hu (ψ (φ i))) (hb (ψ (φ i))) t
  have hl : Tendsto K atTop (𝓝 (B t)) :=
    ht.tendstoLocallyUniformlyOn.tendsto_at (mem_univ t)
  have hinner : closedBall (min t.val 1 • b) (min t.val 1) ⊆ (B t : Set E) :=
    body_limit_ball hl ((hb'.comp hφ.tendsto_atTop).const_smul (min t.val 1))
      (fun i => height_inner_ball (fun z _ => hu _ z) (ha (ψ (φ i))) t.property)
  refine ⟨body_limit_convex hl (fun i => sectionAt_convex _ _ _),hinner,?_,?_⟩
  · exact ⟨_,mem_interior_iff_mem_nhds.mpr
      (mem_of_superset (closedBall_mem_nhds _ (lt_min t.property one_pos)) hinner)⟩
  intro x hx
  obtain ⟨p,hp,hp'⟩ := body_limit_approx hl hx
  exact isClosed_closedBall.mem_of_tendsto hp' (Eventually.of_forall fun i =>
    section_height_bound (fun z _ => hu _ z) (hb (ψ (φ i))) t.property (hp i))
end P21481
