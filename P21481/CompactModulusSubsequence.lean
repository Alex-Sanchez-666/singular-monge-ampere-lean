import P21481.HeightAscoli
open Set Metric Filter Topology TopologicalSpace
namespace P21481
variable {E Y : Type*} [MetricSpace E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y]

theorem compact_modulus_subsequence {S : Set E} (hs : IsCompact S)
    (F : ℕ → E → Y) {C : ℝ} (hb : ∀ i x, x ∈ S → ‖F i x‖ ≤ C)
    (m : ℝ → ℝ) (hm : Continuous m) (h0 : m 0 = 0)
    (he : ∀ i x, x ∈ S → ∀ y ∈ S, dist (F i x) (F i y) ≤ m (dist x y)) :
    ∃ (G : E → Y) (φ : ℕ → ℕ), StrictMono φ ∧ ContinuousOn G S ∧
      TendstoUniformlyOn (F ∘ φ) G atTop S := by
  classical
  let : CompactSpace S := isCompact_iff_compactSpace.mp hs
  let f := fun i (x : S) => F i x.val
  have h : Equicontinuous f := by
    intro x
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    have hc : Continuous (fun y : S => m (dist (x:E) (y:E))) := by fun_prop
    have hl : m (dist (x:E) (x:E)) < ε := by rwa [dist_self,h0]
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hl)] with y hy
    intro i
    exact (he i x x.property y y.property).trans_lt hy
  let B : ℕ → C(S,Y) := fun i => ⟨f i,h.continuous i⟩
  let : T2Space (UniformOnFun S Y {K | IsCompact K}) :=
    UniformOnFun.t2Space_of_covering (eq_univ_iff_forall.mpr fun x =>
      mem_sUnion_of_mem (mem_singleton x) isCompact_singleton)
  have hc : IsCompact (closure (range B)) := by
    apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (F := fun g : C(S,Y) => (g : S → Y))
      (𝔖 := {K | IsCompact K}) (fun _ hh => hh)
      ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
    · intro K _
      apply Equicontinuous.equicontinuousOn
      intro x
      rw [Metric.equicontinuousAt_iff_right]
      intro ε hε
      filter_upwards [Metric.equicontinuousAt_iff_right.mp (h x) ε hε] with y hy
      rintro ⟨_,i,rfl⟩
      exact hy i
    intro _ _ x _
    refine ⟨closedBall 0 C,isCompact_closedBall _ _,?_⟩
    rintro _ ⟨i,rfl⟩
    exact mem_closedBall_zero_iff.mpr (hb i x x.property)
  obtain ⟨g,_,φ,hφ,ht⟩ := hc.tendsto_subseq (fun i => subset_closure (mem_range_self (f:=B) i))
  have hl : TendstoLocallyUniformly (f ∘ φ) g atTop :=
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp ht
  have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (isCompact_univ : IsCompact (univ : Set S))).mp hl.tendstoLocallyUniformlyOn
  let G := fun x => if hx : x ∈ S then g ⟨x,hx⟩ else 0
  refine ⟨G,φ,hφ,?_,?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have heq : S.domRestrict G = ⇑g := by
      funext x
      exact dite_eq_left x.property
    rw [heq]
    exact g.continuous
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε hε] with i hi
  intro x hx
  unfold G
  rw [dite_eq_left hx]
  exact hi ⟨x,hx⟩ (mem_univ _)

end P21481
