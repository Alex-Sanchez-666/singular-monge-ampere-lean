import P21481.RankLimit
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {e x y : E} {W : Set V}

variable {C : Set E} {F : E → E} {d : ℕ}

theorem rankSublevel_image_closed (hd : 0 < d)
    (hC : ∀ z ∈ C, ∀ r : ℝ, 0 < r → r • z ∈ C)
    (hF : ∀ z ∈ C, ∀ r : ℝ, 0 < r → F (r • z) = r^d • F z)
    (hm : ∀ y ∈ C, ∀ z ∈ C, ⟪F y - F z,y-z⟫ ≥ 0)
    (hb : Bornology.IsBounded (rankSublevel C F))
    (hs : closure (rankSublevel C F) ⊆ insert 0 C)
    (hc : ∀ z ∈ C, ContinuousAt F z) :
    closure (F '' rankSublevel C F) ∩ (ball (0:E) 1 \ outerNormals C 0) ⊆
      F '' rankSublevel C F := by
  rintro x ⟨hx,hb',hn⟩
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp hx
  choose u hu he using hv
  obtain ⟨z,hz,φ,hφ,hl⟩ := hb.isCompact_closure.tendsto_subseq
    (fun n => subset_closure (hu n))
  have hf : Tendsto (F ∘ (u ∘ φ)) atTop (𝓝 x) := by
    have hh : F ∘ u = v := funext he
    rw [← Function.comp_assoc,hh]
    exact ht.comp hφ.tendsto_atTop
  rcases hs hz with rfl|hz'
  · exact (hn (rankLimit_normal hd hC hF hm (fun n => (hu (φ n)).1) hl hf)).elim
  have h : F z = x := tendsto_nhds_unique ((hc z hz').tendsto.comp hl) hf
  exact ⟨z,⟨hz',by rw [h]; exact mem_ball_zero_iff.mp hb'⟩,h⟩
end P21481
