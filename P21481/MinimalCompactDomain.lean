import Mathlib.Order.Zorn
import Mathlib.Topology.Compactness.Compact
open Set
namespace P21481

/-- Choose an inclusion-minimal domain below a given member.
Only upper constraints on the domain need to define closed sets. -/
theorem minimal_compact_domain {X E : Type*} [TopologicalSpace X]
    {K : Set X} (hk : IsCompact K) (D : X → Set E)
    (hclosed : ∀ x ∈ K, IsClosed {y | y ∈ K ∧ D y ⊆ D x}) {x : X} (hx : x ∈ K) :
    ∃ y ∈ K, D y ⊆ D x ∧ ∀ z ∈ K, D z ⊆ D y → D y ⊆ D z := by
  have hb : ∀ c ⊆ D '' K, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ m ∈ D '' K, ∀ s ∈ c, m ⊆ s := by
    intro c hc hchain hne
    let _ : Nonempty c := hne.to_subtype
    let T := fun i : c => {y | y ∈ K ∧ D y ⊆ (i : Set E)}
    have hdir : Directed (· ⊇ ·) T := by
      intro i j
      rcases hchain.total i.property j.property with h|h
      · exact ⟨i,Subset.rfl,fun y hy => ⟨hy.1,hy.2.trans h⟩⟩
      · exact ⟨j,fun y hy => ⟨hy.1,hy.2.trans h⟩,Subset.rfl⟩
    have ht (i : c) : (T i).Nonempty ∧ IsClosed (T i) := by
      obtain ⟨y,hy,he⟩ := hc i.property
      unfold T
      rw [← he]
      exact ⟨⟨y,hy,Subset.rfl⟩,hclosed y hy⟩
    obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      T hdir (fun i => (ht i).1)
      (fun i => hk.of_isClosed_subset (ht i).2 (fun _ h => h.1)) (fun i => (ht i).2)
    obtain ⟨s,hs⟩ := hne
    exact ⟨D z,⟨z,(mem_iInter.mp hz ⟨s,hs⟩).1,rfl⟩,
      fun t ht' => (mem_iInter.mp hz ⟨t,ht'⟩).2⟩
  obtain ⟨m,hm,hmin⟩ := zorn_superset_nonempty (D '' K) hb (D x) ⟨x,hx,rfl⟩
  obtain ⟨y,hy,rfl⟩ := hmin.1
  exact ⟨y,hy,hm,fun z hz hs => hmin.2 ⟨z,hz,rfl⟩ hs⟩

end P21481
