import P21481.ProjectedHeight
import P21481.GapMassBound
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem projected_sublevel {V : Type*} [TopologicalSpace V] [T2Space V]
    {B : ℝ → NonemptyCompacts E} (hm : MonotoneOn (fun t => (B t : Set E)) (Ioi 0))
    {P : E → V} (hp : Continuous P) {G : V → ℝ}
    (hg : ∀ x ∈ heightDomain B, limitHeight B x = G (P x))
    {v : ℝ} (hv : 0 < v) (ht : Tendsto B (𝓝[>] v) (𝓝 (B v)))
    (hc : Convex ℝ (B v : Set E)) (hi : (interior (B v : Set E)).Nonempty) :
    P '' (B v : Set E) =
      {z | (z,v) ∈ closure {p : V × ℝ | p.1 ∈ P '' heightDomain B ∧ G p.1 ≤ p.2}} := by
  let S := {p : V × ℝ | p.1 ∈ P '' heightDomain B ∧ G p.1 ≤ p.2}
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    have hx' : x ∈ closure (interior (B v : Set E)) := by
      rw [hc.closure_interior_eq_closure_of_nonempty_interior hi]
      exact subset_closure hx
    have hh : closure (interior (B v : Set E)) ⊆ (fun y => (P y,v)) ⁻¹' closure S := by
      apply closure_minimal _ (isClosed_closure.preimage (hp.prodMk continuous_const))
      intro y hy
      have hd : y ∈ heightDomain B := ⟨v,hv,hy⟩
      apply subset_closure
      refine ⟨⟨y,hd,rfl⟩,?_⟩
      change G (P y) ≤ v
      rw [← hg y hd]
      exact csInf_le (show BddBelow {t : ℝ | 0 < t ∧ y ∈ (B t : Set E)} from
        ⟨0,fun _ h => h.1.le⟩) (show v ∈ {t : ℝ | 0 < t ∧ y ∈ (B t : Set E)} from
        ⟨hv,interior_subset hy⟩)
    exact hh hx'
  intro z hz
  by_contra hn
  have hu : IsOpen {x | P x ≠ z} := isOpen_ne_fun hp continuous_const
  have hs : (B v : Set E) ⊆ {x | P x ≠ z} := fun x hx he => hn ⟨x,hx,he⟩
  have ha : ∀ᶠ w in 𝓝[>] v, (B w : Set E) ⊆ {x | P x ≠ z} :=
    ht ((NonemptyCompacts.isOpen_subsets_of_isOpen hu).mem_nhds hs)
  obtain ⟨w,hw,hw'⟩ := (ha.and self_mem_nhdsWithin).exists
  have hn' : z ∉ P '' (B w : Set E) := by
    rintro ⟨x,hx,he⟩
    exact hw hx he
  have ho := ((B w).isCompact.image hp).isClosed.isOpen_compl.prod (isOpen_Iio (a := w))
  obtain ⟨⟨_,r⟩,⟨hz',hr⟩,⟨⟨x,hx,rfl⟩,hle⟩⟩ :=
    mem_closure_iff.mp (show (z,v) ∈ closure S from hz) _ ho ⟨hn',hw'⟩
  apply hz'
  refine ⟨x,?_,rfl⟩
  by_contra h
  have he := hg x hx
  obtain ⟨t,ht',hx'⟩ := hx
  have hf := height_layer_floor B hm ht' (interior_subset hx') (Or.inr ⟨hv.trans hw',h⟩)
  exact (lt_of_le_of_lt (he.le.trans hle) hr).not_ge hf

end P21481
