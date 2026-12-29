import Mathlib.Topology.Homeomorph.Lemmas
open Set Topology
namespace P21481
variable {E : Type*} [TopologicalSpace E] [T2Space E]

theorem compact_image_descend {K D : Set E} {Q F : E → E}
    (hk : IsCompact K) (hq : ContinuousOn Q K) (hc : ContinuousOn (F ∘ Q) K)
    (hi : InjOn F (Q '' K)) (he : F '' (Q '' K) = D) :
    Nonempty ((Q '' K) ≃ₜ D) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let : CompactSpace (Q '' K) := isCompact_iff_compactSpace.mp (hk.image_of_continuousOn hq)
  let q : K → Q '' K := fun x => ⟨Q x,mem_image_of_mem _ x.property⟩
  have hs : Function.Surjective q := by
    rintro ⟨y,x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  have hq' : Continuous q := (continuousOn_iff_continuous_domRestrict.mp hq).subtype_mk _
  have hsub : MapsTo F (Q '' K) D := fun _ h => he ▸ mem_image_of_mem _ h
  let f : (Q '' K) → D := fun y => ⟨F y,hsub y.property⟩
  have hf : Continuous f := by
    apply (IsQuotientMap.of_surjective_continuous hs hq').continuous_iff.mpr
    exact (continuousOn_iff_continuous_domRestrict.mp hc).subtype_mk _
  have hb : Function.Bijective f := by
    constructor
    · exact fun x y h => Subtype.ext (hi x.property y.property (congrArg Subtype.val h))
    intro y
    have hy : y.val ∈ F '' (Q '' K) := he.symm ▸ y.property
    obtain ⟨z,hz,he'⟩ := hy
    exact ⟨⟨z,hz⟩,Subtype.ext he'⟩
  let e := Equiv.ofBijective f hb
  exact ⟨e.toHomeomorphOfContinuousClosed hf hf.isClosedMap⟩
end P21481
