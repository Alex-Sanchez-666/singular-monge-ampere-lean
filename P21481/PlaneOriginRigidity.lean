import P21481.ContactDimension
import P21481.StrictSlopeOfProjectedMass
import P21481.SingletonPoint
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {f : E → ℝ}

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem plane_origin_rigidity (μ : Measure E) [μ.IsAddHaarMeasure]
    (hd : Module.finrank ℝ E = 2) (hc : ConvexOn ℝ univ f)
    (hz : f 0 = 0) (hn : ∀ z, 0 ≤ f z) (hm : ComparableMA μ univ f) :
    (∀ x : E, x ≠ 0 → 0 < f x) ∧ slopes univ f 0 = {(0:E)} := by
  have hdim := contact_dimension μ hd.ge isOpen_univ (mem_univ _) hc hz (fun z _ => hn z) hm
  constructor
  · intro x hx
    apply (hn x).lt_of_ne
    intro he
    let V := Submodule.span ℝ {z ∈ (univ : Set E) | f z = 0}
    have hv : x ∈ V := Submodule.subset_span ⟨mem_univ x,he.symm⟩
    let : Nontrivial V := ⟨⟨⟨x,hv⟩,0,fun heq => hx (congrArg Subtype.val heq)⟩⟩
    have hV : 0 < Module.finrank ℝ V := Module.finrank_pos
    change 2 * Module.finrank ℝ V < _ at hdim
    omega
  obtain ⟨m,L,_,_,_,_,_,_,hlocal,_⟩ :=
    local_regularity μ (by norm_num : 2 ≤ 2) hd univ f isOpen_univ (mem_univ _) hc hm
  have hzero : (0:E) ∈ slopes univ f 0 := by
    intro z _
    simpa [hz] using hn z
  have huniq (p : E) (hp : p ∈ slopes univ f 0) : p = m := by
    have h := hlocal.self_of_nhds.2.2 p hp
    norm_num at h
    exact sub_eq_zero.mp h
  ext p
  exact ⟨fun hp => (huniq p hp).trans (huniq 0 hzero).symm,fun hp => by
    rw [mem_singleton_iff.mp hp]; exact hzero⟩

end
end P21481
