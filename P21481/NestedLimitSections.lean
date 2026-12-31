import P21481.BodyLimit
open Set Metric Filter Topology TopologicalSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E]

theorem limit_section_nested [InnerProductSpace ℝ E] (u : ℕ → E → ℝ)
    (A : ℕ → ℝ → NonemptyCompacts E) (B : ℝ → NonemptyCompacts E)
    (ha : ∀ i t, 0 < t → (A i t : Set E) = sectionAt univ (u i) t)
    (hA : ∀ t, 0 < t → Tendsto (fun i => A i t) atTop (𝓝 (B t))) :
    MonotoneOn (fun t => (B t : Set E)) (Ioi 0) := by
  intro v hv w hw hvw x hx
  obtain ⟨p,hp,ht⟩ := body_limit_approx (hA v hv) hx
  apply body_limit_mem (hA w hw) ht
  intro i
  have hi : p i ∈ (A i v : Set E) := hp i
  change p i ∈ (A i w : Set E)
  rw [ha i v hv] at hi
  rw [ha i w hw]
  exact fun z hz => (hi z hz).trans hvw

theorem right_section_inter {B : ℝ → NonemptyCompacts E} {v : ℝ} (hv : 0 < v)
    (hm : MonotoneOn (fun t => (B t : Set E)) (Ioi 0))
    (ht : Tendsto B (𝓝[>] v) (𝓝 (B v))) :
    (⋂ w > v, (B w : Set E)) = B v := by
  ext x
  constructor
  · intro hx
    apply ((B v).isCompact.isClosed.mem_iff_infDist_zero (B v).nonempty).mpr
    have hd := ((TopologicalSpace.NonemptyCompacts.lipschitz_infDist_const x).continuous.tendsto
      (B v)).comp ht
    apply tendsto_nhds_unique hd
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (infDist_zero_of_mem (mem_iInter₂.mp hx w hw)).symm
  exact fun hx => mem_iInter₂.mpr fun w hw => hm hv (hv.trans hw) hw.le hx

end P21481
