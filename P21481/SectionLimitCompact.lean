import P21481.SectionUniformBounds
import P21481.PackedVolumeLe
import P21481.DepthTiltSlopes
import P21481.BoundaryNormal
import P21481.CompactModulusSubsequence
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u ρ : E → ℝ} {D : Set E} {x z p : E} {r R : ℝ}


omit [InnerProductSpace ℝ E] in
theorem section_limit_compact {S : ℕ → Set E} {v : ℕ → E → ℝ} {G : E → ℝ}
    (hg : Continuous G)
    (ht : TendstoLocallyUniformly (fun i x => -(S i).indicator (v i) x) G atTop)
    {K : Set E} (hk : IsCompact K) (hs : K ⊆ {x | 0 < G x}) :
    (∀ᶠ i in atTop, K ⊆ S i) ∧ TendstoUniformlyOn v (fun x => -G x) atTop K := by
  have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hk).mp ht.tendstoLocallyUniformlyOn
  have hi : ∀ᶠ i in atTop, K ⊆ S i := by
    rcases K.eq_empty_or_nonempty with h|h
    · exact Eventually.of_forall fun i => by rw [h]; exact empty_subset _
    obtain ⟨x,hx,hm⟩ := hk.exists_isMinOn h hg.continuousOn
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu (G x) (hs hx)] with i hε
    intro y hy
    by_contra hn
    have he := hε y hy
    rw [indicator_of_notMem hn,neg_zero,dist_zero_right,Real.norm_eq_abs] at he
    exact he.not_ge ((show G x ≤ G y from hm hy).trans (le_abs_self _))
  refine ⟨hi,Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε he
  filter_upwards [hi,Metric.tendstoUniformlyOn_iff.mp hu ε he] with i hsub h
  intro x hx
  have hh := h x hx
  rw [indicator_of_mem (hsub hx),Real.dist_eq,sub_neg_eq_add] at hh
  rw [Real.dist_eq,show -G x - v i x = -(G x + v i x) by ring,abs_neg]
  exact hh
end P21481
