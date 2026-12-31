import P21481.GaugeDomain
import P21481.GaugeFiniteConjugate
import P21481.HomogeneousBallOfWeightedVariance
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}

theorem gauge_epigraph (hc : Convex ℝ K) (h0 : 0 ∈ K) (hk : IsCompact K)
    (hn : (interior K).Nonempty) (d : ℕ) (t : ℝ) (ht : 0 < t) :
    t • K = {z | (z,t^(d+1)) ∈ closure {p : E × ℝ |
      p.1 ∈ interior (gaugeDomain K) ∧ gauge K p.1 ^ (d+1) ≤ p.2}} := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    have hx' : x ∈ closure (interior K) := by
      rw [hc.closure_interior_eq_closure_of_nonempty_interior hn]
      exact subset_closure hx
    let f := fun y : E => (t • y,t^(d+1))
    have hf : Continuous f := by unfold f; fun_prop
    apply closure_mono _ (image_closure_subset_closure_image hf (mem_image_of_mem f hx'))
    rintro _ ⟨y,hy,rfl⟩
    have hm : t • y ∈ interior (t • K) := by
      rw [interior_smul₀ ht.ne']
      exact smul_mem_smul_set hy
    have hs : t • K ⊆ gaugeDomain K := fun _ h => ⟨t,ht,h⟩
    exact ⟨interior_mono hs hm,pow_le_pow_left₀ (gauge_nonneg _)
      (gauge_le_of_mem ht.le (interior_subset hm)) _⟩
  · intro hz
    have hm (s : ℝ) (hs : t < s) : z ∈ s • K := by
      have hu : IsClosed {p : E × ℝ | s^(d+1) ≤ p.2} := isClosed_le continuous_const continuous_snd
      have hv : IsClosed {p : E × ℝ | p.1 ∈ s • K} :=
        (hk.smul s).isClosed.preimage continuous_fst
      have he : (z,t^(d+1)) ∈ {p : E × ℝ | s^(d+1) ≤ p.2} ∪ {p : E × ℝ | p.1 ∈ s • K} := by
        refine closure_minimal ?_ (hu.union hv) hz
        rintro p ⟨hp,hg⟩
        rcases le_or_gt (s^(d+1)) p.2 with h|h
        · exact Or.inl h
        exact Or.inr (gauge_domain_mem hc h0 (interior_subset hp)
          (lt_of_not_ge fun hh => h.not_ge ((pow_le_pow_left₀ (ht.trans hs).le hh _).trans hg)))
      exact he.resolve_left (not_le.mpr (pow_lt_pow_left₀ hs ht.le (Nat.succ_ne_zero d)))
    rw [mem_smul_set_iff_inv_smul_mem₀ ht.ne']
    have hu : Tendsto (fun s : ℝ => s⁻¹ • z) (𝓝[>] t) (𝓝 (t⁻¹ • z)) :=
      ((tendsto_id.inv₀ ht.ne').smul tendsto_const_nhds).mono_left nhdsWithin_le_nhds
    apply hk.isClosed.mem_of_tendsto hu
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (mem_smul_set_iff_inv_smul_mem₀ (ht.trans hs).ne' K z).mp (hm s hs)

end P21481
