import P21481.CompactPushLimit
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {K : Set E} {u f : E → ℝ}

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem dir_compact_cover {S : Set E} (ho : IsOpen S) (hsk : S ⊆ K)
    (hk : IsCompact K) :
    ∃ F : ℕ → Set E, (∀ n, IsCompact (F n)) ∧ (⋃ n, F n) = S := by
  let r (n : ℕ) := 1/((n:ℝ)+1)
  let F (n : ℕ) := K ∩ ⋂ y ∈ Sᶜ, {x : E | r n ≤ dist y x}
  refine ⟨F,fun n => hk.inter_right (isClosed_iInter fun y =>
    isClosed_iInter fun _ => isClosed_le continuous_const (continuous_const.dist continuous_id)),?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨n,_,hn⟩ := mem_iUnion.mp hx
    by_contra h
    have hi : r n ≤ dist x x := mem_iInter₂.mp hn x h
    rw [dist_self] at hi
    exact (lt_irrefl (0:ℝ)) (lt_of_lt_of_le (by unfold r; positivity) hi)
  intro hx
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp ho x hx
  obtain ⟨n,hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds hε)).exists
  refine mem_iUnion.mpr ⟨n,hsk hx,mem_iInter₂.mpr ?_⟩
  intro y hy
  exact le_of_not_gt fun h => hy (he (mem_ball.mpr (lt_trans h hn)))

variable [MeasurableSpace E] [BorelSpace E]

theorem dir_finite_tests {S : Set E} (ho : IsOpen S)
    (σ ν : Measure E) [IsFiniteMeasure σ] [IsFiniteMeasure ν]
    (he : ∀ g : E → ℝ, Continuous g → HasCompactSupport g → (∀ x, 0 ≤ g x) →
      (∀ x ∉ S, g x = 0) → (∫ x, g x ∂σ) = ∫ x, g x ∂ν) :
    σ.restrict S = ν.restrict S := by
  have h (g : E → ℝ) (hg : Continuous g) (hc : HasCompactSupport g)
      (hn : ∀ x, 0 ≤ g x) (hz : ∀ x ∉ S, g x = 0) :
      (∫⁻ x, ENNReal.ofReal (g x) ∂σ) = ∫⁻ x, ENNReal.ofReal (g x) ∂ν := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hg.integrable_of_hasCompactSupport hc)
      (Eventually.of_forall hn), he g hg hc hn hz,
      ofReal_integral_eq_lintegral_ofReal (hg.integrable_of_hasCompactSupport hc)
        (Eventually.of_forall hn)]
  have h1 : σ.restrict S ≤ ν := restrict_le_of_local_tests ho
    (fun _ hs _ => ⟨S,ho,hs,fun g hg hc hn hz => (h g hg hc hn hz).le⟩)
  have h2 : ν.restrict S ≤ σ := restrict_le_of_local_tests ho
    (fun _ hs _ => ⟨S,ho,hs,fun g hg hc hn hz => (h g hg hc hn hz).ge⟩)
  ext A hA
  have a := h1 (A ∩ S)
  have b := h2 (A ∩ S)
  rw [Measure.restrict_apply (hA.inter ho.measurableSet),inter_assoc,inter_self] at a b
  rw [Measure.restrict_apply hA,Measure.restrict_apply hA]
  exact le_antisymm a b
end P21481
