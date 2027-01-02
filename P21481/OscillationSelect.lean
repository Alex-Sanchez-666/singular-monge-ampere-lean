import P21481.MedianMassError
open MeasureTheory Set Metric Filter Topology
namespace P21481

theorem oscillation_select {f : ℝ → ℝ → ℝ} {c C : ℝ} (hc : 0 < c) (hC : c ≤ C)
    (hn : ∀ a r, 0 ≤ f a r)
    (hb : ∀ r < 1, f 0 r ≤ C ∧ ∀ a b, f b r ≤ f a r + |max c (min C a)-b|)
    (ho : liminf (fun r => ⨅ a : ℝ, f a r) (𝓝[>] 0) = 0) :
    ∃ b > (0:ℝ), ∀ ε > (0:ℝ), ∃ r ∈ Ioo (0:ℝ) 1, f b r < ε := by
  have hr : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioo (0:ℝ) 1 :=
    (show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
      (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds one_pos))
  have hu : ∀ᶠ r : ℝ in 𝓝[>] 0, (⨅ a : ℝ, f a r) ≤ C := by
    filter_upwards [hr] with r h
    have hbd : BddBelow (range fun a => f a r) := by
      refine ⟨0,?_⟩
      rintro _ ⟨a,rfl⟩
      exact hn a r
    exact (ciInf_le hbd 0).trans (hb r h.2).1
  let t := fun n : ℕ => 1/((n:ℝ)+1)
  have ex (n : ℕ) : ∃ a r : ℝ, r ∈ Ioo (0:ℝ) 1 ∧ f a r < t n := by
    have ht : liminf (fun r => ⨅ a : ℝ, f a r) (𝓝[>] 0) < t n := by
      rw [ho]; unfold t; positivity
    obtain ⟨r,h,h'⟩ := ((frequently_lt_of_liminf_lt
      (isCoboundedUnder_ge_of_eventually_le _ hu) ht).and_eventually hr).exists
    obtain ⟨a,ha⟩ := exists_lt_of_ciInf_lt h
    exact ⟨a,r,h',ha⟩
  choose a r h using ex
  let k := fun n => max c (min C (a n))
  have hk (n : ℕ) : k n ∈ Icc c C :=
    ⟨le_max_left _ _,max_le hC (min_le_left _ _)⟩
  obtain ⟨b,hb',φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq hk
  refine ⟨b,hc.trans_le hb'.1,?_⟩
  intro ε he
  have ht' : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n,h1,h2⟩ := (((ht'.comp hφ.tendsto_atTop).eventually
    (gt_mem_nhds (half_pos he))).and (ht.eventually (ball_mem_nhds b (half_pos he)))).exists
  change t (φ n) < ε/2 at h1
  change dist (k (φ n)) b < ε/2 at h2
  rw [Real.dist_eq] at h2
  obtain ⟨h3,h4⟩ := h (φ n)
  refine ⟨_,h3,lt_of_le_of_lt ((hb _ h3.2).2 (a (φ n)) b) ?_⟩
  exact (add_lt_add (h4.trans h1) h2).trans_eq (add_halves ε)
end P21481
