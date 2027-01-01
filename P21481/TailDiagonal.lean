import P21481.HeightAscoli
open Set Metric Filter Topology TopologicalSpace
namespace P21481
variable {X : Type*} [TopologicalSpace X] [MetrizableSpace X]

theorem tail_diagonal (A : ℕ → Set X) {u : ℕ → X} (hu : ∀ n, u n ∈ closure (A n)) :
    ∃ v : ℕ → X, (∀ n, v n ∈ A n) ∧
      ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ x : X,
        (Tendsto (v ∘ φ) atTop (𝓝 x) ↔ Tendsto (u ∘ φ) atTop (𝓝 x)) := by
  let := metrizableSpaceMetric X
  have h (n : ℕ) : ∃ y ∈ A n, dist (u n) y < 1/((n:ℝ)+1) :=
    Metric.mem_closure_iff.mp (hu n) _ (by positivity)
  choose v hv hd using h
  refine ⟨v,hv,?_⟩
  intro φ hφ x
  have hh : Tendsto (fun n => dist (u n) (v n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun n => (hd n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have ht : Tendsto (fun n => dist ((u ∘ φ) n) ((v ∘ φ) n)) atTop (𝓝 0) :=
    hh.comp hφ.tendsto_atTop
  exact ⟨fun H => H.congr_dist (by convert ht using 1; funext n; exact dist_comm _ _),fun H => H.congr_dist ht⟩

theorem compact_tail_limits (A : ℕ → Set X)
    (hs : ∀ v : ℕ → X, (∀ n, v n ∈ A n) →
      ∃ x : X, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (v ∘ φ) atTop (𝓝 x)) :
    IsCompact (⋂ n, closure (A n)) := by
  apply isCompact_iff_isSeqCompact.mpr
  intro u hu
  obtain ⟨v,hv,ht⟩ := tail_diagonal A (u:=u) (fun n => mem_iInter.mp (hu n) n)
  obtain ⟨x,φ,hφ,hx⟩ := hs v hv
  have hm := (ht φ hφ x).mp hx
  exact ⟨x,(isClosed_iInter fun _ => isClosed_closure).mem_of_tendsto hm
    (Eventually.of_forall fun n => hu (φ n)),φ,hφ,hm⟩

end P21481
