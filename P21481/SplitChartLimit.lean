import P21481.SplitLateRound
import P21481.SplitChartPlane
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {d : ℕ}

open TopologicalSpace
variable [NeZero d] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure]

theorem split_chart_limit
    (alex : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, AlexandrovExpansion (Measure.addHaar : Measure V))
    (bl : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, ScalarBrascampLieb (Measure.addHaar : Measure V))
    (bm' : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, OpenBrunnMinkowski (Measure.addHaar : Measure V))
    (bm : ∀ W : Submodule ℝ E, OpenBrunnMinkowski (Measure.addHaar : Measure W))
    (hd : Module.finrank ℝ E = d)
    (u : EntirePotential μ) (L : ℝ → E ≃ₗ[ℝ] E) (a : ℝ → E) (hf : SectionFrames u.f L a)
    (p : ∀ t, PrincipalFrame (L t) d) (k : Fin d) (hs : AxisSplitting u.f L p k)
    (hu : u.Pinched 0) (hk : 0 < k.val)
    (V : Submodule ℝ E)
    (hv : Tendsto (fun t => (longPlane (p t).w k.val).starProjection) atTop (𝓝 V.starProjection)) :
    ∃ X : C(Ioi (0:ℝ), NonemptyCompacts E),
      (∀ v, (X v : Set E) = V.subtype '' closedBall 0 ((1/2)*v.val^((k.val:ℝ)+1)⁻¹)) ∧
      ∀ (t : ℕ → ℝ), (∀ i, 0 < t i) → Tendsto t atTop atTop →
        ∃ A : ℕ → C(Ioi (0:ℝ), NonemptyCompacts E),
          (∀ i, PhysicalChart u.f (t i) (A i)) ∧ Tendsto A atTop (𝓝 X) := by
  have chart (t : ℕ → ℝ) (ht : ∀ i, 0 < t i) :
      ∃ A : ℕ → C(Ioi (0:ℝ), NonemptyCompacts E), ∀ i, PhysicalChart u.f (t i) (A i) := by
    choose A hA using fun i => physical_chart_exists (ht i) u.nonneg
      (u.section_diameter_positive (by norm_num) hu)
    exact ⟨A,hA⟩
  have identify {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
      {A : ℕ → C(Ioi (0:ℝ), NonemptyCompacts E)}
      (hp : ∀ n, PhysicalChart u.f (t n) (A n))
      {Y : C(Ioi (0:ℝ), NonemptyCompacts E)} (hY : Tendsto A atTop (𝓝 Y)) :
      ∀ v, (Y v : Set E) = V.subtype '' closedBall 0 ((1/2)*v.val^((k.val:ℝ)+1)⁻¹) := by
    have hy : Y ∈ lateFamily (fun _ => rotatedInputs u) (fun _ => 1) :=
      lateFamily_of_sequence (i:=id) tendsto_id (t:=t) (by simpa using ht)
        (fun _ => ⟨LinearIsometryEquiv.refl ℝ E,rfl⟩) hp hY
    have h := split_late_round alex bl bm' bm hd u L a hf p k hs hy hu hk
    rw [split_chart_plane u L a hf p k hs V hv ht hp hY] at h
    exact h
  let s := fun i : ℕ => (i:ℝ)+1
  have htop : Tendsto s atTop atTop :=
    tendsto_atTop_mono (fun i => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  obtain ⟨B,hB⟩ := chart s (fun i => by unfold s; positivity)
  obtain ⟨X,φ,hφ,hX⟩ := physical_chart_subseq (A:=B) (fun n => ⟨_,_,hB n⟩)
  have hr := identify (htop.comp hφ.tendsto_atTop) (A:=B ∘ φ) (fun i => hB (φ i)) hX
  refine ⟨X,hr,?_⟩
  intro t ht htt
  obtain ⟨A,hA⟩ := chart t ht
  refine ⟨A,hA,?_⟩
  apply tendsto_of_subseq_tendsto
  intro ψ hψ
  obtain ⟨Y,σ,hσ,hY⟩ := physical_chart_subseq (A:=A ∘ ψ) (fun n => ⟨_,_,hA (ψ n)⟩)
  have he := identify ((htt.comp hψ).comp hσ.tendsto_atTop) (A:=(A ∘ ψ) ∘ σ)
    (fun i => hA (ψ (σ i))) hY
  have eq : Y = X := by
    apply ContinuousMap.ext
    intro v
    exact NonemptyCompacts.ext ((he v).trans (hr v).symm)
  subst Y
  exact ⟨σ,hY⟩

end P21481
