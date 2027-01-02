import P21481.SectionExtensionAscoli
import P21481.SectionLimitDomain
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u ρ : E → ℝ} {D : Set E} {x z p : E} {r R : ℝ}

variable [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {a b : ℝ}

theorem section_compactness (ha : 0 < a) (hR : 0 < R)
    (z : E) (S : ℕ → Set E) (v f : ℕ → E → ℝ)
    (ho : ∀ i, IsOpen (S i)) (hin : ∀ i, ball z r ⊆ S i) (hout : ∀ i, S i ⊆ ball z R)
    (hu : ∀ i, ZeroBoundaryConvex (S i) (v i))
    (hf : ∀ i y, y ∈ S i → a ≤ f i y ∧ f i y ≤ b)
    (hm : ∀ i A, A ⊆ S i → MeasurableSet A →
      μ (slopeImage (S i) (v i) A) = ∫⁻ y in A, ENNReal.ofReal (f i y) ∂μ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ G : E → ℝ, Continuous G ∧
      TendstoLocallyUniformly (fun i x => -(S (φ i)).indicator (v (φ i)) x) G atTop ∧
      IsOpen {x | 0 < G x} ∧ ball z r ⊆ {x | 0 < G x} ∧ {x | 0 < G x} ⊆ ball z R ∧
      ZeroBoundaryConvex {x | 0 < G x} (fun x => -G x) := by
  obtain ⟨φ,hφ,G,hG,ht⟩ := section_extension_ascoli μ hR b (fun _ => z) S v f ho hout hu
    (fun i y hy => (hf i y hy).2) (fun i => hm i _ Subset.rfl (ho i).measurableSet)
  have hlim (x : E) := ht.tendstoLocallyUniformlyOn.tendsto_at (mem_univ x)
  obtain ⟨hop,hv,hi⟩ := section_limit_domain (S:=S ∘ φ) (v:=v ∘ φ)
    (fun i => (hu (φ i)).1) hG hlim
  refine ⟨φ,hφ,G,hG,ht,hop,?_,?_,hv⟩
  · intro y hy
    obtain ⟨s,hs,hs'⟩ := Metric.isOpen_iff.mp isOpen_ball y hy
    obtain ⟨_,δ,_,_,hδ,_,hb⟩ := section_uniform_bounds μ ha b (half_pos hs) hR
    have hl : δ ≤ G y := by
      apply ge_of_tendsto (hlim y)
      filter_upwards with i
      have h := (hb z _ _ _ (ho (φ i)) (hout _) (hu _) (hf _) (hm _)).2 y
        (by rw [show 2*(s/2) = s by ring]; exact hs'.trans (hin _))
      simp only [indicator_of_mem (hin (φ i) hy)]
      linarith [h.1]
    exact hδ.trans_le hl
  intro y hy
  obtain ⟨i,hi'⟩ := (hi y hy).exists
  exact hout (φ i) hi'
end P21481
