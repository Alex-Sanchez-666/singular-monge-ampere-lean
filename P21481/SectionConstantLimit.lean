import P21481.SectionExactSqueeze
import P21481.SectionCompactnessMass
import P21481.OneSided
import P21481.ExposedTest
import P21481.AffineTilt
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {D A : Set E} {u : E → ℝ} {x y p : E}

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem section_constant_limit {S : ℕ → Set E} {v f : ℕ → E → ℝ} {c : ℝ}
    (ho : IsOpen D) (hd : Bornology.IsBounded D) (hc : ConvexOn ℝ D u)
    (hopen : ∀ i, IsOpen (S i)) (hv : ∀ i, ConvexOn ℝ (S i) (v i))
    (ht : ∀ L ⊆ D, IsCompact L →
      (∀ᶠ i in atTop, L ⊆ S i) ∧ TendstoUniformlyOn v u atTop L)
    (hf : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x ∈ S i, |f i x - c| ≤ ε)
    (hm : ∀ i B, B ⊆ S i → MeasurableSet B →
      μ (slopeImage (S i) (v i) B) = ∫⁻ y in B, ENNReal.ofReal (f i y) ∂μ)
    (hs : A ⊆ D) (ha : MeasurableSet A) :
    μ (slopeImage D u A) = ENNReal.ofReal c * μ A := by
  apply section_exact_squeeze (ne_top_of_le_ne_top hd.isCompact_closure.measure_lt_top.ne
    (measure_mono (hs.trans subset_closure)))
  intro ε he
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hf ε he)
  let t := fun i : ℕ => N+i
  have htt : Tendsto t atTop atTop := tendsto_atTop_mono (fun i => Nat.le_add_left i N) tendsto_id
  have hh (i : ℕ) (w : E) (hw : w ∈ S (t i)) :
      c-ε ≤ f (t i) w ∧ f (t i) w ≤ c+ε := by
    have h := abs_le.mp (hN (t i) (Nat.le_add_right N i) w hw)
    constructor <;> linarith
  have htail (L : Set E) (hL : L ⊆ D) (hk : IsCompact L) :
      (∀ᶠ i in atTop, L ⊆ (S ∘ t) i) ∧ TendstoUniformlyOn (v ∘ t) u atTop L := by
    obtain ⟨hi,hu⟩ := ht L hL hk
    refine ⟨htt.eventually hi,Metric.tendstoUniformlyOn_iff.mpr ?_⟩
    intro δ hδ
    exact htt.eventually (Metric.tendstoUniformlyOn_iff.mp hu δ hδ)
  exact section_limit_order μ (S:=S ∘ t) (v:=v ∘ t)
    (α:=(c-ε).toNNReal • μ) (β:=(c+ε).toNNReal • μ)
    ho hc (fun i => hopen (t i)) (fun i => hv (t i)) htail
    (fun i B hB hB' => section_density_order μ (hh i) hB hB' (hm (t i) B hB hB')) hs ha
end P21481
