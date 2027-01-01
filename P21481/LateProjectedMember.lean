import P21481.ChartProjectedMember
import P21481.RotatedLateRankDrop
import P21481.LeastProjectedFull
import P21481.LateFamilyNonempty
import P21481.IntegratedVolumeLimit
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open TopologicalSpace
open scoped ENNReal Pointwise
variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

theorem late_projected_member
    (bm : ∀ W : Submodule ℝ E, OpenBrunnMinkowski (Measure.addHaar : Measure W))
    (hd : 1 < Module.finrank ℝ E)
    (u : ℕ → EntirePotential μ) {ε : ℕ → ℝ} (he : ∀ i, ε i ≤ 1/2)
    (ht : Tendsto ε atTop (𝓝 0)) (hp : ∀ i, (u i).Pinched (ε i))
    {s : ℕ → ℝ} {X : C(Ioi (0:ℝ),NonemptyCompacts E)}
    (hx : X ∈ lateFamily (fun i => rotatedInputs (u i)) s)
    (hlt : longDimension X < Module.finrank ℝ E) :
    ∃ (B : ℝ → NonemptyCompacts E) (W : Submodule ℝ E), ProjectedMember μ X B W := by
  obtain ⟨i,f,t,A,hi,_,hf,ha,hl⟩ := lateFamily_sequence hx
  choose v hv hvp _ using fun n => rotated_input_data _ (hp (i n)) (hf n)
  exact chart_projected_member μ bm hd (fun n => (v n).f) t (fun n => (ha n).1)
    (fun n => (v n).convex) (fun n => (v n).nonneg) (fun n => (v n).zero)
    (fun n => (v n).ν) (fun n => (v n).mass) (ε := ε ∘ i) (fun n => he (i n))
    (ht.comp hi) hvp (fun n => by rw [hv n]; exact ha n) hl hlt

end P21481
