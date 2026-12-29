import P21481.ProperSplit
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
open MeasureTheory
variable {μ : Measure E} [μ.IsAddHaarMeasure] {D : Set E} {u : E → ℝ}

open Filter Topology

/-- Principal-axis splitting for any sequence of small sections whose
diameters violate the critical rate. -/
theorem section_axis_split (ho : IsOpen D) (hc : ConvexOn ℝ D u)
    (hu : u 0 = 0) (hn : ∀ z ∈ D, 0 ≤ u z) (hma : ComparableMA μ D u)
    {d : ℕ} [NeZero d] (hd : Module.finrank ℝ E = d) :
    ∃ R δ : ℝ, 0 < R ∧ closedBall (0:E) R ⊆ D ∧ 0 < δ ∧
    ∀ t : ℕ → ℝ, (∀ n, t n ∈ Ioc 0 δ) →
    let K := fun n => sectionAt (closedBall (0:E) R) u (t n)
    Tendsto (fun n => t n / (diam (K n)) ^ (d+1)) atTop (𝓝 0) →
    ∃ (L : ℕ → E ≃ₗ[ℝ] E) (p : ∀ n, PrincipalFrame (L n) d) (a : ℕ → E),
    (∀ n, ‖a n‖ ≤ d ∧ closedBall (a n) 1 ⊆ (L n) ⁻¹' K n ∧
      (L n) ⁻¹' K n ⊆ closedBall (a n) (d:ℝ) ∧
      2*(p n).l 0 ≤ diam (K n) ∧ diam (K n) ≤ 2*d*(p n).l 0) ∧
    let l := fun n => (p n).l
    ∃ (φ : ℕ → ℕ) (r : Fin d → ℝ) (k : ℕ), StrictMono φ ∧ r 0 = 1 ∧ Antitone r ∧
      (∀ i, Tendsto (fun n => l (φ n) i / l (φ n) 0) atTop (𝓝 (r i))) ∧
      0 < k ∧ k < d ∧ (∀ i : Fin d, i.val < k → 0 < r i) ∧
      (∀ i : Fin d, k ≤ i.val → r i = 0) ∧
      ∀ i j : Fin d, i.val < k → k ≤ j.val →
        Tendsto (fun n => l (φ n) j / l (φ n) i) atTop (𝓝 0) := by
  obtain ⟨R,A,δ,hr,hD,ha,hδ,H⟩ := section_spectrum ho hc hu hn hma hd
  refine ⟨R,δ,hr,hD,hδ,?_⟩
  intro t ht K hg
  choose L p a h using fun n => H (t n) (ht n)
  refine ⟨L,p,a,fun n => ⟨(h n).1,(h n).2.1,(h n).2.2.1,(h n).2.2.2.1,(h n).2.2.2.2.1⟩,?_⟩
  exact proper_axis_split (fun n => (p n).l) (fun n => (p n).pos) (fun n => (p n).order)
    (D:=fun n => diam (K n)) ha (fun n => (ht n).1)
    (fun n => (mul_pos zero_lt_two ((p n).pos 0)).trans_le (h n).2.2.2.1)
    (fun n => (h n).2.2.2.2.1) (fun n => (h n).2.2.2.2.2) hg
end P21481
