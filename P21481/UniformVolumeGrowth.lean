import P21481.ChartProjectedVolume
import P21481.ChartProjectedMember
import P21481.UniformThinTest
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem uniform_volume_growth [Nontrivial E] {μ : Measure E} [μ.IsAddHaarMeasure]
    (bm : ∀ W : Submodule ℝ E, OpenBrunnMinkowski (Measure.addHaar : Measure W))
    (hd : 1 < Module.finrank ℝ E)
    (u : ℕ → EntirePotential μ) {ε : ℕ → ℝ} (he : ∀ i, ε i ≤ 1/2)
    (ht : Tendsto ε atTop (𝓝 0)) (hp : ∀ i, (u i).Pinched (ε i))
    {d : ℕ} [NeZero d] (k : Fin d)
    {s : ℕ → ℝ} (hs : ∀ i, 0 < s i) {B : ℝ} (hb : 0 < B)
    (hm : ∀ X ∈ lateFamily (fun i => rotatedInputs (u i)) s, k.val ≤ longDimension X)
    (hr : ∀ X ∈ lateFamily (fun i => rotatedInputs (u i)) s, longDimension X = k.val →
      ∀ v, (X v : Set E) = (Submodule.span ℝ (sectionDomain X)).subtype ''
        closedBall 0 ((1/2)*v.val^((k.val:ℝ)+1)⁻¹))
    (hlt : k.val < Module.finrank ℝ E)
    (hprof : ∀ X ∈ lateFamily (fun i => rotatedInputs (u i)) s, longDimension X = k.val →
      ∀ G W, ProjectedMember μ X G W → ∀ v > 0,
        μ.real (G v : Set E) / μ.real (G 1 : Set E) = v^((k.val:ℝ)/((k.val:ℝ)+1)))
    {v : ℝ} (hv : 0 < v) :
    let U := fun i => rotatedInputs (u i)
    ∃ N : ℕ, ∃ T > (1:ℝ), ∃ η > (0:ℝ), ∀ i ≥ N, ∀ f ∈ U i, ∀ t ≥ T*s i,
      (∃ A, PhysicalChart f t A) →
      ∀ (L : E ≃ₗ[ℝ] E) (p : PrincipalFrame L d) (a : E),
        let K := sectionAt univ f t
        Bornology.IsBounded K → closedBall a 1 ⊆ L ⁻¹' K → L ⁻¹' K ⊆ closedBall 0 B →
        p.l k / p.l 0 ≤ η → μ.real (sectionAt univ f (v*t)) / μ.real K ≤
          2*(v^((k.val:ℝ)+1)⁻¹)^k.val := by
  intro U
  apply uniform_thin_test k hs hb hm hr (fun _ f t =>
    μ.real (sectionAt univ f (v*t)) / μ.real (sectionAt univ f t) ≤ 2*(v^((k.val:ℝ)+1)⁻¹)^k.val)
  intro i f t A X hi _ hf ha hl hx heq
  choose g hg hgp _ using fun n => rotated_input_data _ (hp (i n)) (hf n)
  obtain ⟨G,W,hw,φ,_,hφ⟩ := chart_projected_volume μ bm hd (fun n => (g n).f) t
    (fun n => (ha n).1) (fun n => (g n).convex) (fun n => (g n).nonneg) (fun n => (g n).zero)
    (fun n => (g n).ν) (fun n => (g n).mass) (ε := ε ∘ i) (fun n => he (i n))
    (ht.comp hi) hgp (fun n => by rw [hg n]; exact ha n) hl (heq.trans_lt hlt)
  have hlim := hφ v hv
  have hpow : v^((k.val:ℝ)/((k.val:ℝ)+1)) = (v^((k.val:ℝ)+1)⁻¹)^k.val := by
    rw [← Real.rpow_mul_natCast hv.le,div_eq_mul_inv,mul_comm (k.val:ℝ)]
  rw [hprof X hx heq G W hw v hv,hpow] at hlim
  have hq : 0 < (v^((k.val:ℝ)+1)⁻¹)^k.val := by positivity
  obtain ⟨n,hn⟩ := (hlim.eventually (eventually_le_nhds
    (show (v^((k.val:ℝ)+1)⁻¹)^k.val < 2*(v^((k.val:ℝ)+1)⁻¹)^k.val by linarith))).exists
  rw [hg] at hn
  exact ⟨φ n,hn⟩

end P21481
