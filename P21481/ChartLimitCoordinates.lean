import P21481.LateSpanAtOne
import P21481.LateFamilyNonempty
import P21481.IntegratedVolumeLimit
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open TopologicalSpace
open scoped ENNReal Pointwise

theorem chart_limit_coordinates {f : ℕ → E → ℝ} {t : ℕ → ℝ}
    {A : ℕ → C(Ioi (0:ℝ), NonemptyCompacts E)}
    {C : C(Ioi (0:ℝ), NonemptyCompacts E)}
    (hp : ∀ i, PhysicalChart (f i) (t i) (A i)) (ha : Tendsto A atTop (𝓝 C))
    (L : ℕ → E ≃ₗ[ℝ] E) (l : ℕ → ℝ) (hl : ∀ i, 0 < l i)
    (B : ℕ → Ioi (0:ℝ) → NonemptyCompacts E)
    (hb : ∀ i v, (B i v : Set E) = L i ⁻¹' sectionAt univ (f i) (t i*v.val))
    (G : C(Ioi (0:ℝ), NonemptyCompacts E)) (hB : TendstoLocallyUniformly B G atTop)
    (Q : E →L[ℝ] E) (hq : ‖Q‖ = 1)
    (hD : Tendsto (fun i => (l i)⁻¹ • (L i).toContinuousLinearEquiv.toContinuousLinearMap)
      atTop (𝓝 Q))
    (hi : (interior (G baseHeight : Set E)).Nonempty) :
    let m := diam (bodyImage Q (G baseHeight) : Set E)
    0 < m ∧ Tendsto (fun i => diam (sectionAt univ (f i) (t i)) / l i) atTop (𝓝 m) ∧
    ∀ v, C v = bodyImage (m⁻¹ • Q) (G v) := by
  intro m
  let K := fun i (v : Ioi (0:ℝ)) => sectionAt univ (f i) (t i*v.val)
  obtain ⟨hm,hr,_,he,ht,_⟩ := physical_limit L l hl K B hb G hB Q hq hD hi
  refine ⟨hm,?_,?_⟩
  · simpa only [K,mul_one] using! hr
  intro v
  have hh : Tendsto (fun i => A i v) atTop (𝓝 (C v)) :=
    ((continuous_eval_const v).tendsto C).comp ha
  refine tendsto_nhds_unique ?_ (ht.tendstoLocallyUniformlyOn.tendsto_at (mem_univ v))
  refine hh.congr fun i => NonemptyCompacts.ext ?_
  rw [(hp i).2.2.2,he]
  simp only [K,mul_one]

end P21481
