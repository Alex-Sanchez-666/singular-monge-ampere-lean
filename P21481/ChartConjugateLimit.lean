import P21481.PlaneBallGain
import P21481.SlopeContactHeight
import P21481.ChartSupportBounds
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

theorem chart_conjugate_limit {f : E → ℝ} (hc : ConvexOn ℝ univ f)
    (hn : ∀ x, 0 ≤ f x) (hz : f 0 = 0)
    {A : ℕ → C(Ioi (0:ℝ), NonemptyCompacts E)} {X : C(Ioi (0:ℝ), NonemptyCompacts E)}
    {t b : ℕ → ℝ} (hp : ∀ n, PhysicalChart f (t n) (A n))
    (hA : Tendsto A atTop (𝓝 X)) (hb : ∀ n, 0 < b n)
    {D : ℝ} (hd : Tendsto (fun n => diam (sectionAt univ f (t n))*b n/t n) atTop (𝓝 D))
    {x : E} {H : ℝ} (hu : Tendsto (fun n => f (b n • x)/t n) atTop (𝓝 H))
    (h2 : BddAbove (range fun n => f (b n • ((2:ℝ) • x))/t n)) :
    IsLUB ((fun v : Ioi (0:ℝ) => D * bodyGain (X v) x 0 - v.val) '' univ) H := by
  choose r hr y hy he using fun i => slope_contact_height hc hn hz (b i • x)
  obtain ⟨B,hB⟩ := h2
  let g := fun n (v : ℝ) => if h : 0 < v then
    diam (sectionAt univ f (t n))*b n/t n * bodyGain (A n ⟨v,h⟩) x 0 else 0
  let G := fun v : ℝ => if h : 0 < v then D * bodyGain (X ⟨v,h⟩) x 0 else 0
  have hset : (fun v : Ioi (0:ℝ) => D * bodyGain (X v) x 0 - v.val) '' univ =
      (fun v => G v - v) '' Ioi (0:ℝ) := by
    ext w
    constructor
    · rintro ⟨v,_,rfl⟩
      exact ⟨v.val,v.property,by simp [G,show 0 < v.val from v.property]⟩
    rintro ⟨v,hv,rfl⟩
    exact ⟨⟨v,hv⟩,trivial,by simp [G,show 0 < v from hv]⟩
  rw [hset]
  apply limit_contact_sup (g:=g) (a:=fun i => r i/t i) (B:=B) hu
  · intro v hv
    have hl := ((continuous_eval_const (⟨v,hv⟩ : Ioi (0:ℝ))).tendsto X).comp hA
    simpa only [g,G,dite_eq_left hv,Function.comp_apply] using hd.mul
      (bodyGain_tendsto 0 hl (tendsto_const_nhds (x:=x)) (bodyGain_rank_continuous _ _).continuousAt)
  · intro n
    refine ⟨div_nonneg (hr n).1 (hp n).1.le,?_⟩
    have hi := (hr n).2
    rw [smul_comm] at hi
    exact (div_le_div_of_nonneg_right hi (hp n).1.le).trans (hB (mem_range_self n))
  · intro n v hv
    simp only [g,dite_eq_left hv]
    exact (chart_support_bounds (hb n) (hp n) x ⟨v,hv⟩).1
  intro n v hv
  have hv' := (div_nonneg (hr n).1 (hp n).1.le).trans_lt hv
  simp only [g,dite_eq_left hv']
  exact (chart_support_bounds (hb n) (hp n) x ⟨v,hv'⟩).2 _ hv _ (hy n) (he n)

end P21481
