import P21481.PhysicalChartRebase
import P21481.LateFamilyCompact
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open TopologicalSpace
open scoped Pointwise
variable {U : ℕ → Set (E → ℝ)} {s : ℕ → ℝ}

theorem lateFamily_rebase {C : C(Ioi (0:ℝ), NonemptyCompacts E)}
    (hc : C ∈ lateFamily U s) (h : Ioi (0:ℝ)) (hd : 0 < diam (C h : Set E)) :
    ∃ B ∈ lateFamily U s, ∀ v : Ioi (0:ℝ), (B v : Set E) =
      (diam (C h : Set E))⁻¹ •
        (C ⟨h.val*v.val,mul_pos (show 0 < h.val from h.property) (show 0 < v.val from v.property)⟩ : Set E) := by
  obtain ⟨i,f,t,A,hi,ht,hf,hp,ha⟩ := lateFamily_sequence hc
  have hh : 0 < h.val := h.property
  choose D hD using fun n => physical_chart_exists (mul_pos (hp n).1 hh) (hp n).2.1 (hp n).2.2.1
  obtain ⟨B,φ,hφ,hB⟩ := physical_chart_subseq (A:=D)
    (fun n => ⟨f n,t n*h.val,hD n⟩)
  have hr : Tendsto (fun n => t n*h.val/s (i n)) atTop atTop := by
    simpa only [div_mul_eq_mul_div] using ht.atTop_mul_const hh
  refine ⟨B,lateFamily_of_sequence (i:=i ∘ φ) (t:=fun n => t (φ n)*h.val) (f:=f ∘ φ)
    (hi.comp hφ.tendsto_atTop) (hr.comp hφ.tendsto_atTop)
    (fun n => hf (φ n)) (fun n => hD (φ n)) hB,?_⟩
  intro v
  let u : Ioi (0:ℝ) := ⟨h.val*v.val,mul_pos hh (show 0 < v.val from v.property)⟩
  have htA (x : Ioi (0:ℝ)) : Tendsto (fun n => A (φ n) x) atTop (𝓝 (C x)) :=
    ((continuous_eval_const x).tendsto C).comp (ha.comp hφ.tendsto_atTop)
  have htB : Tendsto (fun n => D (φ n) v) atTop (𝓝 (B v)) :=
    ((continuous_eval_const v).tendsto B).comp hB
  have hdi : Tendsto (fun n => diam (A (φ n) h : Set E)) atTop (𝓝 (diam (C h : Set E))) :=
    (compact_diam_continuous.tendsto _).comp (htA h)
  have hs := scaled_body_limit (htA u) (hdi.inv₀ hd.ne')
  have he (n : ℕ) : D (φ n) v =
      bodyImage ((diam (A (φ n) h : Set E))⁻¹ • ContinuousLinearMap.id ℝ E) (A (φ n) u) :=
    NonemptyCompacts.ext (physical_chart_rebase h (hp (φ n)) (hD (φ n)) v)
  have heq := tendsto_nhds_unique (htB.congr he) hs
  rw [heq]
  rfl

end P21481
