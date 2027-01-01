import P21481.AxisRatioDistance
import P21481.LateCenteredProjection
import P21481.SectionPlaneLimit
import P21481.ConvexSupport
import P21481.SectionAxisDecay
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open TopologicalSpace
open scoped Pointwise
variable {d : ℕ} {L : E ≃ₗ[ℝ] E}

theorem late_axis_entry [NeZero d] (k : Fin d) {U : ℕ → Set (E → ℝ)}
    {s : ℕ → ℝ} (hs : ∀ i, 0 < s i) {X : C(Ioi (0:ℝ), NonemptyCompacts E)}
    (hX : X ∈ lateFamily U s) (hk : longDimension X = k.val)
    {B η : ℝ} (hb : 0 < B) (hη : 0 < η) (N : ℕ) (T : ℝ) :
    ∃ i ≥ N, ∃ f ∈ U i, ∃ t > (0:ℝ), T*s i ≤ t ∧
      ∀ (L : E ≃ₗ[ℝ] E) (p : PrincipalFrame L d) (a : E),
        closedBall a 1 ⊆ L ⁻¹' sectionAt univ f t →
        L ⁻¹' sectionAt univ f t ⊆ closedBall 0 B → p.l k / p.l 0 ≤ η := by
  obtain ⟨i,f,t,A,hi,ht,hf,hp,hA⟩ := lateFamily_sequence hX
  have hc : Tendsto (fun n => A n baseHeight) atTop (𝓝 (X baseHeight)) :=
    ((continuous_eval_const baseHeight).tendsto X).comp hA
  have he := (Metric.tendsto_nhds.mp hc) (η/(4*B)) (by positivity)
  obtain ⟨n,hn,hT,hd⟩ := ((hi.eventually (eventually_ge_atTop N)).and
    ((ht.eventually (eventually_ge_atTop T)).and he)).exists
  refine ⟨i n,hn,f n,hf n,t n,(hp n).1,(le_div_iff₀ (hs _)).mp hT,?_⟩
  intro L p a hin hout
  have ha := (hp n).2.2.2 baseHeight
  rw [show baseHeight.val = 1 from rfl,mul_one] at ha
  apply le_trans _ ((lt_div_iff₀' (by positivity : 0 < 4*B)).mp hd).le
  apply axis_ratio_distance p k hb hin hout ((hp n).2.2.1 _ (hp n).1) ha
    (Submodule.span ℝ (sectionDomain X)) hk
  intro x hx
  exact Submodule.subset_span (subset_closure (mem_iUnion.mpr ⟨baseHeight,hx⟩))

end P21481
