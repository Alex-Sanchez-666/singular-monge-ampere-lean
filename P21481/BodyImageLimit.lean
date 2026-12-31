import P21481.ImageDiameter
import P21481.JointLocalLimit
import P21481.Views
open TopologicalSpace Metric Set Filter Topology
open scoped Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


theorem bodyImage_continuous :
    Continuous (fun p : (E →L[ℝ] E) × NonemptyCompacts E => bodyImage p.1 p.2) := by
  exact Continuous.nonemptyCompacts_map' (g := fun p : (E →L[ℝ] E) × NonemptyCompacts E =>
    fun x : E => p.1 x) continuous_snd (by unfold Function.uncurry; fun_prop)

theorem bodyImage_limit {X : Type*} [TopologicalSpace X]
    {F : ℕ → X → NonemptyCompacts E} {f : X → NonemptyCompacts E}
    (hf : Continuous f) (hF : TendstoLocallyUniformly F f atTop)
    {D : ℕ → E →L[ℝ] E} {Q : E →L[ℝ] E} (hD : Tendsto D atTop (𝓝 Q)) :
    TendstoLocallyUniformly (fun i v => bodyImage (D i) (F i v))
      (fun v => bodyImage Q (f v)) atTop := by
  apply (joint_local_limit (bodyImage_continuous.comp (continuous_const.prodMk hf))).mpr
  intro x
  exact (bodyImage_continuous.tendsto (Q,f x)).comp
    ((hD.comp tendsto_fst).prodMk_nhds ((joint_local_limit hf).mp hF x))

end P21481
