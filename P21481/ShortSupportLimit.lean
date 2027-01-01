import P21481.SupportWitness
import P21481.SupportIncrement
import P21481.DualCylinder
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

theorem short_support_limit (F : Submodule ℝ E) {f : E → ℝ} (hc : ConvexOn ℝ univ f)
    (hn : ∀ x, 0 ≤ f x) (h0 : f 0 = 0)
    (hk : IsCompact (closure (F.orthogonalProjectionOnto '' dualEffective f))) :
    TendstoLocallyUniformly (fun (t : ℝ) (z : F) => f (t • (z:E)) / t)
      (baseSupport (closure (F.orthogonalProjectionOnto '' dualEffective f))) atTop := by
  let J := closure (F.orthogonalProjectionOnto '' dualEffective f)
  rw [Metric.tendstoLocallyUniformly_iff]
  intro ε he z
  obtain ⟨p,hp,hnear⟩ := support_witness F f hn z (half_pos he)
  have hj : J.Nonempty := ⟨_,subset_closure (mem_image_of_mem _ hp)⟩
  have hcont : Continuous (fun w : F => baseSupport J w - ε/2) :=
    (baseSupport_continuous hk hj).sub continuous_const
  have hopen : IsOpen {w : F | baseSupport J w - ε/2 < ⟪F.orthogonalProjectionOnto p,w⟫} :=
    isOpen_lt hcont (continuous_const.inner continuous_id)
  refine ⟨_,hopen.mem_nhds (x := z) hnear,?_⟩
  obtain ⟨A,hA,ha⟩ := hp
  filter_upwards [eventually_gt_atTop (A/(ε/2))] with t ht
  have ht' := (div_pos hA (half_pos he)).trans ht
  intro w hw
  change baseSupport J w - ε/2 < ⟪F.orthogonalProjectionOnto p,w⟫ at hw
  have hu := support_increment F hc hn hk 0 w ht'
  rw [zero_add,h0,zero_div,zero_add] at hu
  have hlow := ha (t • (w:E)) (mem_univ _)
  rw [real_inner_smul_right,← F.inner_orthogonalProjectionOnto_eq_of_mem_right w p] at hlow
  have hl : baseSupport J w - ε < f (t • (w:E))/t := by
    rw [lt_div_iff₀ ht']
    linarith [mul_lt_mul_of_pos_right hw ht', (div_lt_iff₀ (half_pos he)).mp ht]
  change dist (baseSupport J w) (f (t • (w:E))/t) < ε
  rw [Real.dist_eq,abs_lt]
  change f (t • (w:E))/t ≤ baseSupport J w at hu
  constructor <;> linarith

end P21481
