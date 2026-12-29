import P21481.KernelCollar
import P21481.KernelHessian
import P21481.AngularMajorant
import P21481.AngularGradientBound
import P21481.GaugeBounds
import P21481.SectionGeometry
open Set Metric Filter Topology MeasureTheory
open scoped ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {W : Set E} {k : E → ℝ} {w : E}

theorem angular_gradient_and_value {b : ℝ} (a : ℕ) (hb : 0 < b) (hb' : b < 1)
    (ho : IsOpen W) (hw : IsCompact (closure W)) (hc : Convex ℝ W) (h0 : 0 ∈ W)
    (hgeom : Module.finrank ℝ E = 1 ∨ PositiveBoundaryCurvature W) :
    let V := angularIntegral a (coneKernel b (gaugeSq W))
    ∃ M N : ℝ, 0 < M ∧ 0 < N ∧ ∀ z ∈ W, 0 ≤ V z ∧ V z ≤ M ∧
      ∀ v, (lineFirst V z v)^2 ≤ N*lineSecond V z v := by
  intro V
  let q := gaugeSq W
  let k := coneKernel b q
  obtain ⟨hs,c,_,hc',_,hh⟩ := gaugeSq_bounds hc (ho.mem_nhds h0)
    (hw.isBounded.subset subset_closure) (curved_of_geometry ho hc h0 hgeom)
  have hW := gaugeSq_sublevel ho hc h0
  have hq : ∀ z ∈ W, q z < 1 := fun z hz => (hW z).mp hz
  have ht : Continuous q := (continuous_gauge hc (ho.mem_nhds h0)).pow 2
  have hne (z : E) (h : 0 < q z) : z ≠ 0 := by intro he; simp [he,q,gaugeSq] at h
  have hs' := fun z h => hs z (hne z h)
  have hk : ContDiffOn ℝ ∞ k W :=
    fun z h => (coneKernel_smooth ht hb hs' (hq z h)).contDiffWithinAt
  have hp : ∀ z ∈ W, 0 ≤ k z := fun z _ => (coneKernel_positive _ _ z).le
  obtain ⟨m,hm,he⟩ := coneKernel_edge hq hw hb
  let K := closure W ∩ {z | q z ≤ max 0 m}
  have hK : IsCompact K := hw.inter_right (isClosed_le ht continuous_const)
  have hi : K ⊆ W := fun z h => (hW z).mpr (lt_of_le_of_lt h.2 (max_lt zero_lt_one hm))
  have hem (z : E) (h : z ∈ W) (hn : z ∉ K) : max 0 m < q z :=
    lt_of_not_ge (fun hqz => hn ⟨subset_closure h,hqz⟩)
  have hedge (z : E) (h : z ∈ W) (hn : z ∉ K) : k z = (1-q z)^(-b) :=
    he z h ((le_max_right _ _).trans_lt (hem z h hn))
  obtain ⟨L,hL⟩ := angular_uniform_bound a hc h0 hk.continuousOn hp hK hi hb.le hb' hq
    (fun z _ r hr => gaugeSq_scale W z r hr.1) hedge
  have hu := ho.sdiff hK.isClosed
  have hn (z : E) (h : z ∈ W \ K) : 0 < q z := (le_max_left _ _).trans_lt (hem z h.1 h.2)
  have h2 (z : E) (h : z ∈ W \ K) (v : E) : 0 ≤ lineSecond q z v :=
    le_trans (by positivity) (hh z (hne z (hn z h)) v).1
  have hed (z : E) (h : z ∈ W) (h' : z ∉ K) :
      0 < k z ∧ ∀ v, (lineFirst k z v)^2 ≤ k z*lineSecond k z v := by
    simpa using kernel_collar_power (γ:=0) hu (hk.mono sdiff_subset)
      (show ContDiffOn ℝ ∞ q (W \ K) from fun y hy => (hs' y (hn y hy)).contDiffWithinAt)
      (fun y hy => hq y hy.1) h2 (fun y hy => hedge y hy.1 hy.2) hb.le (by simp) (w:=z) ⟨h,h'⟩
  obtain ⟨N,hN⟩ := angular_gradient_bound a ho hc h0 hk hp hK hi
    (show 0 < min 2 (b*c) by positivity)
    (fun z h => coneKernel_hessian ho ht hq hb hs' hc'
      (fun y _ hy v => (hh y (hne y hy) v).1) (hi h)) hed hL
  refine ⟨max 1 L,max 1 N,by positivity,by positivity,?_⟩
  intro z h
  refine ⟨?_,(hL z h).trans (le_max_right _ _),fun v => (hN z h v).2.trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (hN z h v).1)⟩
  apply intervalIntegral.integral_nonneg zero_le_one
  intro r hr
  exact mul_nonneg (pow_nonneg hr.1 _) (hp _ (segment_mem_domain hc h0 h
    (show r ∈ uIcc (0:ℝ) 1 by rwa [uIcc_of_le zero_le_one])))
end P21481
