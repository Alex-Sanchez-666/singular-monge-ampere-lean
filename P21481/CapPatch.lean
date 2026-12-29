import P21481.LongScaleBounds
import P21481.CapUpdate
import P21481.CapForms
import P21481.CapDistortion
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {d k : ℕ}

def rankCap (e : E) (r w : ℝ) : Set E :=
  {y | ∃ c : ℝ, r < c ∧ c ≤ 2 ∧ ‖y - c • e‖ ≤ w}

def capPatch (v : OrthonormalBasis (Fin d) ℝ E) (k : ℕ) (e : E) (r a : ℝ)
    (j : Fin d × Bool × Bool) : Set E :=
  {x | ‖x‖ < 1 ∧ r < capSign j.2.2 * capForm v e j.1 j.2.1 x ∧
    ∀ i : Fin d, k ≤ i.val → |⟪v i,x⟫| < a}

theorem capPatch_open [FiniteDimensional ℝ E] (v : OrthonormalBasis (Fin d) ℝ E) (k : ℕ) (e : E) (r a : ℝ)
    (j : Fin d × Bool × Bool) : IsOpen (capPatch v k e r a j) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hx,hr,hs⟩
  have hc : Continuous (fun x => capSign j.2.2 * capForm v e j.1 j.2.1 x) :=
    continuous_const.mul (capForm v e j.1 j.2.1).continuous_of_finiteDimensional
  have ht : ∀ᶠ y in 𝓝 x, ∀ i : Fin d, k ≤ i.val → |⟪v i,y⟫| < a := by
    apply eventually_all.mpr
    intro i
    by_cases hi : k ≤ i.val
    · filter_upwards [(continuous_const.inner continuous_id).abs.continuousAt.eventually
        (gt_mem_nhds (hs i hi))] with y hy
      exact fun _ => hy
    exact Eventually.of_forall fun _ h => (hi h).elim
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx),
    hc.continuousAt.eventually (lt_mem_nhds hr),ht] with y hy h1 h2
  exact ⟨hy,h1,h2⟩

variable [FiniteDimensional ℝ E] [NeZero d]

theorem cap_patch_map {L T : E ≃ₗ[ℝ] E} (p : PrincipalFrame L d)
    {t : ℝ} (ht : 0 < t) (hp : ∀ x y : E, ⟪L y,T x⟫ = t*⟪y,x⟫)
    (hk : 0 < k) (hkd : k < d)
    {b : ℝ} (hb : 0 < b) (hi : ∀ i : Fin d, i.val < k → b*p.l 0 ≤ p.l i)
    {e : E} (he : ‖e‖ = 1) (hl : ∀ i : Fin d, k ≤ i.val → ⟪p.v i,e⟫ = 0)
    (r : ℝ) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (j : Fin d × Bool × Bool) :
    ∃ S : E ≃ₗ[ℝ] E, a^(k-1)/2 ≤ volumeFactor S ∧
      (∀ x, ‖T (S x)‖ ≤ (1+2/b)*‖T x‖) ∧
      MapsTo S (capPatch p.v k e r a j) (rankCap e r (d*a)) := by
  obtain ⟨hf,hx⟩ := capForm_bounds p.v he j.1 j.2.1
  obtain ⟨S,hs,H⟩ := cap_update _ ha hk (longScale_det p.v hkd a)
    (longScale_long p.v k a hl) _ hf (capSign_abs j.2.2)
  refine ⟨S,hs,?_,?_⟩
  · intro x
    rw [H]
    let i : Fin d := ⟨k-1,by omega⟩
    apply cap_distortion p ht hp hb i (hi i (by change k-1 < k; omega)) he _
      (longScale_rank p hp k ha ha' x) (hx x) (capSign_abs j.2.2)
    intro l h
    exact hl l (by change k-1 < l.val at h; omega)
  rintro x ⟨h1,h2,h3⟩
  refine ⟨_,h2,?_,?_⟩
  · apply (le_abs_self _).trans
    rw [abs_mul,capSign_abs,one_mul]
    exact (hx x).trans (by linarith)
  rw [H,smul_add,smul_smul,add_sub_cancel_right,norm_smul,Real.norm_eq_abs,capSign_abs,one_mul]
  exact longScale_small p.v ha h1.le (fun i hi' => (h3 i hi').le)
end P21481
