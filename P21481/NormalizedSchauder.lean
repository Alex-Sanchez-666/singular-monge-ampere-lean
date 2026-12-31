import P21481.InteriorSchauderHalf
import P21481.HessianSmulOn
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Fixed-radius interior Schauder estimate, including the Hölder seminorm
of the Hessian (Gilbarg and Trudinger, Chapter 6). The equation is linear.
The bound may depend on the radius, ellipticity and coefficient bounds. -/
def InteriorSchauderModulus (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : Prop :=
  ∀ a K N s : ℝ, 0 < a → 0 < K → 0 < N → 0 < s → ∃ C > (0:ℝ),
    ∀ (x : E) (u : E → ℝ) (L : E → (E →L[ℝ] E) →L[ℝ] ℝ), ∀ J ≥ (0:ℝ),
    (∀ y ∈ ball x s, ContDiffAt ℝ 2 u y ∧ |u y| ≤ J ∧
      L y (fderiv ℝ (gradient u) y) = 0 ∧ ‖L y‖ ≤ K ∧
      (∀ v, a*‖v‖^2 ≤ L y ((innerSL ℝ v).smulRight v)) ∧
      ∀ z ∈ ball x s, ‖L y - L z‖ ≤ N * Real.sqrt (‖y-z‖/s)) →
    ∀ y ∈ ball x (s/2), ‖gradient u y‖ ≤ C*J ∧ ‖fderiv ℝ (gradient u) y‖ ≤ C*J ∧
      ∀ z ∈ ball x (s/2), ‖fderiv ℝ (gradient u) y - fderiv ℝ (gradient u) z‖ ≤
        C*J * Real.sqrt ‖y-z‖

theorem normalized_schauder (sch : InteriorSchauderModulus E)
    {m R M s : ℝ} (hm : 0 < m) (hR : 0 < R) (hM : 0 < M) (hs : 0 < s) :
    ∃ C > (0:ℝ), ∀ (x : E) (V W : E → ℝ) (t : ℝ), ∀ J ≥ (0:ℝ),
      let D := ball x s
      let A := fderiv ℝ (gradient W)
      let B := fderiv ℝ (gradient V)
      let u := t • (V-W)
      (∀ y ∈ D, ContDiffAt ℝ 2 V y ∧ ContDiffAt ℝ 2 W y ∧ |u y| ≤ J ∧
        (A y).det = (B y).det ∧ (A y).toLinearMap.IsSymmetric ∧ (B y).toLinearMap.IsSymmetric ∧
        (∀ w, m*‖w‖^2 ≤ ⟪A y w,w⟫) ∧ (∀ w, m*‖w‖^2 ≤ ⟪B y w,w⟫) ∧
        ‖A y‖ ≤ R ∧ ‖B y‖ ≤ R ∧
        ∀ z ∈ D, ‖A y - A z‖ ≤ M*Real.sqrt (‖y-z‖/s) ∧ ‖B y - B z‖ ≤ M*Real.sqrt (‖y-z‖/s)) →
      ∀ y ∈ ball x (s/2), ContDiffAt ℝ 2 u y ∧ ‖gradient u y‖ ≤ C*J ∧
        ‖fderiv ℝ (gradient u) y‖ ≤ C*J ∧
        ∀ z ∈ ball x (s/2), ‖fderiv ℝ (gradient u) y - fderiv ℝ (gradient u) z‖ ≤
          C*J * Real.sqrt ‖y-z‖ := by
  obtain ⟨a,ha,K,hK,N,hN,h⟩ := determinant_linearization (E := E) hm hR hM
  obtain ⟨C,hC,hsch⟩ := sch a K N s ha hK hN hs
  refine ⟨C,hC,?_⟩
  intro x V W t J hJ D A B u hh
  obtain ⟨L,hL⟩ := h D A B s hs (fun y hy => (hh y hy).2.2.2)
  have hd (y : E) (hy : y ∈ D) : ContDiffAt ℝ 2 (V-W) y :=
    (hh y hy).1.sub (hh y hy).2.1
  have hu (y : E) (hy : y ∈ D) : ContDiffAt ℝ 2 u y := contDiffAt_const.smul (hd y hy)
  have he := hsch x u L J hJ (by
    intro y hy
    obtain ⟨hl,hk,hq,hn⟩ := hL y hy
    refine ⟨hu y hy,(hh y hy).2.2.1,?_,hk,hq,hn⟩
    unfold u
    rw [hessian_smul_on isOpen_ball hd hy t,hessian_sub_on isOpen_ball
      (fun z hz => (hh z hz).1) (fun z hz => (hh z hz).2.1) hy,map_smul,hl,smul_zero])
  exact fun y hy => ⟨hu y (ball_subset_ball (half_le_self hs.le) hy),he y hy⟩

end P21481
