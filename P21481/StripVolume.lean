import P21481.StripTransform
open MeasureTheory
open scoped ENNReal
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {d k : ℕ}
variable {v : OrthonormalBasis (Fin d) ℝ E} {K : Set E} {M : ℝ} (s : StripData v k M K)
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

include s in
theorem strip_volume (hk : 0 < k) (hkd : k < d)
    (hi : closedBall (0:E) 1 ⊆ K) {R C J : ℝ} (hR : 0 < R)
    (hC : 0 < C) (hM : 0 < M) (hJ : 0 < J)
    (hb : ∀ x ∈ K, ‖x‖ ≤ C*R) {e : E} (he : ‖e‖ = 1)
    (hl : ∀ i : Fin d, k ≤ i.val → ⟪v i,e⟫ = 0)
    (hp : s.p = ‖s.p‖ • e) {A : Set E} (hA : A ⊆ K)
    (ha : ∀ x ∈ A, |⟪x,e⟫| ≤ J) :
    μ A ≤ ENNReal.ofReal (2*R^(k-1)) * μ (closedBall (0:E) (d*(C+M+M*J+J))) := by
  obtain ⟨S,hS,H⟩ := strip_transform s hk hkd hi hR hC hM hJ hb he hl hp
  let L := S.toLinearMap.adjoint
  have hdet : LinearMap.det L = LinearMap.det S.toLinearMap := by
    unfold L
    rw [← LinearMap.det_toMatrix v.toBasis,LinearMap.toMatrix_adjoint v v,
      Matrix.det_conjTranspose,LinearMap.det_toMatrix]
    simp
  have hh : L '' A ⊆ closedBall (0:E) (d*(C+M+M*J+J)) := by
    rintro _ ⟨x,hx,rfl⟩
    rw [mem_closedBall,dist_zero_right]
    exact H x (hA hx) (ha x hx)
  have ht := measure_mono (μ:=μ) hh
  rw [μ.addHaar_image_linearMap L,hdet] at ht
  apply le_trans _ (mul_le_mul_of_nonneg_left ht bot_le)
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
  apply le_mul_of_one_le_left bot_le
  apply ENNReal.one_le_ofReal.mpr
  apply le_trans _ (mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ 2*R^(k-1)))
  rw [inv_pow]
  apply le_of_eq
  field_simp
end P21481
