import P21481.ShearContraction
import P21481.StoppingDomain
import P21481.ConeCorrection
import P21481.FiberStop
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ} {d : ℕ} [NeZero d] (q : SectionBlowup u d)

theorem eventually_contracting_shear (hd : Module.finrank ℝ E = d) {b C η l : ℝ}
    (hb : 0 < b) (hC : 0 ≤ C) (hη : 0 < η) (hl : 0 < l) (hl' : l < 1) :
    ∀ᶠ n in atTop, ∀ (T : E ≃ₗ[ℝ] E), (∀ x y : E, ⟪q.L n y,T x⟫ = q.t n*⟪y,x⟫) →
      ∀ (e : E), e ∈ shortSpace (q.p n).v q.k → ‖e‖ = 1 →
      ∀ (K : Set E) (P : ConeCorrection (q.p n).v q.k e b C K),
      ∃ S : E ≃ₗ[ℝ] E, volumeFactor S = η^d*l^(d-q.k) ∧
        (∀ x, S x = η • (x + (1-l) • P.A x)) ∧
        ∀ x : E, ‖x‖ ≤ 4*b*⟪e,x⟫ → ‖T (S x)‖ ≤ (2*η*l)*‖T x‖ := by
  let i : Fin d := ⟨q.k-1,by have := q.rankLt; omega⟩
  let j : Fin d := ⟨q.k,q.rankLt⟩
  have hi : i.val < q.k := Nat.sub_lt q.rankPos one_pos
  have hij : i.val + 1 = j.val := Nat.sub_add_cancel q.rankPos
  have h := (q.gap i j hi le_rfl).const_mul (4*b+C)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hl)] with n hn
  intro T hp e he hu K P
  obtain ⟨S,hdet,hS⟩ := shear_equivalence hd (q.p n).v q.rankLt P.A P.long P.short hη hl
  refine ⟨S,hdet,hS,?_⟩
  intro x hx
  exact shear_contraction (q.p n) (q.heights n).1 hp i j hij he hu P hb hC hη hl hl'
    (le_of_lt hn) hS hx
end P21481
