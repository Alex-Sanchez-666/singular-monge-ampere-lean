import P21481.AngularExtension
import P21481.ConeExtension
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {e x y : E} {W : Set V}
variable {l a : ℕ} {f : V → ℝ} {D : V → V}

open scoped ContDiff

theorem cone_powers_of_kernel {q k : V → ℝ} {m c : ℝ}
    (ha : 0 < a) (hl : 2 ≤ l) (hm : m < 1)
    (ho : IsOpen W) (hw : IsCompact (closure W)) (hc : Convex ℝ W) (h0 : 0 ∈ W)
    (hk : ContDiffOn ℝ ∞ k W) (hp : ∀ w ∈ W, 0 ≤ k w)
    (hW : ∀ z, z ∈ W ↔ q z < 1) (hcont : Continuous q)
    (hs : ∀ z, 0 < q z → ContDiffAt ℝ ∞ q z)
    (hr : ∀ z, ∀ r : ℝ, 0 < r → q (r • z) = r^2*q z)
    (he : ∀ z ∈ W, m < q z → k z = (1-q z)^(-(l:ℝ)⁻¹))
    (hc' : 0 < c) (hb : ∀ w ∈ W, ∀ v, c*‖v‖^2 ≤ lineSecond k w v)
    (hq2 : ∀ w ∈ W, 0 < q w → ∀ v, c*‖v‖^2 ≤ lineSecond q w v) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ConcaveOn ℝ W (inverseRoot a (coneFactor a τ k)) ∧
      ConcaveOn ℝ W (inverseRoot (a+1) (angularSize a (coneFactor a τ k) (coneFactorD a τ k))) := by
  obtain ⟨U,G,hu,hf,hq,hG,hx,_⟩ :=
    angular_gradient_extension ha hl hm ho hc h0 hk hW hcont hs hr he
  have hle : ∀ z ∈ closure W, q z ≤ 1 :=
    closure_minimal (fun z hz => ((hW z).mp hz).le) (isClosed_le hcont continuous_const)
  have hz : ∀ z ∈ frontier W, q z = 1 := by
    intro z h
    rw [frontier,ho.interior_eq] at h
    exact le_antisymm (hle z h.1) (not_lt.mp fun h' => h.2 ((hW z).mpr h'))
  have h1 : 1 < (l:ℝ) := by exact_mod_cast (show 1 < l by omega)
  exact cone_powers_of_extension (G:=G) (β:=(l:ℝ)⁻¹) ha ho hw hc h0 hk hp
    (by positivity) (inv_lt_one_of_one_lt₀ h1) (fun z h => (hW z).mp h) hcont hz
    (fun z _ r h => hr z r h.1) hu hf (fun z h => he z h.1 (hq z h.2).2) hc' hb
    (fun z h => (hs z (hq z h.2).1).contDiffWithinAt)
    (fun z h => hq2 z h.1 (hq z h.2).1) hG hx
end P21481
