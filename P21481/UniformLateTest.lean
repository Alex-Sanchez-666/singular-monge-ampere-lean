import P21481.LateFamilyCompact
import P21481.SectionPlaneLimit
import P21481.ConvexSupport
import P21481.SectionAxisDecay
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open TopologicalSpace

theorem uniform_late_test {U : ℕ → Set (E → ℝ)} {s : ℕ → ℝ}
    (hs : ∀ i, 0 < s i)
    (P : ℕ → (E → ℝ) → ℝ → ℝ → Prop)
    (h : ∀ (i : ℕ → ℕ) (f : ℕ → E → ℝ) (t δ : ℕ → ℝ)
      (A : ℕ → C(Ioi (0:ℝ), NonemptyCompacts E)) (X : C(Ioi (0:ℝ), NonemptyCompacts E)),
      Tendsto i atTop atTop → Tendsto (fun n => t n / s (i n)) atTop atTop →
      (∀ n, f n ∈ U (i n)) → (∀ n, PhysicalChart (f n) (t n) (A n)) →
      Tendsto A atTop (𝓝 X) → X ∈ lateFamily U s →
      (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) → ∃ n, P (i n) (f n) (t n) (δ n)) :
    ∃ N : ℕ, ∃ T > (1:ℝ), ∃ η > (0:ℝ), ∀ i ≥ N, ∀ f ∈ U i, ∀ t ≥ T*s i,
      (∃ A, PhysicalChart f t A) → P i f t η := by
  by_contra! hbad
  choose i hi f hf t ht hex hn using fun n : ℕ =>
    hbad n ((n:ℝ)+2) (by linarith [(Nat.cast_nonneg (α:=ℝ) n)])
      (1/((n:ℝ)+1)) (by positivity)
  choose A ha using hex
  obtain ⟨X,φ,hφ,hX⟩ := physical_chart_subseq (A:=A) (fun n => ⟨_,_,ha n⟩)
  have hit := (tendsto_atTop_mono hi tendsto_id).comp hφ.tendsto_atTop
  have htt : Tendsto (fun n => t n / s (i n)) atTop atTop :=
    tendsto_atTop_mono (fun n => (le_div_iff₀ (hs _)).mpr
      ((mul_le_mul_of_nonneg_right (by linarith : (n:ℝ) ≤ n+2) (hs _).le).trans (ht n)))
      tendsto_natCast_atTop_atTop
  have hx := lateFamily_of_sequence (i:=i ∘ φ) (t:=t ∘ φ) (f:=f ∘ φ)
    hit (htt.comp hφ.tendsto_atTop) (fun n => hf (φ n)) (fun n => ha (φ n)) hX
  obtain ⟨n,hp⟩ := h (i ∘ φ) (f ∘ φ) (t ∘ φ) (fun n => 1/((φ n:ℝ)+1))
    (A ∘ φ) X hit (htt.comp hφ.tendsto_atTop) (fun n => hf (φ n)) (fun n => ha (φ n))
    hX hx (fun n => by positivity) (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
  exact hn (φ n) hp

end P21481
