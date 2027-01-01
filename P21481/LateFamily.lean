import P21481.PhysicalChart
import P21481.TailDiagonal
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open TopologicalSpace
open scoped Pointwise

def physicalTail (U : ℕ → Set (E → ℝ)) (s : ℕ → ℝ) (n : ℕ) :
    Set C(Ioi (0:ℝ), NonemptyCompacts E) :=
  {A | ∃ i : ℕ, n ≤ i ∧ ∃ f ∈ U i, ∃ t : ℝ, (n:ℝ) ≤ t / s i ∧ PhysicalChart f t A}

def lateFamily (U : ℕ → Set (E → ℝ)) (s : ℕ → ℝ) :
    Set C(Ioi (0:ℝ), NonemptyCompacts E) := ⋂ n, closure (physicalTail U s n)

variable {U : ℕ → Set (E → ℝ)} {s : ℕ → ℝ}

omit [FiniteDimensional ℝ E] in
theorem lateFamily_sequence {C : C(Ioi (0:ℝ), NonemptyCompacts E)} (hc : C ∈ lateFamily U s) :
    ∃ (i : ℕ → ℕ) (f : ℕ → E → ℝ) (t : ℕ → ℝ)
      (A : ℕ → C(Ioi (0:ℝ), NonemptyCompacts E)),
      Tendsto i atTop atTop ∧ Tendsto (fun n => t n / s (i n)) atTop atTop ∧
      (∀ n, f n ∈ U (i n)) ∧ (∀ n, PhysicalChart (f n) (t n) (A n)) ∧
      Tendsto A atTop (𝓝 C) := by
  let _ : LocallyCompactSpace (Ioi (0:ℝ)) := isOpen_Ioi.locallyCompactSpace
  obtain ⟨A,hA,ht⟩ := tail_diagonal (physicalTail U s) (u:=fun _ => C)
    (fun n => mem_iInter.mp hc n)
  change ∀ n, ∃ i : ℕ, n ≤ i ∧ ∃ f ∈ U i, ∃ t : ℝ, (n:ℝ) ≤ t / s i ∧ PhysicalChart f t (A n) at hA
  choose i hi f hf t hts hp using hA
  exact ⟨i,f,t,A,tendsto_atTop_mono hi tendsto_id,
    tendsto_atTop_mono hts tendsto_natCast_atTop_atTop,hf,hp,
    (ht id strictMono_id C).mpr tendsto_const_nhds⟩

omit [FiniteDimensional ℝ E] in
theorem lateFamily_of_sequence {C : C(Ioi (0:ℝ), NonemptyCompacts E)}
    {i : ℕ → ℕ} {f : ℕ → E → ℝ} {t : ℕ → ℝ}
    {A : ℕ → C(Ioi (0:ℝ), NonemptyCompacts E)}
    (hi : Tendsto i atTop atTop) (ht : Tendsto (fun n => t n / s (i n)) atTop atTop)
    (hf : ∀ n, f n ∈ U (i n)) (hp : ∀ n, PhysicalChart (f n) (t n) (A n))
    (hA : Tendsto A atTop (𝓝 C)) : C ∈ lateFamily U s := by
  apply mem_iInter.mpr
  intro n
  apply isClosed_closure.mem_of_tendsto hA
  filter_upwards [hi.eventually (eventually_ge_atTop n),
    ht.eventually (eventually_ge_atTop (n:ℝ))] with j hj hj'
  exact subset_closure ⟨i j,hj,f j,hf j,t j,hj',hp j⟩

end P21481
