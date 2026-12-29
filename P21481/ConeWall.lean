import P21481.Sections
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
theorem strict_comparison_open {O : Set E} {V W : E → ℝ} (ho : IsOpen O)
    (hv : ContinuousOn V O) (hw : ContinuousOn W O) :
    IsOpen {x ∈ O | V x < W x} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hx,hh⟩
  have hm := ho.mem_nhds hx
  have hl := (hv.continuousAt hm).tendsto.eventually_lt (hw.continuousAt hm).tendsto hh
  exact inter_mem hm hl

theorem cone_wall {V q b v r : ℝ} (hb : 1 ≤ b) (hr : 0 ≤ r) (hn : r ≤ V)
    (hs : 1 + 8*b*q - v ≤ V) (hout : ¬ (r < 4*b*q ∧ 4*b*q < v)) :
    V/2 + (b+1)*q ≤ V := by
  by_cases he : q < 0
  · nlinarith
  have hq : 0 ≤ q := le_of_not_gt he
  by_cases hx : r < 4*b*q
  · have hv := le_of_not_gt (fun h => hout ⟨hx,h⟩)
    nlinarith
  nlinarith [le_of_not_gt hx]

def compressionCone (b v : ℝ) (e : E) : Set E :=
  {x | ‖x‖ < 4*b*⟪e,x⟫ ∧ 4*b*⟪e,x⟫ < v}

def closedCone (b v : ℝ) (e : E) : Set E :=
  {x | ‖x‖ ≤ 4*b*⟪e,x⟫ ∧ 4*b*⟪e,x⟫ ≤ v}

theorem compressionCone_open (b v : ℝ) (e : E) : IsOpen (compressionCone b v e) := by
  have h : Continuous (fun x : E => 4*b*⟪e,x⟫) := by fun_prop
  exact (isOpen_lt continuous_norm h).inter (isOpen_lt h continuous_const)

theorem cone_closure (b v : ℝ) (e : E) :
    closure (compressionCone b v e) ⊆ closedCone b v e := by
  have h : Continuous (fun x : E => 4*b*⟪e,x⟫) := by fun_prop
  exact closure_minimal (fun _ hx => ⟨hx.1.le,hx.2.le⟩)
    ((isClosed_le continuous_norm h).inter (isClosed_le h continuous_const))
end P21481
