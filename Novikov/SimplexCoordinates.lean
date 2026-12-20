module

public import OAI.Topology.HomotopyGroup.HomotopyExtension

@[expose] public section

noncomputable section

open Set Function OAI.Topology.SingularHomology OAI.Topology.HomotopyGroup
open scoped Topology

namespace Novikov

variable {m : ℕ}

def openCoordinates (m : ℕ) : Set (Fin m → ℝ) := {y | (∀ i, 0 < y i) ∧ ∑ i, y i < 1}

def closedCoordinates (m : ℕ) : Set (Fin m → ℝ) := {y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1}

theorem isOpen_openCoordinates : IsOpen (openCoordinates m) := by
  have h : openCoordinates m = (⋂ i, {y : Fin m → ℝ | 0 < y i}) ∩ {y | ∑ i, y i < 1} := by
    ext y
    simp [openCoordinates]
  rw [h]
  exact (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)).inter
    (isOpen_lt (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)

theorem openCoordinates_subset : openCoordinates m ⊆ closedCoordinates m :=
  fun _ h => ⟨fun i => (h.1 i).le, h.2.le⟩

theorem isCompact_closedCoordinates : IsCompact (closedCoordinates m) := by
  have h : closedCoordinates m = (⋂ i, {y : Fin m → ℝ | 0 ≤ y i}) ∩ {y | ∑ i, y i ≤ 1} := by
    ext y
    simp [closedCoordinates]
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · rw [h]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  · refine (Metric.isBounded_closedBall (x := (0 : Fin m → ℝ)) (r := 1)).subset fun y hy => ?_
    refine mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_)
    rw [Real.norm_of_nonneg (hy.1 i)]
    exact (Finset.single_le_sum (fun j _ => hy.1 j) (Finset.mem_univ i)).trans hy.2

def coordinatePoint (y : closedCoordinates m) : Simplex m :=
  ⟨Fin.cons (1 - ∑ i, y.1 i) y.1, by
    refine ⟨fun i => ?_, ?_⟩
    · cases i using Fin.cases with
      | zero => exact sub_nonneg.mpr y.2.2
      | succ i => exact y.2.1 i
    · rw [Fin.sum_cons]
      exact sub_add_cancel _ _⟩

theorem continuous_coordinatePoint : Continuous (coordinatePoint : closedCoordinates m → Simplex m) := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  cases i using Fin.cases with
  | zero =>
    exact continuous_const.sub (continuous_finsetSum _ fun i _ =>
      (continuous_apply i).comp continuous_subtype_val)
  | succ i => exact (continuous_apply i).comp continuous_subtype_val

theorem coordinatePoint_mem_boundary {y : closedCoordinates m} (hy : y.1 ∉ openCoordinates m) :
    coordinatePoint y ∈ SimplexBoundary.boundary m := by
  by_cases h : ∀ i, 0 < y.1 i
  · refine ⟨0, ?_⟩
    have hs : ∑ i, y.1 i = 1 := le_antisymm y.2.2 (not_lt.mp fun hl => hy ⟨h, hl⟩)
    change 1 - ∑ i, y.1 i = 0
    rw [hs, sub_self]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    exact ⟨i.succ, le_antisymm hi (y.2.1 i)⟩

end Novikov
