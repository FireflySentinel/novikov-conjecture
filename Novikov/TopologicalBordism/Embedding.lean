module

public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

noncomputable section

open Set Topology

namespace Novikov

theorem exists_isClosedEmbedding_euclidean_of_compact (d : ℕ) (M : Type) [TopologicalSpace M]
    [T2Space M] [CompactSpace M] [ChartedSpace (Fin d → ℝ) M] :
    ∃ (N : ℕ) (e : M → Fin N → ℝ), IsClosedEmbedding e := by
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x : M => (chartAt (Fin d → ℝ) x).source)
    (fun x => (chartAt (Fin d → ℝ) x).open_source)
    (fun x _ => mem_iUnion.mpr ⟨x, mem_chart_source _ x⟩)
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate (ι := s) isClosed_univ
    (fun i => (chartAt (Fin d → ℝ) i.val).source) (fun i => (chartAt (Fin d → ℝ) i.val).open_source)
    (fun x _ => by
      obtain ⟨i, hi, h⟩ := mem_iUnion₂.mp (hs (mem_univ x))
      exact mem_iUnion.mpr ⟨⟨i, hi⟩, h⟩)
  let e : M → s × Option (Fin d) → ℝ := fun x p =>
    p.2.elim (ρ p.1 x) fun j => ρ p.1 x * chartAt (Fin d → ℝ) p.1.val x j
  have hsupp (i : s) (x : M) (h : ρ i x ≠ 0) : x ∈ (chartAt (Fin d → ℝ) i.val).source :=
    hρ i (subset_tsupport _ h)
  have hcont : Continuous e := by
    refine continuous_pi fun p => ?_
    obtain ⟨i, j⟩ := p
    cases j with
    | none => exact (ρ i).continuous
    | some j =>
      refine continuous_of_tsupport fun x hx => ?_
      have hx' : x ∈ (chartAt (Fin d → ℝ) i.val).source :=
        hρ i (closure_mono (Function.support_mul_subset_left _ _) hx)
      exact (ρ i).continuous.continuousAt.mul
        ((continuous_apply j).continuousAt.comp ((chartAt (Fin d → ℝ) i.val).continuousAt hx'))
  have hinj : Function.Injective e := by
    intro x y h
    have hr (i : s) : ρ i x = ρ i y := congrFun h (i, none)
    obtain ⟨i, hi⟩ := ρ.exists_pos (mem_univ x)
    have hx := hsupp i x hi.ne'
    have hy := hsupp i y (hr i ▸ hi.ne')
    refine (chartAt (Fin d → ℝ) i.val).injOn hx hy (funext fun j => ?_)
    have hj : ρ i x * chartAt (Fin d → ℝ) i.val x j =
        ρ i y * chartAt (Fin d → ℝ) i.val y j := congrFun h (i, some j)
    rw [← hr i] at hj
    exact mul_left_cancel₀ hi.ne' hj
  let E := Fintype.equivFin (s × Option (Fin d))
  refine ⟨_, fun x n => e x (E.symm n), Continuous.isClosedEmbedding ?_ ?_⟩
  · exact continuous_pi fun n => (continuous_apply (E.symm n)).comp hcont
  · intro x y h
    refine hinj (funext fun p => ?_)
    have h' := congrFun h (E p)
    change e x (E.symm (E p)) = e y (E.symm (E p)) at h'
    rwa [E.symm_apply_apply] at h'

end Novikov
