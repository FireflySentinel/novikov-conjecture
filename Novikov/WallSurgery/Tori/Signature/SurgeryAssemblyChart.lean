module

public import Novikov.WallSurgery.Tori.Signature.SurgeryAssemblyData

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

theorem exists_signatureChart {k n : ℕ} (s : SignatureIndex k n) {q : ℕ}
    (hq : q = k + 1 + s.1.card) :
    ∃ C : CollarChart (q := q) k n s.complement.length s.1.card,
      ∀ t, chartTorus C t 0 = subTorus s.complement t := by
  have hnd : s.complement.Nodup := Finset.sort_nodup _ _
  have hmem : ∀ i, i ∈ s.complement ↔ i ∉ s.1 := fun i => by
    rw [SignatureIndex.complement, Finset.mem_sort, Finset.mem_compl]
  let T : Fin s.complement.length ⊕ Fin s.1.card ≃ Fin n :=
    (((hnd.getEquiv s.complement).trans (Equiv.subtypeEquivRight hmem)).sumCongr
      s.1.equivFin.symm).trans
      ((Equiv.sumComm _ _).trans (Equiv.sumCompl fun i => i ∈ s.1))
  let F : EuclideanSpace ℝ (Fin q) ≃L[ℝ] EuclideanSpace ℝ (Fin k) × ℝ × (Fin s.1.card → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by
      rw [finrank_euclideanSpace_fin, Module.finrank_prod, Module.finrank_prod,
        finrank_euclideanSpace_fin, Module.finrank_self, Module.finrank_fin_fun, hq]
      omega)
  refine ⟨⟨T, F⟩, fun t => funext fun i => ?_⟩
  have hb : CollarChart.circleBall 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero 0 _
  have hr : ∀ a : Fin s.complement.length, T (.inl a) = s.complement.get a := fun a => rfl
  have hl : ∀ b : Fin s.1.card, T (.inr b) = (s.1.equivFin.symm b).1 := fun b => rfl
  change Sum.elim t (fun j => ((CollarChart.circleBall ((F 0).2.2 j) : ℝ) : AddCircle (1 : ℝ)))
    (T.symm i) = if h : i ∈ s.complement then
      t ⟨s.complement.idxOf i, List.idxOf_lt_length_of_mem h⟩ else 0
  obtain ⟨x, rfl⟩ := T.surjective i
  rw [T.symm_apply_apply]
  rcases x with a | b
  · have h : T (.inl a) ∈ s.complement := hr a ▸ List.get_mem _ _
    rw [dite_eq_left h]
    refine congrArg t (Fin.ext ?_)
    change (a : ℕ) = s.complement.idxOf (T (.inl a))
    rw [hr, List.get_eq_getElem, hnd.idxOf_getElem]
  · have h : T (.inr b) ∉ s.complement := by
      rw [hmem, not_not, hl]
      exact (s.1.equivFin.symm b).2
    rw [dite_eq_right h, Sum.elim_inr, map_zero]
    change ((CollarChart.circleBall 0 : ℝ) : AddCircle (1 : ℝ)) = 0
    rw [hb, AddCircle.coe_zero]

end Novikov.WallSurgery.Tori
