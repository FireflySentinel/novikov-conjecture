module

public import Novikov.WallSurgery.Tori.Signature.Invariant
public import Novikov.WallSurgery.Tori.Signature.ZeroAssembly
public import Novikov.WallSurgery.Tori.Laurent.Chain
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.GroupTheory.Index

@[expose] public section

noncomputable section

open Set Function

namespace Novikov.WallSurgery.Tori

theorem finiteIndex_of_separatingHoms {L ι : Type*} [AddCommGroup L] [Module.Finite ℤ L]
    [Fintype ι] (H : AddSubgroup L) (hr : Module.finrank ℤ L ≤ Fintype.card ι) (θ : ι → H)
    (σ : ι → H →+ ℚ) (off : ∀ i j, i ≠ j → σ i (θ j) = 0) (diag : ∀ i, σ i (θ i) ≠ 0) :
    H.FiniteIndex := by
  set K : Submodule ℤ L := H.toIntSubmodule with hK
  let v : ι → K := fun i => ⟨(θ i : L), (θ i).2⟩
  have independent : LinearIndependent ℤ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have e : ∑ j, g j • θ j = 0 := by
      apply Subtype.ext
      have h := congrArg (fun x : K => (x : L)) hg
      simpa [v] using h
    have h := congrArg (σ i) e
    rw [map_sum, map_zero, Finset.sum_eq_single i] at h
    · rw [map_zsmul, zsmul_eq_mul] at h
      exact_mod_cast (mul_eq_zero.1 h).resolve_right (diag i)
    · intro j _ hj
      rw [map_zsmul, off i j hj.symm, smul_zero]
    · exact fun h => absurd (Finset.mem_univ i) h
  have lower := independent.fintype_card_le_finrank
  have total := Submodule.finrank_quotient_add_finrank K
  have zero : Module.finrank ℤ (L ⧸ K) = 0 := by omega
  have torsion : Module.IsTorsion ℤ (L ⧸ K) := fun x => by
    obtain ⟨a, ha, h⟩ := Module.finrank_eq_zero_iff.1 zero x
    exact ⟨⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩, h⟩
  have : Finite (L ⧸ K) := Module.finite_of_fg_torsion (L ⧸ K) torsion
  have : Finite (L ⧸ H) := this
  exact AddSubgroup.finiteIndex_of_finite_quotient

variable {k n : ℕ}

theorem Cobordism.exists_signature_separating (h : 5 ≤ k + n) (he : Even (k + n))
    (y : StructureRep k n) (hy : 0 < k ∨ IsStandard y) (s : SignatureIndex k n) :
    ∃ c : Cobordism y y, (∀ s', s' ≠ s → c.signature s' = 0) ∧ c.signature s ≠ 0 := by
  obtain ⟨c, κ, hκ, hc⟩ : ∃ (c : Cobordism y y) (κ : ℚ), κ ≠ 0 ∧
      ∀ (m : c.Marking) (C : Cobordism.Closure m) (s' : SignatureIndex k n),
        C.number s' = if s' = s then κ else 0 := by
    by_cases hk : 0 < k
    · exact Cobordism.exists_surgery_stack_pos h he y hk s
    · obtain rfl : k = 0 := by omega
      exact Cobordism.exists_surgery_stack_zero h he (hy.resolve_left hk) s
  obtain ⟨m⟩ := c.nonempty_marking
  obtain ⟨C⟩ := Cobordism.nonempty_closure h he m
  obtain ⟨θ, hθ⟩ := c.exists_obstruction h he
  have value (s' : SignatureIndex k n) : c.signature s' = if s' = s then κ else 0 := by
    rw [C.signature_eq h he hθ s', hc m C s']
  refine ⟨c, fun s' hs => ?_, ?_⟩
  · rw [value, ite_eq_right hs]
  · rw [value, ite_eq_left rfl]
    exact hκ

theorem card_signatureIndex (k n : ℕ) :
    Fintype.card {s : Finset (Fin n) // n ≤ k + n + 1 + s.card ∧ 4 ∣ k + n + 1 + s.card - n} =
      Fintype.card (SignatureIndex k n) := by
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun s => ?_)
  rw [show k + n + 1 + s.card - n = k + 1 + s.card by omega]
  exact and_iff_right (by omega)

theorem Cobordism.finite_index_obstructionSubgroup (h : 5 ≤ k + n) (he : Even (k + n))
    (y : StructureRep k n) (hy : 0 < k ∨ IsStandard y) :
    (Cobordism.obstructionSubgroup h he y).FiniteIndex := by
  choose c off diag using Cobordism.exists_signature_separating h he y hy
  choose θ hθ using fun s => (c s).exists_obstruction h he
  obtain ⟨fin, rank⟩ := finite_and_finrank_le_wallL n (k + n + 1) (by omega)
  let t : SignatureIndex k n → Cobordism.obstructionSubgroup h he y :=
    fun s => ⟨θ s, c s, hθ s⟩
  have value (s s' : SignatureIndex k n) :
      Cobordism.signatureHom h he y (t s) s' = (c s).signature s' := by
    rw [Cobordism.signatureHom_apply h he (t s) (c s) (hθ s)]
  refine finiteIndex_of_separatingHoms _ (rank.trans (card_signatureIndex k n).le) t
    (fun s => (Pi.evalAddMonoidHom (fun _ => ℚ) s).comp (Cobordism.signatureHom h he y))
    (fun i j hij => ?_) fun i => ?_
  · change Cobordism.signatureHom h he y (t j) i = 0
    rw [value]
    exact off j i hij
  · change Cobordism.signatureHom h he y (t i) i ≠ 0
    rw [value]
    exact diag i

theorem Cobordism.finite_index (h : 5 ≤ k + n) (he : Even (k + n)) (y : StructureRep k n)
    (hy : 0 < k ∨ IsStandard y) :
    ∃ I : AddSubgroup (WallL (FreeAbelian n) (k + n + 1)), I.FiniteIndex ∧
      ∀ θ ∈ I, ∃ c : Cobordism y y, c.HasObstruction θ :=
  ⟨_, Cobordism.finite_index_obstructionSubgroup h he y hy, fun _ hθ => hθ⟩

end Novikov.WallSurgery.Tori
