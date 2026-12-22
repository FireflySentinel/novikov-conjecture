module

public import Novikov.WallSurgery.Odd.Obstruction

@[expose] public section

noncomputable section

open Set Function Topology Matrix MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff Matrix

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover surgeryKernel IsPoincarePair)
open Novikov.SmoothCobordism (CompactManifold closedModel RelativeCobordism SurgeryTube Surgery)

universe u

section Algebra

variable {d k : ℕ} {w : Multiplicative (Fin d → ℤ) →* ℤˣ} {ι : Type*}

local notation "Λ" => OrientedGroupRing w

theorem IsClassOf.comap_SU [Fintype ι] [DecidableEq ι]
    {L : Submodule Λᵐᵒᵖ (ι ⊕ ι → Λ)} {θ : OddLGroup w k} (h : IsClassOf k L θ) {n : ℕ}
    (e : Fin n ≃ ι) (g : SU w k n) (hg : OddLGroup.mk g = 0)
    (T : (ι ⊕ ι → Λ) →ₗ[Λᵐᵒᵖ] (ι ⊕ ι → Λ))
    (hT : ∀ x, g.1.val *ᵥ (x ∘ e.sumCongr e) = T x ∘ e.sumCongr e) :
    IsClassOf k (L.comap T) θ := by
  obtain ⟨m, f, a, ha, rfl⟩ := h
  obtain rfl : m = n := Fin.equiv_iff_eq.1 ⟨f.trans e.symm⟩
  set τ : Equiv.Perm (Fin m) := e.trans f.symm
  set g' : SU w k m := permSU w k τ⁻¹ * g * permSU w k τ
  have hg' : OddLGroup.mk g' = 0 := by
    rw [oddClass_mul, oddClass_mul, oddClass_of_mem_TU (permSU_mem_TU τ⁻¹),
      oddClass_of_mem_TU (permSU_mem_TU τ), hg, zero_add, add_zero]
  have act : ∀ x : Fin m ⊕ Fin m → Λ,
      g'.1.val *ᵥ x = T (x ∘ (f.sumCongr f).symm) ∘ f.sumCongr f := by
    intro x
    have h₁ : g'.1.val *ᵥ x = (permSU w k τ⁻¹).1.val *ᵥ
        (g.1.val *ᵥ ((permSU w k τ).1.val *ᵥ x)) := by
      rw [mulVec_mulVec, mulVec_mulVec]
      rfl
    have h₂ : x ∘ τ.sumCongr τ = (x ∘ (f.sumCongr f).symm) ∘ e.sumCongr e := by
      funext i
      rcases i with i | i <;> rfl
    rw [h₁, mulVec_permSU, mulVec_permSU, h₂, hT]
    funext i
    rcases i with i | i <;> simp [τ, Equiv.Perm.inv_def]
  refine ⟨m, f, g'⁻¹ * a, fun x => ?_, ?_⟩
  · have hx : T (x ∘ (f.sumCongr f).symm) = (g'.1.val *ᵥ x) ∘ (f.sumCongr f).symm := by
      rw [act]
      funext i
      exact congrArg _ ((f.sumCongr f).apply_symm_apply i).symm
    rw [Submodule.mem_comap, hx, ha, exists_mulVec_mul, inv_inv]
  · have h0 : OddLGroup.mk g'⁻¹ = (0 : OddLGroup w k) := by
      have h := oddClass_mul g'⁻¹ g'
      rwa [inv_mul_cancel, oddClass_one, hg', add_zero, eq_comm] at h
    rw [oddClass_mul, h0, zero_add]

theorem oddClass_sumSU_sigmaSU_one (r s : ℕ) :
    OddLGroup.mk (sumSU (sigmaSU w k r) (1 : SU w k s)) = 0 := by
  have h₁ : StableSU.of w k (r + s) (embSU w k (leftPlanes r s) (sigmaSU w k r)) =
      StableSU.of w k r (sigmaSU w k r) :=
    StableSU.of_embSU_castLE (Nat.le_add_right r s) _
  unfold OddLGroup.mk
  rw [sumSU, map_one, mul_one, h₁, (QuotientGroup.eq_one_iff _).2 (of_sigmaSU_mem_RU r), ofMul_one]
  rfl

variable (w k) in
def swapPlanes (S : Set ι) [DecidablePred (· ∈ S)] : (ι ⊕ ι → Λ) →ₗ[Λᵐᵒᵖ] (ι ⊕ ι → Λ) where
  toFun x := Sum.elim (fun i => if i ∈ S then x (.inr i) else x (.inl i))
    fun i => if i ∈ S then (((sign k : ℤ)) : Λ) * x (.inl i) else x (.inr i)
  map_add' x y := by
    funext t
    rcases t with i | i <;> simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply] <;>
      split_ifs <;> simp [mul_add]
  map_smul' c x := by
    funext t
    rcases t with i | i <;> simp only [Sum.elim_inl, Sum.elim_inr, Pi.smul_apply,
      RingHom.id_apply] <;> split_ifs <;>
      simp [MulOpposite.smul_eq_mul_unop, mul_assoc]

theorem adjoinPlanes_comap_swapPlanes {κ : Type*} (S : Set ι) [DecidablePred (· ∈ S)]
    [DecidablePred (· ∈ (Sum.inl '' S : Set (ι ⊕ κ)))]
    (L : Submodule Λᵐᵒᵖ (ι ⊕ ι → Λ)) :
    adjoinPlanes κ (L.comap (swapPlanes k w S)) =
      (adjoinPlanes κ L).comap (swapPlanes k w (Sum.inl '' S : Set (ι ⊕ κ))) := by
  have hl : ∀ i : ι, (Sum.inl i : ι ⊕ κ) ∈ Sum.inl '' S ↔ i ∈ S := fun i =>
    Sum.inl_injective.mem_set_image
  have hr : ∀ j : κ, (Sum.inr j : ι ⊕ κ) ∉ Sum.inl '' S := by
    rintro j ⟨i, -, hi⟩
    exact Sum.inl_ne_inr hi
  ext x
  rw [Submodule.mem_comap, mem_adjoinPlanes, mem_adjoinPlanes, Submodule.mem_comap]
  have e : (swapPlanes k w (Sum.inl '' S : Set (ι ⊕ κ)) x) ∘ Sum.map Sum.inl Sum.inl =
      swapPlanes k w S (x ∘ Sum.map Sum.inl Sum.inl) := by
    funext t
    rcases t with i | i
    · exact if_congr (hl i) rfl rfl
    · exact if_congr (hl i) rfl rfl
  have e' : ∀ j : κ, swapPlanes k w (Sum.inl '' S : Set (ι ⊕ κ)) x (Sum.inl (Sum.inr j)) =
      x (Sum.inl (Sum.inr j)) := fun j => ite_eq_right (hr j)
  rw [e]
  exact and_congr_right fun _ => forall_congr' fun j => by rw [e' j]

theorem IsClassOf.comap_swapPlanes [Fintype ι] [DecidableEq ι]
    {L : Submodule Λᵐᵒᵖ (ι ⊕ ι → Λ)} {θ : OddLGroup w k} (h : IsClassOf k L θ) (S : Set ι)
    [DecidablePred (· ∈ S)] : IsClassOf k (L.comap (swapPlanes k w S)) θ := by
  set a := Fintype.card S
  set b := Fintype.card (Sᶜ : Set ι)
  set e' : Fin a ⊕ Fin b ≃ ι := ((Fintype.equivFin S).symm.sumCongr
    (Fintype.equivFin (Sᶜ : Set ι)).symm).trans (Equiv.Set.sumCompl S)
  set e : Fin (a + b) ≃ ι := finSumFinEquiv.symm.trans e'
  refine h.comap_SU e (sumSU (sigmaSU w k a) (1 : SU w k b)) (oddClass_sumSU_sigmaSU_one a b) _
    fun x => ?_
  have hM : (sumSU (sigmaSU w k a) (1 : SU w k b)).1.val =
      (blockSum (sigmaSU w k a).1.val (1 : SU w k b).1.val).submatrix
        (sumIndex a b).symm (sumIndex a b).symm := by
    have h := val_sumSU (sigmaSU w k a) (1 : SU w k b)
    have h' := congrArg (fun N => N.submatrix (sumIndex a b).symm (sumIndex a b).symm) h
    rwa [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id] at h'
  have hx : (x ∘ e.sumCongr e) ∘ sumIndex a b = x ∘ e'.sumCongr e' := by
    funext t
    rcases t with t | t <;> exact congrArg x (by simp [e, sumIndex])
  have he : e.sumCongr e ∘ sumIndex a b = e'.sumCongr e' := by
    funext t
    rcases t with t | t <;> simp [e, sumIndex]
  have key : blockSum (sigmaSU w k a).1.val (1 : SU w k b).1.val *ᵥ (x ∘ e'.sumCongr e') =
      swapPlanes k w S x ∘ e'.sumCongr e' := by
    have hσ : (sigmaSU w k a).1.val = fromBlocks 0 1 (sign k • 1) 0 := rfl
    have h1 : (1 : SU w k b).1.val = fromBlocks 1 0 0 1 := fromBlocks_one.symm
    have hy : x ∘ e'.sumCongr e' = Sum.elim
        (Sum.elim (fun j => x (.inl (e' (.inl j)))) fun j => x (.inl (e' (.inr j))))
        (Sum.elim (fun j => x (.inr (e' (.inl j)))) fun j => x (.inr (e' (.inr j)))) := by
      funext t
      rcases t with (t | t) | (t | t) <;> rfl
    have mem : ∀ j : Fin a, e' (.inl j) ∈ S := fun j =>
      ((Fintype.equivFin S).symm j).2
    have notMem : ∀ j : Fin b, e' (.inr j) ∉ S := fun j =>
      ((Fintype.equivFin (Sᶜ : Set ι)).symm j).2
    have hsign : ∀ v : Fin a → Λ, (sign k • (1 : Matrix (Fin a) (Fin a) Λ)) *ᵥ v =
        fun j => (((sign k : ℤ)) : Λ) * v j := by
      intro v
      funext j
      rw [smul_mulVec, one_mulVec, Pi.smul_apply, zsmul_eq_mul]
    rw [hy]
    simp only [blockSum, hσ, h1, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
      toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, fromBlocks_mulVec, Sum.elim_comp_inl,
      Sum.elim_comp_inr, zero_mulVec, one_mulVec, add_zero, zero_add, hsign]
    funext t
    rcases t with (t | t) | (t | t) <;> simp [swapPlanes, mem, notMem]
  rw [hM, submatrix_mulVec_equiv, Equiv.symm_symm, hx, key]
  funext t
  have h := congrFun he ((sumIndex a b).symm t)
  rw [Function.comp_apply, Equiv.apply_symm_apply] at h
  exact congrArg _ h.symm

end Algebra

end Novikov.WallSurgery.Odd
