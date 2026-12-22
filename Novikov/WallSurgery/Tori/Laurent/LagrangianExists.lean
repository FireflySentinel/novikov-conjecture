module

public import Novikov.WallSurgery.Tori.Laurent.LagrangianComplement

@[expose] public section

noncomputable section

namespace Novikov.WallSurgery.Tori.EvenResidue

open _root_.Novikov.Wall
open Novikov.WallSurgery.Odd (planes IsClassOf exists_isClassOf)
open Novikov.WhiteheadGroup
open Matrix MulOpposite
open scoped Matrix

variable {d k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "Λ" => LaurentCoeff d

local notation "W" => (1 : FreeAbelian d →* ℤˣ)

theorem stablyFreeProjectives_coeff (d : ℕ) : StablyFreeProjectives (LaurentCoeff d) :=
  (stablyFreeProjectives_freeAbelian d).of_ringEquiv
    (OrientedGroupRing.toGroupRing (w := (1 : FreeAbelian d →* ℤˣ))).symm

omit [DecidableEq ι] in
theorem exists_free_prod {M K : Submodule Λ (ι ⊕ ι → Λ)} (h : IsCompl M K) :
    ∃ p q : ℕ, Nonempty ((M × (Fin p → Λ)) ≃ₗ[Λ] (Fin q → Λ)) := by
  set π := M.projectionOnto K h with hπ
  have hs : π ∘ₗ M.subtype = LinearMap.id :=
    LinearMap.ext fun x => Submodule.projectionOnto_apply_left h x
  have : Module.Projective Λ M := Module.Projective.of_split M.subtype π hs
  have : Module.Finite Λ M :=
    Module.Finite.of_surjective π fun x => ⟨x.1, LinearMap.congr_fun hs x⟩
  have : Module.IsStablyFree Λ M := stablyFreeProjectives_coeff d M
  obtain ⟨G, _, _, _, _, _⟩ := Module.IsStablyFree.exist_free_prod Λ M
  have : Module.Finite Λ (M × G) := inferInstance
  exact ⟨_, _, ⟨((LinearEquiv.refl Λ M).prodCongr
    (Module.finBasis Λ G).equivFun.symm).trans (Module.finBasis Λ (M × G)).equivFun⟩⟩

def lagSumEquiv (M : Submodule (LaurentCoeff d) (ι ⊕ ι → LaurentCoeff d)) (s : ℕ) :
    lagSum M (lagG d (Fin s)) ≃ₗ[LaurentCoeff d] M × (Fin s → LaurentCoeff d) where
  toFun x := (⟨x.1 ∘ leftPlane ι (Fin s), x.2.1⟩, fun j => x.1 (rightPlane ι (Fin s) (Sum.inr j)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := ⟨sumVec y.1.1 (Sum.elim 0 y.2), by
    rw [mem_lagSum, sumVec_left, sumVec_right]
    exact ⟨y.1.2, (mem_lagG _).2 (Sum.elim_comp_inl _ _)⟩⟩
  left_inv x := by
    refine Subtype.ext (funext fun i => ?_)
    rcases i with (i | j) | (i | j)
    · rfl
    · exact (congrFun ((mem_lagG _).1 x.2.2) j).symm
    · rfl
    · rfl
  right_inv y := by
    refine Prod.ext (Subtype.ext ?_) rfl
    exact sumVec_left _ _

def lagSumEquivF (M : Submodule (LaurentCoeff d) (ι ⊕ ι → LaurentCoeff d)) (s : ℕ) :
    lagSum M (lagF d (Fin s)) ≃ₗ[LaurentCoeff d] M × (Fin s → LaurentCoeff d) where
  toFun x := (⟨x.1 ∘ leftPlane ι (Fin s), x.2.1⟩, fun j => x.1 (rightPlane ι (Fin s) (Sum.inl j)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := ⟨sumVec y.1.1 (Sum.elim y.2 0), by
    rw [mem_lagSum, sumVec_left, sumVec_right]
    exact ⟨y.1.2, (mem_lagF _).2 (Sum.elim_comp_inr _ _)⟩⟩
  left_inv x := by
    refine Subtype.ext (funext fun i => ?_)
    rcases i with (i | j) | (i | j)
    · rfl
    · rfl
    · rfl
    · exact (congrFun ((mem_lagF _).1 x.2.2) j).symm
  right_inv y := by
    refine Prod.ext (Subtype.ext ?_) rfl
    exact sumVec_left _ _

theorem free_prod_stable {M : Type*} [AddCommGroup M] [Module Λ M] {p q s : ℕ}
    (e : (M × (Fin p → Λ)) ≃ₗ[Λ] (Fin q → Λ)) (h : p ≤ s) :
    Nonempty ((M × (Fin s → Λ)) ≃ₗ[Λ] (Fin (q + (s - p)) → Λ)) := by
  let split : (Fin s → Λ) ≃ₗ[Λ] (Fin p → Λ) × (Fin (s - p) → Λ) :=
    (LinearEquiv.funCongrLeft Λ Λ
      (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h)))).trans
        (LinearEquiv.sumArrowLequivProdArrow _ _ _ _)
  exact ⟨((((LinearEquiv.refl _ M).prodCongr split).trans
    (LinearEquiv.prodAssoc _ _ _ _).symm).trans (e.prodCongr (LinearEquiv.refl _ _))).trans
      ((LinearEquiv.sumArrowLequivProdArrow _ _ _ _).symm.trans
        (LinearEquiv.funCongrLeft Λ Λ finSumFinEquiv.symm))⟩

def opSubmodule (M : Submodule (LaurentCoeff d) (ι → LaurentCoeff d)) :
    Submodule (LaurentCoeff d)ᵐᵒᵖ (ι → LaurentCoeff d) where
  carrier := M
  add_mem' := M.add_mem
  zero_mem' := M.zero_mem
  smul_mem' c x hx := by
    have h : c • x = c.unop • x := funext fun _ => mul_comm _ _
    rw [h]
    exact M.smul_mem _ hx

def opEquiv {M : Submodule (LaurentCoeff d) (ι → LaurentCoeff d)} {κ : Type*}
    (e : M ≃ₗ[LaurentCoeff d] (κ → LaurentCoeff d)) :
    opSubmodule M ≃ₗ[(LaurentCoeff d)ᵐᵒᵖ] (κ → LaurentCoeff d) where
  toFun x := e ⟨x.1, x.2⟩
  invFun y := ⟨(e.symm y).1, (e.symm y).2⟩
  left_inv x := Subtype.ext (congrArg Subtype.val (e.symm_apply_apply ⟨x.1, x.2⟩))
  right_inv y := e.apply_symm_apply y
  map_add' x y := e.map_add ⟨x.1, x.2⟩ ⟨y.1, y.2⟩
  map_smul' c x := by
    have h : (⟨(c • x).1, (c • x).2⟩ : M) = c.unop • ⟨x.1, x.2⟩ :=
      Subtype.ext (funext fun _ => mul_comm _ _)
    have h' : c • e ⟨x.1, x.2⟩ = c.unop • e ⟨x.1, x.2⟩ := funext fun _ => mul_comm _ _
    change e ⟨(c • x).1, (c • x).2⟩ = c • e ⟨x.1, x.2⟩
    rw [h, h', e.map_smul]

theorem isLagClass_of_isClassOf {L : Submodule Λ (ι ⊕ ι → Λ)} {θ : OddLGroup W k}
    (h : IsClassOf k (opSubmodule L) θ) : IsLagClass k L θ := by
  obtain ⟨n, e, a, ha, rfl⟩ := h
  set A : PlaneUnitary d k (Fin n) := ⟨a.1, a.2.1⟩ with hA
  refine ⟨reindexUnitary e A, fun x => ?_, ?_⟩
  · have key (y : ι → Λ) : (reindexUnitary e A).1.val *ᵥ Sum.elim y 0 =
        (blockMatrix a.1 *ᵥ Sum.elim (y ∘ e) 0) ∘ (e.sumCongr e).symm := by
      rw [reindexUnitary_mulVec]
      have h₁ : Sum.elim y (0 : ι → Λ) ∘ e.sumCongr e = Sum.elim (y ∘ e) 0 := by
        funext i
        rcases i with i | i <;> rfl
      rw [h₁]
    have cancel : (x ∘ e.sumCongr e) ∘ (e.sumCongr e).symm = x := by
      rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
    have hx := ha (x ∘ e.sumCongr e)
    rw [cancel] at hx
    change x ∈ opSubmodule L ↔ _
    rw [hx]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨y ∘ e.symm, ?_⟩
      rw [key, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id, ← hy, cancel]
    · rintro ⟨y, rfl⟩
      refine ⟨y ∘ e, ?_⟩
      rw [key, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
  · have h₁ : suOf (Equiv.refl (Fin n)) A = a := by
      refine Subtype.ext (Units.ext (matrix_eq_of_mulVec fun z => ?_))
      change (reindexUnitary (Equiv.refl (Fin n)) A).1.val *ᵥ z = a.1.val *ᵥ z
      rw [reindexUnitary_mulVec]
      have h₂ : z ∘ (Equiv.refl (Fin n)).sumCongr (Equiv.refl (Fin n)) = z := by
        funext i
        rcases i with i | i <;> rfl
      rw [h₂]
      funext i
      rcases i with i | i <;> rfl
    rw [unitaryClass_reindex, unitaryClass_eq (Equiv.refl (Fin n)), h₁]

theorem exists_isStableClass {L K : Submodule Λ (ι ⊕ ι → Λ)} (hL : IsIsotropic k L)
    (hK : IsIsotropic k K) (hs : K ⊔ L = ⊤) :
    ∃ θ : OddLGroup W k, IsStableClass k L θ := by
  have compl : IsCompl L K := by
    refine IsCompl.of_eq (eq_bot_iff.2 fun x hx => ?_) (by rw [sup_comm, hs])
    exact eq_zero_of_mem_of_sup hL hK (by rw [sup_comm, hs]) hx.1 hx.2
  obtain ⟨p, q, ⟨eL⟩⟩ := exists_free_prod compl
  obtain ⟨p', q', ⟨eK⟩⟩ := exists_free_prod compl.symm
  set s := p + p' with hsdef
  set L' := lagSum L (lagG d (Fin s)) with hL'
  set K' := lagSum K (lagF d (Fin s)) with hK'
  have iL : IsIsotropic k L' := hL.sum isIsotropic_lagG
  have iK : IsIsotropic k K' := hK.sum isIsotropic_lagF
  have sup : L' ⊔ K' = ⊤ := lagSum_sup (by rw [sup_comm, hs])
    (by rw [sup_comm, lagF_sup_lagG])
  have inf (x) (hxL : x ∈ L') (hxK : x ∈ K') : x = 0 :=
    eq_zero_of_mem_of_sup iL iK sup hxL hxK
  obtain ⟨fL⟩ := free_prod_stable eL (s := s) (by omega)
  obtain ⟨fK⟩ := free_prod_stable eK (s := s) (by omega)
  have compl' : IsCompl (opSubmodule L') (opSubmodule K') := by
    refine IsCompl.of_eq (eq_bot_iff.2 fun x hx => ?_) (eq_top_iff.2 fun x _ => ?_)
    · exact inf x hx.1 hx.2
    · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (sup ▸ Submodule.mem_top : x ∈ L' ⊔ K')
      exact Submodule.mem_sup.2 ⟨a, ha, b, hb, rfl⟩
  have eL' := opEquiv ((lagSumEquiv L s).trans fL)
  have eQ := (Submodule.quotientEquivOfIsCompl _ _ compl').trans
    (opEquiv ((lagSumEquivF K s).trans fK))
  have hmax (y) (hy : ∀ x ∈ L', (planes W k (ι ⊕ Fin s)).pairing x y = 0) : y ∈ L' := by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (sup ▸ Submodule.mem_top : y ∈ L' ⊔ K')
    have hb0 : b = 0 := by
      refine eq_zero_of_pairing (k := k) b fun x => ?_
      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 (sup ▸ Submodule.mem_top : x ∈ L' ⊔ K')
      have h₁ := hy u hu
      rw [(planes W k (ι ⊕ Fin s)).pairing_add_right, iL.pairing u hu a ha, zero_add] at h₁
      rw [pairing_add_left, h₁, iK.pairing v hv b hb, add_zero]
    rw [hb0, add_zero]
    exact ha
  obtain ⟨θ, hθ⟩ := exists_isClassOf (k := k) (opSubmodule L') iL.pairing iL.selfInt hmax eL' eQ
  exact ⟨θ, s, isLagClass_of_isClassOf hθ⟩

end Novikov.WallSurgery.Tori.EvenResidue
