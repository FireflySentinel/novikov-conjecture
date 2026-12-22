module

public import Novikov.WallSurgery.Odd.Relations
public import Novikov.WallSurgery.LGroup.NormalForm
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

@[expose] public section

noncomputable section

open Matrix MulOpposite
open scoped Matrix

namespace Novikov.Wall

instance OrientedGroupRing.instCommRingOfCommGroup {π : Type*} [CommGroup π] {w : π →* ℤˣ} :
    CommRing (OrientedGroupRing w) :=
  { (inferInstance : Ring (OrientedGroupRing w)) with
    mul_comm := fun a b => mul_comm (G := MonoidAlgebra ℤ π) a b }

end Novikov.Wall

namespace Novikov.WallSurgery.Odd

open Novikov.Wall

section Planes

variable {π : Type*} [Group π] (w : π →* ℤˣ) (k : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι]

def planes : Wall.HermitianForm w k (ι ⊕ ι) := Wall.HermitianForm.ofMatrix k (fromBlocks 0 1 0 0)

theorem planes_fin (r : ℕ) : planes w k (Fin r) = Wall.HermitianForm.hyperbolic w k r := rfl

end Planes

section Adjoin

variable {R : Type*} [Ring R] {ι : Type*} (κ : Type*)

def adjoinPlanes (L : Submodule Rᵐᵒᵖ (ι ⊕ ι → R)) :
    Submodule Rᵐᵒᵖ ((ι ⊕ κ) ⊕ (ι ⊕ κ) → R) :=
  L.comap (LinearMap.funLeft _ _ (Sum.map Sum.inl Sum.inl)) ⊓
    ⨅ j : κ, LinearMap.ker (LinearMap.proj (Sum.inl (Sum.inr j)))

variable {κ}

theorem mem_adjoinPlanes {L : Submodule Rᵐᵒᵖ (ι ⊕ ι → R)}
    (x : (ι ⊕ κ) ⊕ (ι ⊕ κ) → R) :
    x ∈ adjoinPlanes κ L ↔
      x ∘ Sum.map Sum.inl Sum.inl ∈ L ∧ ∀ j : κ, x (Sum.inl (Sum.inr j)) = 0 := by
  rw [adjoinPlanes, Submodule.mem_inf, Submodule.mem_iInf]
  rfl

def adjoinedVector (y : ι ⊕ ι → R) (a b : κ → R) : (ι ⊕ κ) ⊕ (ι ⊕ κ) → R :=
  Sum.elim (Sum.elim (y ∘ Sum.inl) a) (Sum.elim (y ∘ Sum.inr) b)

omit [Ring R] in
theorem adjoinedVector_comp (y : ι ⊕ ι → R) (a b : κ → R) :
    adjoinedVector y a b ∘ Sum.map Sum.inl Sum.inl = y := by
  funext i
  rcases i with i | i <;> rfl

omit [Ring R] in
theorem adjoinedVector_eta (x : (ι ⊕ κ) ⊕ (ι ⊕ κ) → R) :
    adjoinedVector (x ∘ Sum.map Sum.inl Sum.inl) (fun j => x (Sum.inl (Sum.inr j)))
      (fun j => x (Sum.inr (Sum.inr j))) = x := by
  funext i
  rcases i with (i | i) | (i | i) <;> rfl

def adjoinPlanesEquiv (L : Submodule Rᵐᵒᵖ (ι ⊕ ι → R)) :
    adjoinPlanes κ L ≃ₗ[Rᵐᵒᵖ] L × (κ → R) where
  toFun x := (⟨x.1 ∘ Sum.map Sum.inl Sum.inl, ((mem_adjoinPlanes x.1).1 x.2).1⟩,
    fun j => x.1 (Sum.inr (Sum.inr j)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := ⟨adjoinedVector y.1.1 0 y.2, (mem_adjoinPlanes _).2
    ⟨by
      rw [adjoinedVector_comp]
      exact y.1.2, fun _ => rfl⟩⟩
  left_inv x := by
    refine Subtype.ext ?_
    conv_rhs => rw [← adjoinedVector_eta x.1]
    change adjoinedVector _ 0 _ = adjoinedVector _ _ _
    congr 1
    exact funext fun j => (((mem_adjoinPlanes x.1).1 x.2).2 j).symm
  right_inv y := by
    refine Prod.ext (Subtype.ext ?_) rfl
    exact adjoinedVector_comp _ _ _

def adjoinPlanesMeridians (L : Submodule Rᵐᵒᵖ (ι ⊕ ι → R)) :
    ((ι ⊕ κ) ⊕ (ι ⊕ κ) → R) →ₗ[Rᵐᵒᵖ] ((ι ⊕ ι → R) ⧸ L) × (κ → R) :=
  (L.mkQ.comp (LinearMap.funLeft _ _ (Sum.map Sum.inl Sum.inl))).prod
    (LinearMap.funLeft _ _ fun j => Sum.inl (Sum.inr j))

theorem ker_adjoinPlanesMeridians (L : Submodule Rᵐᵒᵖ (ι ⊕ ι → R)) :
    LinearMap.ker (adjoinPlanesMeridians (κ := κ) L) = adjoinPlanes κ L := by
  ext x
  rw [LinearMap.mem_ker, mem_adjoinPlanes]
  change (L.mkQ (x ∘ Sum.map Sum.inl Sum.inl), fun j => x (Sum.inl (Sum.inr j))) = 0 ↔ _
  rw [Prod.mk_eq_zero, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, funext_iff]
  rfl

theorem surjective_adjoinPlanesMeridians (L : Submodule Rᵐᵒᵖ (ι ⊕ ι → R)) :
    Function.Surjective (adjoinPlanesMeridians (κ := κ) L) := by
  rintro ⟨q, a⟩
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective L q
  refine ⟨adjoinedVector y a 0, Prod.ext ?_ rfl⟩
  change L.mkQ (adjoinedVector y a 0 ∘ Sum.map Sum.inl Sum.inl) = L.mkQ y
  rw [adjoinedVector_comp]

def quotientAdjoinPlanesEquiv (L : Submodule Rᵐᵒᵖ (ι ⊕ ι → R)) :
    (((ι ⊕ κ) ⊕ (ι ⊕ κ) → R) ⧸ adjoinPlanes κ L) ≃ₗ[Rᵐᵒᵖ] ((ι ⊕ ι → R) ⧸ L) × (κ → R) :=
  (Submodule.quotEquivOfEq _ _ (ker_adjoinPlanesMeridians L).symm).trans
    (LinearMap.quotKerEquivOfSurjective _ (surjective_adjoinPlanesMeridians L))

end Adjoin

section Free

variable {R : Type*} [Ring R]

def freeOfStablyFree {M : Type*} [AddCommGroup M] [Module Rᵐᵒᵖ M] {p q s : ℕ}
    (e : (M × (Fin p → R)) ≃ₗ[Rᵐᵒᵖ] (Fin q → R)) (h : p ≤ s) :
    (M × (Fin s → R)) ≃ₗ[Rᵐᵒᵖ] (Fin (q + (s - p)) → R) :=
  let split : (Fin s → R) ≃ₗ[Rᵐᵒᵖ] (Fin p → R) × (Fin (s - p) → R) :=
    (LinearEquiv.funCongrLeft Rᵐᵒᵖ R
      (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h)))).trans
        (LinearEquiv.sumArrowLequivProdArrow _ _ _ _)
  ((((LinearEquiv.refl _ M).prodCongr split).trans (LinearEquiv.prodAssoc _ _ _ _).symm).trans
    (e.prodCongr (LinearEquiv.refl _ _))).trans
      ((LinearEquiv.sumArrowLequivProdArrow _ _ _ _).symm.trans
        (LinearEquiv.funCongrLeft Rᵐᵒᵖ R finSumFinEquiv.symm))

end Free

section Rank

variable {R : Type*} [CommRing R] [Nontrivial R]

def opEquivSelf (ι : Type*) : (ι → R) ≃ₗ[Rᵐᵒᵖ] (ι → Rᵐᵒᵖ) where
  toFun x i := op (x i)
  invFun x i := (x i).unop
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_le_of_injective_op {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : (ι → R) →ₗ[Rᵐᵒᵖ] (κ → R)) (hf : Function.Injective f) :
    Fintype.card ι ≤ Fintype.card κ := by
  have : Nontrivial Rᵐᵒᵖ := op_injective.nontrivial
  let a : (Fin (Fintype.card ι) → Rᵐᵒᵖ) ≃ₗ[Rᵐᵒᵖ] (ι → R) :=
    (LinearEquiv.funCongrLeft Rᵐᵒᵖ Rᵐᵒᵖ (Fintype.equivFin ι)).trans (opEquivSelf ι).symm
  let b : (κ → R) ≃ₗ[Rᵐᵒᵖ] (Fin (Fintype.card κ) → Rᵐᵒᵖ) :=
    (opEquivSelf κ).trans (LinearEquiv.funCongrLeft Rᵐᵒᵖ Rᵐᵒᵖ (Fintype.equivFin κ).symm)
  exact le_of_fin_injective Rᵐᵒᵖ (b.toLinearMap.comp (f.comp a.toLinearMap))
    (b.injective.comp (hf.comp a.injective))

end Rank

section Classes

variable {d k : ℕ} {w : Multiplicative (Fin d → ℤ) →* ℤˣ} {ι κ : Type*}

local notation "Λ" => OrientedGroupRing w

instance : Nontrivial Λ :=
  inferInstanceAs (Nontrivial (MonoidAlgebra ℤ (Multiplicative (Fin d → ℤ))))

variable (k) in
def IsClassOf (L : Submodule Λᵐᵒᵖ (ι ⊕ ι → Λ)) (θ : OddLGroup w k) : Prop :=
  ∃ (n : ℕ) (e : Fin n ≃ ι) (a : SU w k n),
    (∀ x : Fin n ⊕ Fin n → Λ, x ∘ (e.sumCongr e).symm ∈ L ↔
      ∃ y : Fin n → Λ, x = blockMatrix a.1 *ᵥ Sum.elim y 0) ∧ θ = OddLGroup.mk a

theorem IsClassOf.reindex {L : Submodule Λᵐᵒᵖ (ι ⊕ ι → Λ)} {θ : OddLGroup w k}
    (h : IsClassOf k L θ) (e : κ ≃ ι) :
    IsClassOf k (L.comap (LinearMap.funLeft _ _ (e.sumCongr e).symm)) θ := by
  obtain ⟨n, f, a, ha, rfl⟩ := h
  refine ⟨n, f.trans e.symm, a, fun x => ?_, rfl⟩
  rw [← ha x]
  refine Iff.of_eq (congrArg (· ∈ L) (funext fun i => ?_))
  rcases i with i | i <;> simp [LinearMap.funLeft_apply]

theorem mulVec_permSU {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n ⊕ Fin n → Λ) :
    (permSU w k σ).1.val *ᵥ x = x ∘ σ.sumCongr σ := by
  rw [val_permSU, fromBlocks_mulVec]
  funext i
  rcases i with i | i <;> simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mulVec]

theorem exists_mulVec_iff {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    (g : GL ι R) {S : Type*} (s : S → ι → R) (x : ι → R) :
    (∃ y, g.val *ᵥ x = s y) ↔ ∃ y, x = (g⁻¹).val *ᵥ s y := by
  refine exists_congr fun y => ⟨fun h => ?_, fun h => ?_⟩
  · rw [← h, mulVec_mulVec, Units.inv_mul, one_mulVec]
  · rw [h, mulVec_mulVec, Units.mul_inv, one_mulVec]

theorem exists_mulVec_mul {n : ℕ} (g h : SU w k n) (x : Fin n ⊕ Fin n → Λ) :
    (∃ y : Fin n → Λ, x = blockMatrix (g * h).1 *ᵥ Sum.elim y 0) ↔
      ∃ y : Fin n → Λ, (g⁻¹).1.val *ᵥ x = blockMatrix h.1 *ᵥ Sum.elim y 0 := by
  refine (exists_congr fun y => ?_).trans (exists_mulVec_iff (g⁻¹).1
    (fun y : Fin n → Λ => blockMatrix h.1 *ᵥ Sum.elim y 0) x).symm
  change x = (g.1.val * h.1.val) *ᵥ Sum.elim y 0 ↔ _
  rw [← mulVec_mulVec]
  change x = g.1.val *ᵥ (h.1.val *ᵥ Sum.elim y 0) ↔
    x = ((g.1)⁻¹⁻¹).val *ᵥ (h.1.val *ᵥ Sum.elim y 0)
  rw [inv_inv]

theorem IsClassOf.unique {L : Submodule Λᵐᵒᵖ (ι ⊕ ι → Λ)} {θ θ' : OddLGroup w k}
    (h : IsClassOf k L θ) (h' : IsClassOf k L θ') : θ = θ' := by
  obtain ⟨n, e, a, ha, rfl⟩ := h
  obtain ⟨m, e', a', ha', rfl⟩ := h'
  obtain rfl : m = n := Fin.equiv_iff_eq.1 ⟨e'.trans e.symm⟩
  set σ : Equiv.Perm (Fin m) := e'.trans e.symm
  have key : OddLGroup.mk (permSU w k σ * a) = OddLGroup.mk a := by
    rw [oddClass_mul, oddClass_of_mem_TU (permSU_mem_TU σ), zero_add]
  rw [← key]
  refine (oddClass_eq_of_lagrangian _ _ fun x => ?_).symm
  have hx : x ∘ (e'.sumCongr e').symm =
      (x ∘ (σ.sumCongr σ).symm) ∘ (e.sumCongr e).symm := by
    funext i
    rcases i with i | i <;> simp [σ]
  have hperm : ((permSU w k σ)⁻¹).1.val *ᵥ x = x ∘ (σ.sumCongr σ).symm := by
    have h₁ : (permSU w k σ).1.val *ᵥ (x ∘ (σ.sumCongr σ).symm) = x := by
      rw [mulVec_permSU]
      funext i
      exact congrArg x ((σ.sumCongr σ).symm_apply_apply i)
    conv_lhs => rw [← h₁]
    rw [mulVec_mulVec]
    have h₂ : ((permSU w k σ)⁻¹).1.val * (permSU w k σ).1.val = 1 :=
      Units.inv_mul (permSU w k σ).1
    rw [h₂, one_mulVec]
  rw [exists_mulVec_mul, hperm, ← ha, ← hx, ha']

theorem IsClassOf.comap_TU {L : Submodule Λᵐᵒᵖ (ι ⊕ ι → Λ)} {θ : OddLGroup w k}
    (h : IsClassOf k L θ) [Fintype ι] [DecidableEq ι] (C : GL ι Λ)
    (T : (ι ⊕ ι → Λ) →ₗ[Λᵐᵒᵖ] (ι ⊕ ι → Λ))
    (hT : ∀ x, T x = (hyperbolicGL C).val *ᵥ x) : IsClassOf k (L.comap T) θ := by
  obtain ⟨n, e, a, ha, rfl⟩ := h
  have hC : reindexGL (w := w) e.symm C ∈ simpleGL (Fin n) := by
    rw [simpleGL_eq_top]
    trivial
  set g : SU w k n := hyperbolicSU hC
  refine ⟨n, e, g⁻¹ * a, fun x => ?_, ?_⟩
  · have hg : g.1.val *ᵥ x = (T (x ∘ (e.sumCongr e).symm)) ∘ e.sumCongr e := by
      rw [hT]
      change (hyperbolicGL (reindexGL (w := w) e.symm C)).val *ᵥ x = _
      rw [hyperbolicGL, hyperbolicGL, val_blockGL, val_blockGL, fromBlocks_mulVec,
        fromBlocks_mulVec]
      have h₁ : ∀ (B : GL ι Λ) (y : Fin n → Λ),
          (reindexGL (w := w) e.symm B).val *ᵥ y = (B.val *ᵥ (y ∘ e.symm)) ∘ e := by
        intro B y
        rw [val_reindexGL]
        exact submatrix_mulVec_equiv _ _ _ _
      have h₂ : (((star (reindexGL (w := w) e.symm C))⁻¹ : GL (Fin n) Λ)) =
          reindexGL e.symm (star C)⁻¹ := by
        refine inv_eq_of_mul_eq_one_left (Units.ext ?_)
        rw [Units.val_mul, Units.val_one, Units.coe_star, val_reindexGL, val_reindexGL,
          star_eq_conjTranspose, conjTranspose_submatrix, submatrix_mul_equiv]
        have h : (((star C)⁻¹ : GL ι Λ)).val * (C.val)ᴴ = 1 := (star C).inv_val
        rw [h, submatrix_one_equiv]
      rw [h₂, h₁, h₁]
      funext i
      rcases i with i | i <;> simp [Function.comp_def]
    have hx : (T (x ∘ (e.sumCongr e).symm)) = (g.1.val *ᵥ x) ∘ (e.sumCongr e).symm := by
      rw [hg]
      funext i
      exact congrArg _ ((e.sumCongr e).apply_symm_apply i).symm
    rw [Submodule.mem_comap, hx, ha, exists_mulVec_mul, inv_inv]
  · rw [oddClass_mul]
    have h0 : OddLGroup.mk g⁻¹ = (0 : OddLGroup w k) :=
      oddClass_of_mem_TU (inv_mem (hyperbolicSU_mem_TU hC))
    rw [h0, zero_add]

theorem oddClass_sumSU_sigmaSU {n s : ℕ} (a : SU w k n) :
    OddLGroup.mk (sumSU a (sigmaSU w k s)) = OddLGroup.mk a := by
  have h₁ : StableSU.of w k (n + s) (embSU w k (leftPlanes n s) a) = StableSU.of w k n a :=
    StableSU.of_embSU_castLE (Nat.le_add_right n s) a
  have h₂ : StableSU.of w k (n + s) (embSU w k (rightPlanes n s) (sigmaSU w k s)) ∈ RU w k :=
    (StableSU.of_embSU_mem_RU_iff_of _ _).2 (of_sigmaSU_mem_RU s)
  unfold OddLGroup.mk
  rw [sumSU, map_mul, h₁, QuotientGroup.mk_mul_of_mem _ h₂]

theorem exists_mulVec_sumSU_sigmaSU {n s : ℕ} (a : SU w k n)
    (x : Fin (n + s) ⊕ Fin (n + s) → Λ) :
    (∃ y : Fin (n + s) → Λ, x = blockMatrix (sumSU a (sigmaSU w k s)).1 *ᵥ Sum.elim y 0) ↔
      (∃ y : Fin n → Λ, x ∘ Sum.map (Fin.castAdd s) (Fin.castAdd s) =
        blockMatrix a.1 *ᵥ Sum.elim y 0) ∧ ∀ j : Fin s, x (Sum.inl (Fin.natAdd n j)) = 0 := by
  have expand : ∀ y : Fin (n + s) → Λ,
      (blockMatrix (sumSU a (sigmaSU w k s)).1 *ᵥ Sum.elim y 0) ∘ sumIndex n s =
        adjoinedVector (blockMatrix a.1 *ᵥ Sum.elim (y ∘ Fin.castAdd s) 0) 0
          (sign k • (y ∘ Fin.natAdd n)) := by
    intro y
    have h₁ := submatrix_mulVec_equiv (blockMatrix (sumSU a (sigmaSU w k s)).1)
      (Sum.elim y 0 ∘ sumIndex n s) (sumIndex n s) (sumIndex n s)
    have h₂ : (Sum.elim y (0 : Fin (n + s) → Λ) ∘ sumIndex n s) ∘ (sumIndex n s).symm =
        Sum.elim y 0 := by
      funext i
      exact congrArg _ ((sumIndex n s).apply_symm_apply i)
    rw [h₂] at h₁
    rw [← h₁]
    have h₃ : (blockMatrix (sumSU a (sigmaSU w k s)).1).submatrix (sumIndex n s) (sumIndex n s) =
        blockSum a.1.val (sigmaSU w k s).1.val := val_sumSU a (sigmaSU w k s)
    have h₄ : Sum.elim y (0 : Fin (n + s) → Λ) ∘ sumIndex n s =
        Sum.elim (Sum.elim (y ∘ Fin.castAdd s) (y ∘ Fin.natAdd n)) 0 := by
      funext i
      rcases i with (i | i) | (i | i) <;> rfl
    rw [h₃, h₄, blockSum, fromBlocks_mulVec]
    have hσ : (sigmaSU w k s).1.val = fromBlocks 0 1 (sign k • 1) 0 := rfl
    have ha : blockMatrix a.1 *ᵥ Sum.elim (y ∘ Fin.castAdd s) 0 =
        Sum.elim (a.1.val.toBlocks₁₁ *ᵥ (y ∘ Fin.castAdd s))
          (a.1.val.toBlocks₂₁ *ᵥ (y ∘ Fin.castAdd s)) := by
      conv_lhs => rw [← fromBlocks_toBlocks (blockMatrix a.1)]
      rw [fromBlocks_mulVec]
      simp
    simp only [hσ, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
      toBlocks_fromBlocks₂₂, Sum.elim_comp_inl, Sum.elim_comp_inr, fromBlocks_mulVec,
      mulVec_zero, zero_mulVec, add_zero, zero_add, ha]
    funext i
    rcases i with (i | i) | (i | i) <;> simp [adjoinedVector]
  have hcomp : ∀ u : Fin (n + s) ⊕ Fin (n + s) → Λ,
      (u ∘ sumIndex n s) ∘ Sum.map Sum.inl Sum.inl =
        u ∘ Sum.map (Fin.castAdd s) (Fin.castAdd s) := by
    intro u
    funext i
    rcases i with i | i <;> rfl
  constructor
  · rintro ⟨y, hy⟩
    have h := (congrArg (· ∘ sumIndex n s) hy).trans (expand y)
    refine ⟨⟨y ∘ Fin.castAdd s, ?_⟩, fun j => congrFun h (Sum.inl (Sum.inr j))⟩
    rw [← hcomp, h, adjoinedVector_comp]
  · rintro ⟨⟨y, hy⟩, h0⟩
    obtain ⟨u, hu⟩ : ∃ u : ℤˣ, (u : ℤ) = sign k :=
      ⟨(-1) ^ k, by rw [sign, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]⟩
    set b : Fin s → Λ := fun j => x (Sum.inr (Fin.natAdd n j))
    set y' : Fin (n + s) → Λ := Fin.addCases y (sign k • b)
    have hl : y' ∘ Fin.castAdd s = y := funext fun i => by
      change Fin.addCases (motive := fun _ => Λ) y (sign k • b) (Fin.castAdd s i) = y i
      rw [Fin.addCases_left]
    have hr : y' ∘ Fin.natAdd n = sign k • b := funext fun i => by
      change Fin.addCases (motive := fun _ => Λ) y (sign k • b) (Fin.natAdd n i) = (sign k • b) i
      rw [Fin.addCases_right]
    refine ⟨y', ?_⟩
    have h := expand y'
    rw [hl, hr, smul_smul, QuadraticQuotient.sign_mul_sign, one_smul, ← hy, ← hcomp] at h
    have e : adjoinedVector ((x ∘ sumIndex n s) ∘ Sum.map Sum.inl Sum.inl) 0 b =
        x ∘ sumIndex n s := by
      conv_rhs => rw [← adjoinedVector_eta (x ∘ sumIndex n s)]
      congr 1
      exact funext fun j => (h0 j).symm
    rw [e] at h
    funext i
    have hi := congrFun h ((sumIndex n s).symm i)
    simpa using hi.symm

theorem IsClassOf.adjoin {L : Submodule Λᵐᵒᵖ (ι ⊕ ι → Λ)} {θ : OddLGroup w k}
    (h : IsClassOf k L θ) (s : ℕ) : IsClassOf k (adjoinPlanes (Fin s) L) θ := by
  obtain ⟨n, e, a, ha, rfl⟩ := h
  set e' : Fin (n + s) ≃ ι ⊕ Fin s := finSumFinEquiv.symm.trans (e.sumCongr (Equiv.refl _))
  refine ⟨n + s, e', sumSU a (sigmaSU w k s), fun x => ?_, (oddClass_sumSU_sigmaSU a).symm⟩
  have h₁ : (x ∘ (e'.sumCongr e').symm) ∘ Sum.map Sum.inl Sum.inl =
      (x ∘ Sum.map (Fin.castAdd s) (Fin.castAdd s)) ∘ (e.sumCongr e).symm := by
    funext i
    rcases i with i | i <;> rfl
  rw [mem_adjoinPlanes, h₁, ha, exists_mulVec_sumSU_sigmaSU]
  rfl

theorem exists_isClassOf_of_free {n a b : ℕ} (L : Submodule Λᵐᵒᵖ (Fin n ⊕ Fin n → Λ))
    (hiso : ∀ x ∈ L, ∀ y ∈ L, (planes w k (Fin n)).pairing x y = 0)
    (hself : ∀ x ∈ L, (planes w k (Fin n)).selfInt x = 0)
    (hmax : ∀ y, (∀ x ∈ L, (planes w k (Fin n)).pairing x y = 0) → y ∈ L)
    (eL : L ≃ₗ[Λᵐᵒᵖ] (Fin a → Λ))
    (eQ : ((Fin n ⊕ Fin n → Λ) ⧸ L) ≃ₗ[Λᵐᵒᵖ] (Fin b → Λ)) :
    ∃ θ, IsClassOf k L θ := by
  have : Module.Projective Λᵐᵒᵖ ((Fin n ⊕ Fin n → Λ) ⧸ L) :=
    Module.Projective.of_equiv (eQ.trans (opEquivSelf (Fin b))).symm
  obtain ⟨s, hs⟩ := Module.projective_lifting_property L.mkQ LinearMap.id
    (Submodule.mkQ_surjective L)
  have hsplit : Function.Bijective (L.subtype.coprod s) := by
    have hq : ∀ q, L.mkQ (s q) = q := fun q => LinearMap.congr_fun hs q
    have h0 : ∀ l : L, L.mkQ l.1 = 0 := fun l => (Submodule.Quotient.mk_eq_zero L).2 l.2
    constructor
    · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      rintro ⟨l, q⟩ h
      change l.1 + s q = 0 at h
      have hq0 : q = 0 := by
        have h' := congrArg L.mkQ h
        rwa [map_add, h0, zero_add, hq, map_zero] at h'
      rw [hq0, map_zero, add_zero] at h
      exact Prod.ext (Subtype.ext h) hq0
    · intro x
      have hm : x - s (L.mkQ x) ∈ L := by
        refine (Submodule.Quotient.mk_eq_zero L).1 ?_
        change L.mkQ (x - s (L.mkQ x)) = 0
        rw [map_sub, hq, sub_self]
      exact ⟨(⟨_, hm⟩, L.mkQ x), sub_add_cancel _ _⟩
  set β : (Fin a ⊕ Fin b → Λ) ≃ₗ[Λᵐᵒᵖ] (Fin n ⊕ Fin n → Λ) :=
    ((LinearEquiv.sumArrowLequivProdArrow (Fin a) (Fin b) Λᵐᵒᵖ Λ).trans
      (eL.symm.prodCongr eQ.symm)).trans (LinearEquiv.ofBijective _ hsplit)
  have hβ : ∀ u : Fin a → Λ, β (Sum.elim u 0) = (eL.symm u).1 := by
    intro u
    change (eL.symm u).1 + s (eQ.symm 0) = (eL.symm u).1
    rw [map_zero, map_zero, add_zero]
  have hL : ∀ x, x ∈ L ↔ ∃ u : Fin a → Λ, x = β (Sum.elim u 0) := by
    intro x
    constructor
    · intro hx
      exact ⟨eL ⟨x, hx⟩, by rw [hβ, eL.symm_apply_apply]⟩
    · rintro ⟨u, rfl⟩
      rw [hβ]
      exact (eL.symm u).2
  have hab : a + b = n + n := by
    refine le_antisymm ?_ ?_
    · simpa using card_le_of_injective_op β.toLinearMap β.injective
    · simpa using card_le_of_injective_op β.symm.toLinearMap β.symm.injective
  let M : Matrix (Fin n ⊕ Fin n) (Fin a ⊕ Fin b) Λ :=
    fun i j => β (Pi.single j 1) i
  let N : Matrix (Fin a ⊕ Fin b) (Fin n ⊕ Fin n) Λ :=
    fun j i => β.symm (Pi.single i 1) j
  have expand : ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] (f : (σ → Λ) →ₗ[Λᵐᵒᵖ] (τ → Λ))
      (x : σ → Λ), f x = (fun i j => f (Pi.single j 1) i : Matrix τ σ Λ) *ᵥ x := by
    intro σ τ _ _ f x
    have hx : x = ∑ j, op (x j) • (Pi.single j 1 : σ → Λ) := Wall.HermitianForm.eq_sum_single x
    conv_lhs => rw [hx]
    rw [map_sum]
    funext i
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
    rfl
  have hM : ∀ x, β x = M *ᵥ x := fun x => expand β.toLinearMap x
  have hN : ∀ x, β.symm x = N *ᵥ x := fun x => expand β.symm.toLinearMap x
  have hMN : M * N = 1 := by
    refine ext_of_mulVec_single fun i => ?_
    rw [← mulVec_mulVec, ← hN, ← hM, β.apply_symm_apply, one_mulVec]
  have hNM : N * M = 1 := by
    refine ext_of_mulVec_single fun i => ?_
    rw [← mulVec_mulVec, ← hM, ← hN, β.symm_apply_apply, one_mulVec]
  set J : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) Λ := (sigmaGL w k n).val with hJ
  have hpair : ∀ x y : Fin n ⊕ Fin n → Λ,
      (planes w k (Fin n)).pairing x y = star x ⬝ᵥ J *ᵥ y := by
    intro x y
    have h : (fromBlocks 0 1 0 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) Λ) +
        sign k • (fromBlocks 0 1 0 0)ᴴ = J := by
      change _ = fromBlocks 0 1 (sign k • 1) 0
      rw [fromBlocks_conjTranspose, fromBlocks_smul, fromBlocks_add]
      simp
    change star x ⬝ᵥ _ *ᵥ y = _
    rw [h]
  set G : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) Λ := Mᴴ * J * M with hG
  have hGpair : ∀ x y, (planes w k (Fin n)).pairing (β x) (β y) = star x ⬝ᵥ G *ᵥ y := by
    intro x y
    rw [hpair, hM, hM, hG, star_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      dotProduct_mulVec, dotProduct_mulVec, vecMul_vecMul, ← dotProduct_mulVec, mulVec_mulVec]
  set G' : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) Λ := N * (sigmaGL w k n).inv * Nᴴ with hG'
  have hGG' : G * G' = 1 := by
    have h₁ : M * (N * (sigmaGL w k n).inv * Nᴴ) = (sigmaGL w k n).inv * Nᴴ := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hMN, Matrix.one_mul]
    have h₂ : J * (sigmaGL w k n).inv = 1 := (sigmaGL w k n).val_inv
    rw [hG, hG', Matrix.mul_assoc (Mᴴ * J), h₁, Matrix.mul_assoc, ← Matrix.mul_assoc J, h₂,
      Matrix.one_mul, ← conjTranspose_mul, hNM, conjTranspose_one]
  have hG'G : G' * G = 1 := mul_eq_one_comm.1 hGG'
  have hzero : G.toBlocks₁₁ = 0 := by
    refine ext_of_mulVec_single fun j => ?_
    funext i
    have h := hiso (β (Sum.elim (Pi.single i 1) 0)) ((hL _).2 ⟨_, rfl⟩)
      (β (Sum.elim (Pi.single j 1) 0)) ((hL _).2 ⟨_, rfl⟩)
    rw [hGpair] at h
    conv_lhs at h => rw [← fromBlocks_toBlocks G]
    rw [fromBlocks_mulVec, show star (Sum.elim (Pi.single i 1) (0 : Fin b → Λ)) =
        Sum.elim (Pi.single i 1) 0 from by
      ext (t | t) <;> simp [Pi.single_apply, apply_ite star]] at h
    rw [sumElim_dotProduct_sumElim, Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero, add_zero,
      zero_dotProduct, add_zero, single_one_dotProduct] at h
    rw [zero_mulVec]
    exact h
  have hblocks : ∀ u : Fin a → Λ, ∀ v : Fin b → Λ,
      G *ᵥ Sum.elim u v = Sum.elim (G.toBlocks₁₂ *ᵥ v)
        (G.toBlocks₂₁ *ᵥ u + G.toBlocks₂₂ *ᵥ v) := by
    intro u v
    conv_lhs => rw [← fromBlocks_toBlocks G]
    rw [fromBlocks_mulVec, hzero]
    simp
  have inj : ∀ x y : Fin a ⊕ Fin b → Λ, G *ᵥ x = G *ᵥ y → x = y := by
    intro x y h
    have h' := congrArg (G' *ᵥ ·) h
    simpa only [mulVec_mulVec, hG'G, one_mulVec] using h'
  have h₂₁ : Function.Injective G.toBlocks₂₁.mulVec := by
    intro u u' h
    have e := inj (Sum.elim u 0) (Sum.elim u' 0) (by rw [hblocks, hblocks, h])
    exact funext fun i => congrFun e (Sum.inl i)
  have h₁₂ : ∀ v : Fin b → Λ, G.toBlocks₁₂ *ᵥ v = 0 → v = 0 := by
    intro v hv
    have hmem : β (Sum.elim 0 v) ∈ L := by
      refine hmax _ fun x hx => ?_
      obtain ⟨u, rfl⟩ := (hL x).1 hx
      rw [hGpair, hblocks, hv, show star (Sum.elim u (0 : Fin b → Λ)) =
          Sum.elim (star u) 0 from by ext (t | t) <;> simp]
      simp [sumElim_dotProduct_sumElim]
    obtain ⟨u, hu⟩ := (hL _).1 hmem
    have e := β.injective hu
    exact funext fun i => congrFun e (Sum.inr i)
  have hba : a ≤ b := by
    let f : (Fin a → Λ) →ₗ[Λᵐᵒᵖ] (Fin b → Λ) :=
      { toFun := G.toBlocks₂₁.mulVec
        map_add' := mulVec_add _
        map_smul' := fun c u => mulVec_smul G.toBlocks₂₁ c u }
    simpa using card_le_of_injective_op f h₂₁
  have hab' : b ≤ a := by
    let f : (Fin b → Λ) →ₗ[Λᵐᵒᵖ] (Fin a → Λ) :=
      { toFun := G.toBlocks₁₂.mulVec
        map_add' := mulVec_add _
        map_smul' := fun c u => mulVec_smul G.toBlocks₁₂ c u }
    have hf : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      exact fun v hv => h₁₂ v hv
    simpa using card_le_of_injective_op f hf
  obtain rfl : a = n := by omega
  obtain rfl : b = a := by omega
  have hX : G.toBlocks₁₂ * G'.toBlocks₂₁ = 1 := by
    have h := congrArg toBlocks₁₁ hGG'
    rw [← fromBlocks_toBlocks G, ← fromBlocks_toBlocks G', fromBlocks_multiply, hzero,
      toBlocks_fromBlocks₁₁, ← fromBlocks_one, toBlocks_fromBlocks₁₁] at h
    simpa using h
  let X : GL (Fin b) Λ := ⟨G.toBlocks₁₂, G'.toBlocks₂₁, hX, mul_eq_one_comm.1 hX⟩
  let B : GL (Fin b ⊕ Fin b) Λ := ⟨M, N, hMN, hNM⟩
  set h₀ : Wall.HermitianForm w k (Fin b ⊕ Fin b) := (Wall.HermitianForm.hyperbolic w k b).comp B.val
    with hh₀
  have hpairing : ∀ x y, h₀.pairing x y = (planes w k (Fin b)).pairing (β x) (β y) := by
    intro x y
    rw [hM, hM]
    rfl
  have hlag : h₀.IsLagrangianBasis := by
    refine ⟨fun x y => ?_, fun x => ?_, X, ?_, ?_⟩
    · rw [hpairing]
      exact hiso _ ((hL _).2 ⟨_, rfl⟩) _ ((hL _).2 ⟨_, rfl⟩)
    · have h := hself (β (Sum.elim x 0)) ((hL _).2 ⟨_, rfl⟩)
      rw [hM] at h
      exact h
    · rw [simpleGL_eq_top]
      trivial
    · change G.toBlocks₁₂ = h₀.gram.toBlocks₁₂
      congr 1
      refine Matrix.ext fun i j => ?_
      change _ = h₀.pairing (Pi.single i 1) (Pi.single j 1)
      rw [hpairing, hGpair, ← Pi.single_star, star_one, single_one_dotProduct,
        mulVec_single_one, col_apply]
  obtain ⟨Q, hQ, hQh, hQx⟩ := hlag.exists_comp_eq_hyperbolic
  have hunit : B * Q ∈ SU w k b := by
    refine ⟨(mem_unitaryGroup_iff_comp _ _).2 ?_, ?_⟩
    · rw [Units.val_mul, ← Wall.HermitianForm.comp_comp, ← hh₀, hQh]
    · change B * Q ∈ simpleGL (Fin b ⊕ Fin b)
      rw [simpleGL_eq_top]
      trivial
  refine ⟨OddLGroup.mk ⟨B * Q, hunit⟩, b, Equiv.refl _, ⟨B * Q, hunit⟩, fun x => ?_, rfl⟩
  have e : x ∘ ((Equiv.refl (Fin b)).sumCongr (Equiv.refl (Fin b))).symm = x := by
    funext i
    rcases i with i | i <;> rfl
  rw [e, hL]
  refine exists_congr fun u => Eq.congr_right ?_
  change β (Sum.elim u 0) = (M * Q.val) *ᵥ Sum.elim u 0
  rw [← mulVec_mulVec, hQx, hM]

theorem exists_isClassOf [Fintype ι] [DecidableEq ι] {a b : ℕ}
    (L : Submodule Λᵐᵒᵖ (ι ⊕ ι → Λ))
    (hiso : ∀ x ∈ L, ∀ y ∈ L, (planes w k ι).pairing x y = 0)
    (hself : ∀ x ∈ L, (planes w k ι).selfInt x = 0)
    (hmax : ∀ y, (∀ x ∈ L, (planes w k ι).pairing x y = 0) → y ∈ L)
    (eL : L ≃ₗ[Λᵐᵒᵖ] (Fin a → Λ))
    (eQ : ((ι ⊕ ι → Λ) ⧸ L) ≃ₗ[Λᵐᵒᵖ] (Fin b → Λ)) :
    ∃ θ, IsClassOf k L θ := by
  set e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  set r : (ι ⊕ ι → Λ) ≃ₗ[Λᵐᵒᵖ] (Fin (Fintype.card ι) ⊕ Fin (Fintype.card ι) → Λ) :=
    LinearEquiv.funCongrLeft Λᵐᵒᵖ Λ (e.sumCongr e)
  set L' := L.map r.toLinearMap with hL'
  have mem : ∀ x, x ∈ L' ↔ r.symm x ∈ L := fun x => Submodule.mem_map_equiv _
  have hr : ∀ x y, (planes w k (Fin (Fintype.card ι))).pairing x y =
      (planes w k ι).pairing (r.symm x) (r.symm y) ∧
      (planes w k (Fin (Fintype.card ι))).selfInt x = (planes w k ι).selfInt (r.symm x) := by
    intro x y
    have hψ : (fromBlocks 0 1 0 0 : Matrix (Fin (Fintype.card ι) ⊕ Fin (Fintype.card ι))
          (Fin (Fintype.card ι) ⊕ Fin (Fintype.card ι)) Λ) =
        (fromBlocks 0 1 0 0 : Matrix (ι ⊕ ι) (ι ⊕ ι) Λ).submatrix (e.sumCongr e)
          (e.sumCongr e) := by
      refine Matrix.ext fun i j => ?_
      rcases i with i | i <;> rcases j with j | j <;>
        simp [submatrix_apply, one_apply, e.injective.eq_iff]
    have h : planes w k (Fin (Fintype.card ι)) =
        (planes w k ι).reindex (e.sumCongr e).symm := by
      rw [planes, planes, hψ, Wall.HermitianForm.ofMatrix_reindex _ (e.sumCongr e).symm]
      rfl
    rw [h]
    exact ⟨rfl, rfl⟩
  have eL' : L' ≃ₗ[Λᵐᵒᵖ] (Fin a → Λ) := (r.submoduleMap L).symm.trans eL
  have eQ' : ((Fin (Fintype.card ι) ⊕ Fin (Fintype.card ι) → Λ) ⧸ L') ≃ₗ[Λᵐᵒᵖ] (Fin b → Λ) :=
    (Submodule.Quotient.equiv L L' r rfl).symm.trans eQ
  obtain ⟨θ, hθ⟩ := exists_isClassOf_of_free (k := k) L'
    (fun x hx y hy => by
      rw [(hr x y).1]
      exact hiso _ ((mem x).1 hx) _ ((mem y).1 hy))
    (fun x hx => by
      rw [(hr x x).2]
      exact hself _ ((mem x).1 hx))
    (fun y hy => (mem y).2 (hmax _ fun x hx => by
      have hx' : r x ∈ L' := Submodule.mem_map_of_mem hx
      have h := hy (r x) hx'
      rwa [(hr _ _).1, r.symm_apply_apply] at h))
    eL' eQ'
  refine ⟨θ, ?_⟩
  have h := hθ.reindex e.symm
  have e' : L'.comap (LinearMap.funLeft Λᵐᵒᵖ Λ (e.symm.sumCongr e.symm).symm) = L := by
    ext x
    rw [Submodule.mem_comap, mem]
    refine Iff.of_eq (congrArg (· ∈ L) ?_)
    funext i
    change x ((e.symm.sumCongr e.symm).symm ((e.sumCongr e).symm i)) = x i
    exact congrArg x ((e.sumCongr e).apply_symm_apply i)
  rwa [e'] at h

end Classes

end Novikov.WallSurgery.Odd
