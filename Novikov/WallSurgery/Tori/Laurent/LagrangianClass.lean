module

public import Novikov.WallSurgery.Odd.Lagrangians
public import Novikov.WallSurgery.Tori.Laurent.Coefficients
public import Novikov.WhiteheadGroup.BassHellerSwan

@[expose] public section

noncomputable section

namespace Novikov.WallSurgery.Tori.EvenResidue

open _root_.Novikov.Wall
open Novikov.WallSurgery.Odd (planes toBlocks₂₁_eq_zero_of_lagrangian oddClass_mul
  oddClass_of_mem_TU oddClass_eq_of_lagrangian simpleGL_eq_top)
open Matrix MulOpposite
open scoped Matrix

variable {d k : ℕ} {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]

local notation "Λ" => LaurentCoeff d

local notation "W" => (1 : FreeAbelian d →* ℤˣ)

theorem planes_pairing (x y : ι ⊕ ι → Λ) :
    (planes W k ι).pairing x y =
      star (x ∘ Sum.inl) ⬝ᵥ (y ∘ Sum.inr) +
        sign k • (star (x ∘ Sum.inr) ⬝ᵥ (y ∘ Sum.inl)) := by
  have h : (fromBlocks 0 1 0 0 : Matrix (ι ⊕ ι) (ι ⊕ ι) Λ) + sign k • (fromBlocks 0 1 0 0)ᴴ =
      fromBlocks 0 1 (sign k • 1) 0 := by
    rw [fromBlocks_conjTranspose, fromBlocks_smul, fromBlocks_add]
    simp
  change star x ⬝ᵥ (fromBlocks 0 1 0 0 + sign k • (fromBlocks 0 1 0 0)ᴴ) *ᵥ y = _
  rw [h, fromBlocks_mulVec, ← Sum.elim_comp_inl_inr (star x), sumElim_dotProduct_sumElim,
    zero_mulVec, zero_mulVec, one_mulVec, smul_mulVec, one_mulVec, zero_add, add_zero,
    dotProduct_smul]
  rfl

theorem planes_selfInt (x : ι ⊕ ι → Λ) :
    (planes W k ι).selfInt x =
      QuadraticQuotient.mk (star (x ∘ Sum.inl) ⬝ᵥ (x ∘ Sum.inr)) := by
  change QuadraticQuotient.mk (star x ⬝ᵥ fromBlocks 0 1 0 0 *ᵥ x) = _
  rw [fromBlocks_mulVec, ← Sum.elim_comp_inl_inr (star x), sumElim_dotProduct_sumElim]
  simp only [zero_mulVec, one_mulVec, zero_add, add_zero, dotProduct_zero]
  rfl

omit [DecidableEq ι] [DecidableEq κ] in
theorem dot_comp_equiv (f : ι ≃ κ) (u v : κ → Λ) : (u ∘ f) ⬝ᵥ (v ∘ f) = u ⬝ᵥ v :=
  Equiv.sum_comp f fun i => u i * v i

theorem pairing_comp_equiv (f : ι ≃ κ) (x y : κ ⊕ κ → Λ) :
    (planes W k κ).pairing x y =
      (planes W k ι).pairing (x ∘ f.sumCongr f) (y ∘ f.sumCongr f) := by
  rw [planes_pairing, planes_pairing]
  exact congrArg₂ (fun a b => a + sign k • b) (dot_comp_equiv f _ _).symm
    (dot_comp_equiv f _ _).symm

theorem selfInt_comp_equiv (f : ι ≃ κ) (x : κ ⊕ κ → Λ) :
    (planes W k κ).selfInt x = (planes W k ι).selfInt (x ∘ f.sumCongr f) := by
  rw [planes_selfInt, planes_selfInt]
  exact congrArg _ (dot_comp_equiv f _ _).symm

theorem matrix_eq_of_mulVec {α β : Type*} [Fintype β] [DecidableEq β] {M N : Matrix α β Λ}
    (h : ∀ z, M *ᵥ z = N *ᵥ z) : M = N := by
  refine Matrix.ext fun i j => ?_
  simpa using congrFun (h (Pi.single j 1)) i

variable (d k ι) in
abbrev PlaneUnitary := (planes W k ι).unitaryGroup

theorem reindex_mulVec (f : ι ≃ κ) (U : GL (ι ⊕ ι) Λ) (z : κ ⊕ κ → Λ) :
    (reindexGL (w := W) (f.sumCongr f) U).val *ᵥ z =
      (U.val *ᵥ (z ∘ f.sumCongr f)) ∘ (f.sumCongr f).symm := by
  have h := reindexGL_mulVec (w := W) (f.sumCongr f) U (z ∘ f.sumCongr f)
  rwa [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at h

def reindexUnitary (f : ι ≃ κ) (U : PlaneUnitary d k ι) : PlaneUnitary d k κ :=
  ⟨reindexGL (w := W) (f.sumCongr f) U.1, by
    have h (z : κ ⊕ κ → Λ) : ((reindexGL (w := W) (f.sumCongr f) U.1).val *ᵥ z) ∘
        f.sumCongr f = U.1.val *ᵥ (z ∘ f.sumCongr f) := by
      rw [reindex_mulVec, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · rw [pairing_comp_equiv f, h, h, pairing_comp_equiv f x y]
      exact U.2.1 _ _
    · rw [selfInt_comp_equiv f, h, selfInt_comp_equiv f x]
      exact U.2.2 _⟩

theorem reindexUnitary_mulVec (f : ι ≃ κ) (U : PlaneUnitary d k ι) (z : κ ⊕ κ → Λ) :
    (reindexUnitary f U).1.val *ᵥ z =
      (U.1.val *ᵥ (z ∘ f.sumCongr f)) ∘ (f.sumCongr f).symm :=
  reindex_mulVec f U.1 z

def suOf {n : ℕ} (e : ι ≃ Fin n) (U : PlaneUnitary d k ι) : SU W k n :=
  ⟨(reindexUnitary e U).1, (reindexUnitary e U).2, by
    rw [SetLike.mem_coe, simpleGL_eq_top]
    trivial⟩

theorem suOf_mul {n : ℕ} (e : ι ≃ Fin n) (U V : PlaneUnitary d k ι) :
    suOf e (U * V) = suOf e U * suOf e V :=
  Subtype.ext (map_mul (reindexGL (w := W) (e.sumCongr e)) U.1 V.1)

def unitaryClass (U : PlaneUnitary d k ι) : OddLGroup W k :=
  OddLGroup.mk (suOf (Fintype.equivFin ι) U)

theorem unitaryClass_mul (U V : PlaneUnitary d k ι) :
    unitaryClass (U * V) = unitaryClass U + unitaryClass V := by
  rw [unitaryClass, suOf_mul, oddClass_mul]
  rfl

theorem unitaryClass_one : unitaryClass (1 : PlaneUnitary d k ι) = 0 := by
  have h := unitaryClass_mul (1 : PlaneUnitary d k ι) 1
  rw [mul_one] at h
  exact left_eq_add.1 h

theorem unitaryClass_inv (U : PlaneUnitary d k ι) : unitaryClass U⁻¹ = -unitaryClass U := by
  have h := unitaryClass_mul U U⁻¹
  rw [mul_inv_cancel, unitaryClass_one] at h
  exact eq_neg_of_add_eq_zero_right h.symm

theorem unitaryClass_eq {n : ℕ} (e : ι ≃ Fin n) (U : PlaneUnitary d k ι) :
    unitaryClass U = OddLGroup.mk (suOf e U) := by
  obtain rfl : n = Fintype.card ι := by
    rw [Fintype.card_congr e, Fintype.card_fin]
  set f := Fintype.equivFin ι with hf
  set σ : Equiv.Perm (Fin (Fintype.card ι)) := f.symm.trans e with hσ
  have h : suOf e U = permSU W k σ.symm * suOf f U * permSU W k σ := by
    refine Subtype.ext (Units.ext (matrix_eq_of_mulVec fun z => ?_))
    change (reindexUnitary e U).1.val *ᵥ z = ((permSU W k σ.symm).1.val *
      (reindexUnitary f U).1.val * (permSU W k σ).1.val) *ᵥ z
    rw [← mulVec_mulVec, ← mulVec_mulVec, Novikov.WallSurgery.Odd.mulVec_permSU,
      Novikov.WallSurgery.Odd.mulVec_permSU, reindexUnitary_mulVec, reindexUnitary_mulVec]
    have h₁ : z ∘ e.sumCongr e = (z ∘ σ.sumCongr σ) ∘ f.sumCongr f := by
      funext i
      rcases i with i | i <;> simp [σ]
    rw [h₁]
    funext i
    have h₂ : (e.sumCongr e).symm i = (f.sumCongr f).symm ((σ.symm.sumCongr σ.symm) i) := by
      rcases i with i | i <;> simp [σ]
    exact congrArg _ h₂
  rw [unitaryClass, h, oddClass_mul, oddClass_mul,
    oddClass_of_mem_TU (permSU_mem_TU σ.symm), oddClass_of_mem_TU (permSU_mem_TU σ),
    zero_add, add_zero]

theorem unitaryClass_reindex (f : ι ≃ κ) (U : PlaneUnitary d k ι) :
    unitaryClass (reindexUnitary f U) = unitaryClass U := by
  have h : suOf (f.symm.trans (Fintype.equivFin ι)) (reindexUnitary f U) =
      suOf (Fintype.equivFin ι) U := by
    refine Subtype.ext (Units.ext (matrix_eq_of_mulVec fun z => ?_))
    change (reindexUnitary (f.symm.trans (Fintype.equivFin ι)) (reindexUnitary f U)).1.val *ᵥ z =
      (reindexUnitary (Fintype.equivFin ι) U).1.val *ᵥ z
    rw [reindexUnitary_mulVec, reindexUnitary_mulVec, reindexUnitary_mulVec]
    have h₁ : (z ∘ (f.symm.trans (Fintype.equivFin ι)).sumCongr
        (f.symm.trans (Fintype.equivFin ι))) ∘ f.sumCongr f =
        z ∘ (Fintype.equivFin ι).sumCongr (Fintype.equivFin ι) := by
      funext i
      rcases i with i | i <;> simp
    rw [h₁]
    funext i
    rcases i with i | i <;> simp
  rw [unitaryClass_eq (f.symm.trans (Fintype.equivFin ι)), h]
  rfl

theorem unitaryClass_eq_of_lagrangian (U V : PlaneUnitary d k ι)
    (h : ∀ x : ι ⊕ ι → Λ, (∃ y : ι → Λ, x = U.1.val *ᵥ Sum.elim y 0) ↔
      ∃ y : ι → Λ, x = V.1.val *ᵥ Sum.elim y 0) : unitaryClass U = unitaryClass V := by
  set e := Fintype.equivFin ι with he
  refine oddClass_eq_of_lagrangian _ _ fun x => ?_
  have key (T : PlaneUnitary d k ι) :
      (∃ y : Fin (Fintype.card ι) → Λ, x = blockMatrix (suOf e T).1 *ᵥ Sum.elim y 0) ↔
        ∃ y : ι → Λ, x ∘ e.sumCongr e = T.1.val *ᵥ Sum.elim y 0 := by
    have h₁ (y : Fin (Fintype.card ι) → Λ) :
        Sum.elim y (0 : Fin (Fintype.card ι) → Λ) ∘ e.sumCongr e = Sum.elim (y ∘ e) 0 := by
      funext i
      rcases i with i | i <;> rfl
    have h₂ (y : Fin (Fintype.card ι) → Λ) :
        (blockMatrix (suOf e T).1 *ᵥ Sum.elim y 0) ∘ e.sumCongr e =
          T.1.val *ᵥ Sum.elim (y ∘ e) 0 := by
      change ((reindexUnitary e T).1.val *ᵥ Sum.elim y 0) ∘ e.sumCongr e = _
      rw [reindexUnitary_mulVec, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id, h₁]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y ∘ e, h₂ y⟩
    · rintro ⟨y, hy⟩
      refine ⟨y ∘ e.symm, (e.sumCongr e).surjective.injective_comp_right ?_⟩
      change x ∘ e.sumCongr e =
        (blockMatrix (suOf e T).1 *ᵥ Sum.elim (y ∘ e.symm) 0) ∘ e.sumCongr e
      rw [hy, h₂, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
  rw [key, key]
  exact h _

def lagF (d : ℕ) (ι : Type*) : Submodule (LaurentCoeff d) (ι ⊕ ι → LaurentCoeff d) :=
  LinearMap.ker (LinearMap.funLeft (LaurentCoeff d) (LaurentCoeff d) Sum.inr)

def lagG (d : ℕ) (ι : Type*) : Submodule (LaurentCoeff d) (ι ⊕ ι → LaurentCoeff d) :=
  LinearMap.ker (LinearMap.funLeft (LaurentCoeff d) (LaurentCoeff d) Sum.inl)

omit [Fintype ι] [DecidableEq ι] in
theorem mem_lagF (x : ι ⊕ ι → Λ) : x ∈ lagF d ι ↔ x ∘ Sum.inr = 0 := Iff.rfl

omit [Fintype ι] [DecidableEq ι] in
theorem mem_lagG (x : ι ⊕ ι → Λ) : x ∈ lagG d ι ↔ x ∘ Sum.inl = 0 := Iff.rfl

omit [Fintype ι] [DecidableEq ι] in
theorem mem_lagF_iff (x : ι ⊕ ι → Λ) : x ∈ lagF d ι ↔ ∃ y : ι → Λ, x = Sum.elim y 0 := by
  rw [mem_lagF]
  refine ⟨fun h => ⟨x ∘ Sum.inl, ?_⟩, fun ⟨y, hy⟩ => by rw [hy, Sum.elim_comp_inr]⟩
  rw [← h, Sum.elim_comp_inl_inr]

theorem unitaryClass_eq_zero_of_preserves (U : PlaneUnitary d k ι)
    (h : ∀ y : ι → Λ, ∃ y' : ι → Λ, U.1.val *ᵥ Sum.elim y 0 = Sum.elim y' 0) :
    unitaryClass U = 0 := by
  rw [← unitaryClass_one (d := d) (k := k) (ι := ι)]
  refine unitaryClass_eq_of_lagrangian U 1 fun x => ?_
  have hone : ∀ y : ι → Λ, ((1 : PlaneUnitary d k ι).1.val) *ᵥ Sum.elim y 0 = Sum.elim y 0 :=
    fun y => one_mulVec _
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨y', hy'⟩ := h y
    exact ⟨y', by rw [hone, hy']⟩
  · rintro ⟨y, rfl⟩
    rw [hone]
    set z := (U⁻¹).1.val *ᵥ Sum.elim y 0 with hz
    have hUz : U.1.val *ᵥ z = Sum.elim y 0 := by
      have hU : U.1.val * (U⁻¹).1.val = 1 := Units.mul_inv U.1
      rw [hz, mulVec_mulVec, hU, one_mulVec]
    have hzF : z ∘ Sum.inr = 0 := by
      refine dotProduct_eq_zero _ fun v => ?_
      rw [dotProduct_comm]
      have h₁ : (planes W k ι).pairing (Sum.elim (star v) 0) z = 0 := by
        rw [← U.2.1, hUz]
        obtain ⟨y', hy'⟩ := h (star v)
        rw [hy', planes_pairing]
        simp
      rw [planes_pairing] at h₁
      simpa using h₁
    refine ⟨z ∘ Sum.inl, ?_⟩
    rw [← hUz]
    exact congrArg (fun t => U.1.val *ᵥ t) (by rw [← hzF, Sum.elim_comp_inl_inr])

def sigmaUnitary (d k : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] : PlaneUnitary d k ι :=
  ⟨⟨fromBlocks 0 1 (sign k • 1) 0, fromBlocks 0 (sign k • 1) 1 0, by
      rw [fromBlocks_multiply]
      simp [← Int.cast_mul, QuadraticQuotient.sign_mul_sign], by
      rw [fromBlocks_multiply]
      simp [← Int.cast_mul, QuadraticQuotient.sign_mul_sign]⟩, by
    have h (z : ι ⊕ ι → LaurentCoeff d) :
        (fromBlocks 0 1 (sign k • 1) 0 : Matrix (ι ⊕ ι) (ι ⊕ ι) (LaurentCoeff d)) *ᵥ z =
          Sum.elim (z ∘ Sum.inr) (sign k • (z ∘ Sum.inl)) := by
      rw [fromBlocks_mulVec, zero_mulVec, zero_mulVec, one_mulVec, smul_mulVec, one_mulVec,
        zero_add, add_zero]
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · change (planes _ k ι).pairing (fromBlocks 0 1 (sign k • 1) 0 *ᵥ x)
        (fromBlocks 0 1 (sign k • 1) 0 *ᵥ y) = _
      rw [h, h, planes_pairing, planes_pairing, Sum.elim_comp_inl, Sum.elim_comp_inr,
        Sum.elim_comp_inr, Sum.elim_comp_inl, star_zsmul, smul_dotProduct, dotProduct_smul,
        smul_smul, QuadraticQuotient.sign_mul_sign, one_smul, add_comm]
    · change (planes _ k ι).selfInt (fromBlocks 0 1 (sign k • 1) 0 *ᵥ x) = _
      rw [h, planes_selfInt, planes_selfInt, Sum.elim_comp_inl, Sum.elim_comp_inr,
        dotProduct_smul]
      refine (QuotientAddGroup.eq_iff_sub_mem).2
        ⟨-(star (x ∘ Sum.inl) ⬝ᵥ (x ∘ Sum.inr)), ?_⟩
      have hs : star (star (x ∘ Sum.inl) ⬝ᵥ (x ∘ Sum.inr)) =
          star (x ∘ Sum.inr) ⬝ᵥ (x ∘ Sum.inl) := by
        rw [star_dotProduct, star_star]
      change -(star (x ∘ Sum.inl) ⬝ᵥ (x ∘ Sum.inr)) -
        sign k • star (-(star (x ∘ Sum.inl) ⬝ᵥ (x ∘ Sum.inr))) = _
      rw [star_neg, hs, smul_neg, sub_neg_eq_add, neg_add_eq_sub]⟩

theorem sigmaUnitary_mulVec (z : ι ⊕ ι → Λ) :
    (sigmaUnitary d k ι).1.val *ᵥ z = Sum.elim (z ∘ Sum.inr) (sign k • (z ∘ Sum.inl)) := by
  change fromBlocks 0 1 (sign k • 1) 0 *ᵥ z = _
  rw [fromBlocks_mulVec, zero_mulVec, zero_mulVec, one_mulVec, smul_mulVec, one_mulVec,
    zero_add, add_zero]

theorem unitaryClass_sigma : unitaryClass (sigmaUnitary d k ι) = 0 := by
  set e := Fintype.equivFin ι with he
  have h : suOf e (sigmaUnitary d k ι) = sigmaSU W k (Fintype.card ι) := by
    refine Subtype.ext (Units.ext (matrix_eq_of_mulVec fun z => ?_))
    change (reindexUnitary e (sigmaUnitary d k ι)).1.val *ᵥ z =
      fromBlocks 0 1 (sign k • 1) 0 *ᵥ z
    rw [reindexUnitary_mulVec, sigmaUnitary_mulVec, fromBlocks_mulVec, zero_mulVec, zero_mulVec,
      one_mulVec, smul_mulVec, one_mulVec, zero_add, add_zero]
    funext i
    rcases i with i | i <;> simp
  rw [unitaryClass, ← he, h, OddLGroup.mk]
  rw [(QuotientGroup.eq_one_iff _).2 (of_sigmaSU_mem_RU (w := W) (k := k) (Fintype.card ι)),
    ofMul_one]
  rfl

def leftPlane (ι κ : Type*) : ι ⊕ ι → (ι ⊕ κ) ⊕ (ι ⊕ κ) := Sum.map Sum.inl Sum.inl

def rightPlane (ι κ : Type*) : κ ⊕ κ → (ι ⊕ κ) ⊕ (ι ⊕ κ) := Sum.map Sum.inr Sum.inr

def sumVec {α : Type*} (a : ι ⊕ ι → α) (b : κ ⊕ κ → α) : (ι ⊕ κ) ⊕ (ι ⊕ κ) → α :=
  Sum.elim (Sum.elim (a ∘ Sum.inl) (b ∘ Sum.inl)) (Sum.elim (a ∘ Sum.inr) (b ∘ Sum.inr))

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem sumVec_left {α : Type*} (a : ι ⊕ ι → α) (b : κ ⊕ κ → α) :
    sumVec a b ∘ leftPlane ι κ = a := by
  funext i
  rcases i with i | i <;> rfl

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem sumVec_right {α : Type*} (a : ι ⊕ ι → α) (b : κ ⊕ κ → α) :
    sumVec a b ∘ rightPlane ι κ = b := by
  funext i
  rcases i with i | i <;> rfl

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem sumVec_eta {α : Type*} (x : (ι ⊕ κ) ⊕ (ι ⊕ κ) → α) :
    sumVec (x ∘ leftPlane ι κ) (x ∘ rightPlane ι κ) = x := by
  funext i
  rcases i with (i | i) | (i | i) <;> rfl

theorem pairing_sum (x y : (ι ⊕ κ) ⊕ (ι ⊕ κ) → Λ) :
    (planes W k (ι ⊕ κ)).pairing x y =
      (planes W k ι).pairing (x ∘ leftPlane ι κ) (y ∘ leftPlane ι κ) +
        (planes W k κ).pairing (x ∘ rightPlane ι κ) (y ∘ rightPlane ι κ) := by
  rw [planes_pairing, planes_pairing, planes_pairing]
  have h (u v : (ι ⊕ κ) → Λ) :
      u ⬝ᵥ v = (u ∘ Sum.inl) ⬝ᵥ (v ∘ Sum.inl) + (u ∘ Sum.inr) ⬝ᵥ (v ∘ Sum.inr) :=
    Fintype.sum_sum_type _
  rw [h (star (x ∘ Sum.inl)), h (star (x ∘ Sum.inr)), smul_add]
  exact add_add_add_comm _ _ _ _

theorem selfInt_sum (x : (ι ⊕ κ) ⊕ (ι ⊕ κ) → Λ) :
    (planes W k (ι ⊕ κ)).selfInt x =
      (planes W k ι).selfInt (x ∘ leftPlane ι κ) +
        (planes W k κ).selfInt (x ∘ rightPlane ι κ) := by
  rw [planes_selfInt, planes_selfInt, planes_selfInt, ← map_add]
  exact congrArg _ (Fintype.sum_sum_type _)

def planeSum (U : PlaneUnitary d k ι) (V : PlaneUnitary d k κ) : PlaneUnitary d k (ι ⊕ κ) :=
  ⟨reindexGL (w := W) (Equiv.sumSumSumComm ι ι κ κ) (blockGL U.1 V.1), by
    have h (z : (ι ⊕ κ) ⊕ (ι ⊕ κ) → Λ) :
        (reindexGL (w := W) (Equiv.sumSumSumComm ι ι κ κ) (blockGL U.1 V.1)).val *ᵥ z =
          sumVec (U.1.val *ᵥ (z ∘ leftPlane ι κ)) (V.1.val *ᵥ (z ∘ rightPlane ι κ)) := by
      have h := reindexGL_mulVec (w := W) (Equiv.sumSumSumComm ι ι κ κ) (blockGL U.1 V.1)
        (z ∘ Equiv.sumSumSumComm ι ι κ κ)
      rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id, blockGL_mulVec] at h
      rw [h]
      have h₁ : (z ∘ Equiv.sumSumSumComm ι ι κ κ) ∘ Sum.inl = z ∘ leftPlane ι κ := by
        funext i
        rcases i with i | i <;> rfl
      have h₂ : (z ∘ Equiv.sumSumSumComm ι ι κ κ) ∘ Sum.inr = z ∘ rightPlane ι κ := by
        funext i
        rcases i with i | i <;> rfl
      rw [h₁, h₂]
      funext i
      rcases i with (i | i) | (i | i) <;> rfl
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · rw [h, h, pairing_sum, pairing_sum x y, sumVec_left, sumVec_left, sumVec_right,
        sumVec_right, U.2.1, V.2.1]
    · rw [h, selfInt_sum, selfInt_sum x, sumVec_left, sumVec_right, U.2.2, V.2.2]⟩

theorem planeSum_mulVec (U : PlaneUnitary d k ι) (V : PlaneUnitary d k κ)
    (z : (ι ⊕ κ) ⊕ (ι ⊕ κ) → Λ) :
    (planeSum U V).1.val *ᵥ z =
      sumVec (U.1.val *ᵥ (z ∘ leftPlane ι κ)) (V.1.val *ᵥ (z ∘ rightPlane ι κ)) := by
  have h := reindexGL_mulVec (w := W) (Equiv.sumSumSumComm ι ι κ κ) (blockGL U.1 V.1)
    (z ∘ Equiv.sumSumSumComm ι ι κ κ)
  rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id, blockGL_mulVec] at h
  change (reindexGL (w := W) (Equiv.sumSumSumComm ι ι κ κ) (blockGL U.1 V.1)).val *ᵥ z = _
  rw [h]
  have h₁ : (z ∘ Equiv.sumSumSumComm ι ι κ κ) ∘ Sum.inl = z ∘ leftPlane ι κ := by
    funext i
    rcases i with i | i <;> rfl
  have h₂ : (z ∘ Equiv.sumSumSumComm ι ι κ κ) ∘ Sum.inr = z ∘ rightPlane ι κ := by
    funext i
    rcases i with i | i <;> rfl
  rw [h₁, h₂]
  funext i
  rcases i with (i | i) | (i | i) <;> rfl

theorem unitaryClass_planeSum_one (U : PlaneUnitary d k ι) :
    unitaryClass (planeSum U (1 : PlaneUnitary d k κ)) = unitaryClass U := by
  set e := Fintype.equivFin ι with he
  set f := Fintype.equivFin κ with hf
  set g : ι ⊕ κ ≃ Fin (Fintype.card ι + Fintype.card κ) :=
    (e.sumCongr f).trans finSumFinEquiv with hg
  have h : suOf g (planeSum U (1 : PlaneUnitary d k κ)) =
      sumSU (suOf e U) (1 : SU W k (Fintype.card κ)) := by
    have hv := val_sumSU (suOf e U) (1 : SU W k (Fintype.card κ))
    refine Subtype.ext (Units.ext ?_)
    have h₂ : (suOf g (planeSum U (1 : PlaneUnitary d k κ))).1.val.submatrix
        (sumIndex _ _) (sumIndex _ _) =
        (sumSU (suOf e U) (1 : SU W k (Fintype.card κ))).1.val.submatrix
          (sumIndex _ _) (sumIndex _ _) := by
      rw [hv]
      refine matrix_eq_of_mulVec fun z => ?_
      rw [submatrix_mulVec_equiv]
      change ((reindexUnitary g (planeSum U 1)).1.val *ᵥ (z ∘ (sumIndex _ _).symm)) ∘
        sumIndex _ _ = _
      rw [reindexUnitary_mulVec, planeSum_mulVec]
      have h1 : ((1 : PlaneUnitary d k κ).1.val) = 1 := rfl
      rw [h1, one_mulVec, blockSum, fromBlocks_mulVec]
      have h3 : (suOf e U).1.val = (reindexUnitary e U).1.val := rfl
      have h4 : (1 : SU W k (Fintype.card κ)).1.val = 1 := rfl
      have h5 : (reindexUnitary e U).1.val.toBlocks₁₁ = U.1.val.toBlocks₁₁.submatrix e.symm e.symm ∧
          (reindexUnitary e U).1.val.toBlocks₁₂ = U.1.val.toBlocks₁₂.submatrix e.symm e.symm ∧
          (reindexUnitary e U).1.val.toBlocks₂₁ = U.1.val.toBlocks₂₁.submatrix e.symm e.symm ∧
          (reindexUnitary e U).1.val.toBlocks₂₂ = U.1.val.toBlocks₂₂.submatrix e.symm e.symm := by
        have hr : (reindexUnitary e U).1.val =
            U.1.val.submatrix (e.sumCongr e).symm (e.sumCongr e).symm :=
          val_reindexGL (e.sumCongr e) U.1
        rw [hr]
        exact ⟨rfl, rfl, rfl, rfl⟩
      have hU : U.1.val = fromBlocks U.1.val.toBlocks₁₁ U.1.val.toBlocks₁₂ U.1.val.toBlocks₂₁
          U.1.val.toBlocks₂₂ := (fromBlocks_toBlocks _).symm
      have one₁ : (1 : Matrix (Fin (Fintype.card κ) ⊕ Fin (Fintype.card κ))
          (Fin (Fintype.card κ) ⊕ Fin (Fintype.card κ)) Λ).toBlocks₁₁ = 1 := by
        rw [← fromBlocks_one, toBlocks_fromBlocks₁₁]
      have one₁₂ : (1 : Matrix (Fin (Fintype.card κ) ⊕ Fin (Fintype.card κ))
          (Fin (Fintype.card κ) ⊕ Fin (Fintype.card κ)) Λ).toBlocks₁₂ = 0 := by
        rw [← fromBlocks_one, toBlocks_fromBlocks₁₂]
      have one₂₁ : (1 : Matrix (Fin (Fintype.card κ) ⊕ Fin (Fintype.card κ))
          (Fin (Fintype.card κ) ⊕ Fin (Fintype.card κ)) Λ).toBlocks₂₁ = 0 := by
        rw [← fromBlocks_one, toBlocks_fromBlocks₂₁]
      have one₂ : (1 : Matrix (Fin (Fintype.card κ) ⊕ Fin (Fintype.card κ))
          (Fin (Fintype.card κ) ⊕ Fin (Fintype.card κ)) Λ).toBlocks₂₂ = 1 := by
        rw [← fromBlocks_one, toBlocks_fromBlocks₂₂]
      rw [h3, h4, h5.1, h5.2.1, h5.2.2.1, h5.2.2.2, one₁, one₁₂, one₂₁, one₂]
      conv_lhs => rw [hU]
      simp only [fromBlocks_mulVec, zero_mulVec, one_mulVec, zero_add, add_zero,
        submatrix_mulVec_equiv, Equiv.symm_symm]
      funext i
      rcases i with (i | i) | (i | i)
      all_goals
        simp [sumVec, leftPlane, rightPlane, sumIndex, g, Function.comp_def]
    refine Matrix.ext fun a b => ?_
    have := congrFun (congrFun h₂ ((sumIndex _ _).symm a)) ((sumIndex _ _).symm b)
    simpa using this
  rw [unitaryClass_eq g, h]
  unfold sumSU
  rw [map_one, mul_one]
  change OddLGroup.mk _ = OddLGroup.mk (suOf e U)
  unfold OddLGroup.mk
  rw [show StableSU.of W k (Fintype.card ι + Fintype.card κ)
      (embSU W k (leftPlanes (Fintype.card ι) (Fintype.card κ)) (suOf e U)) =
      StableSU.of W k (Fintype.card ι) (suOf e U) from
    StableSU.of_embSU_castLE (Nat.le_add_right _ _) _]

theorem unitaryClass_planeSum (U : PlaneUnitary d k ι) (V : PlaneUnitary d k κ) :
    unitaryClass (planeSum U V) = unitaryClass U + unitaryClass V := by
  have h : planeSum U V = planeSum U 1 * planeSum 1 V := by
    refine Subtype.ext (Units.ext (matrix_eq_of_mulVec fun z => ?_))
    change (planeSum U V).1.val *ᵥ z = ((planeSum U 1).1.val * (planeSum 1 V).1.val) *ᵥ z
    have h1 : ((1 : PlaneUnitary d k κ).1.val) = 1 := rfl
    have h2 : ((1 : PlaneUnitary d k ι).1.val) = 1 := rfl
    rw [← mulVec_mulVec, planeSum_mulVec, planeSum_mulVec, planeSum_mulVec, sumVec_left,
      sumVec_right, h1, h2, one_mulVec, one_mulVec]
  have h' : planeSum (1 : PlaneUnitary d k ι) V =
      reindexUnitary (Equiv.sumComm κ ι) (planeSum V 1) := by
    refine Subtype.ext (Units.ext (matrix_eq_of_mulVec fun z => ?_))
    have h2 : ((1 : PlaneUnitary d k ι).1.val) = 1 := rfl
    rw [planeSum_mulVec, reindexUnitary_mulVec, planeSum_mulVec, h2, one_mulVec, one_mulVec]
    have h3 : (z ∘ (Equiv.sumComm κ ι).sumCongr (Equiv.sumComm κ ι)) ∘ leftPlane κ ι =
        z ∘ rightPlane ι κ := by
      funext i
      rcases i with i | i <;> rfl
    have h4 : (z ∘ (Equiv.sumComm κ ι).sumCongr (Equiv.sumComm κ ι)) ∘ rightPlane κ ι =
        z ∘ leftPlane ι κ := by
      funext i
      rcases i with i | i <;> rfl
    rw [h3, h4]
    funext i
    rcases i with (i | i) | (i | i) <;> rfl
  rw [h, unitaryClass_mul, unitaryClass_planeSum_one, h', unitaryClass_reindex,
    unitaryClass_planeSum_one]

end Novikov.WallSurgery.Tori.EvenResidue
