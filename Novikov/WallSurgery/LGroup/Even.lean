module

public import Novikov.WallSurgery.LGroup.Simple
public import Novikov.WallSurgery.LGroup.Unitary
public import Mathlib.Data.Matrix.ColumnRowPartitioned

@[expose] public section

noncomputable section

namespace Novikov.Wall

open Matrix MulOpposite
open scoped Matrix

variable {π : Type*} [Group π] {w : π →* ℤˣ} {k : ℕ}

local notation "Λ" => OrientedGroupRing w

def hyperbolicGL {ι : Type*} [Fintype ι] [DecidableEq ι] (C : GL ι Λ) : GL (ι ⊕ ι) Λ :=
  blockGL C (star C)⁻¹

theorem hyperbolicGL_mem_simpleGL {ι : Type*} [Fintype ι] [DecidableEq ι] {C : GL ι Λ}
    (hC : C ∈ simpleGL ι) : hyperbolicGL C ∈ simpleGL (ι ⊕ ι) :=
  blockGL_mem_simpleGL hC (inv_mem (star_mem_simpleGL hC))

namespace HermitianForm

variable {ι κ μ : Type*}

theorem ext' {a b : HermitianForm w k ι} (hp : ∀ x y, a.pairing x y = b.pairing x y)
    (hs : ∀ x, a.selfInt x = b.selfInt x) : a = b := by
  obtain ⟨p, s, _, _, _, _, _, _⟩ := a
  obtain ⟨p', s', _, _, _, _, _, _⟩ := b
  obtain rfl : p = p' := funext fun x => funext (hp x)
  obtain rfl : s = s' := funext hs
  rfl

def comp [Fintype κ] [Fintype ι] (a : HermitianForm w k ι) (P : Matrix ι κ Λ) :
    HermitianForm w k κ where
  pairing x y := a.pairing (P *ᵥ x) (P *ᵥ y)
  selfInt x := a.selfInt (P *ᵥ x)
  pairing_add_right x y z := by rw [mulVec_add, a.pairing_add_right]
  pairing_smul_right x y c := by rw [mulVec_smul, a.pairing_smul_right]
  pairing_swap x y := a.pairing_swap _ _
  pairing_self x := a.pairing_self _
  selfInt_add x y := by rw [mulVec_add, a.selfInt_add]
  selfInt_smul x c := by rw [mulVec_smul, a.selfInt_smul]

theorem comp_comp [Fintype κ] [Fintype ι] [Fintype μ] (a : HermitianForm w k ι)
    (P : Matrix ι κ Λ) (Q : Matrix κ μ Λ) : (a.comp P).comp Q = a.comp (P * Q) :=
  ext' (fun x y => by
      change a.pairing (P *ᵥ (Q *ᵥ x)) (P *ᵥ (Q *ᵥ y)) = a.pairing ((P * Q) *ᵥ x) ((P * Q) *ᵥ y)
      rw [mulVec_mulVec, mulVec_mulVec])
    fun x => by
      change a.selfInt (P *ᵥ (Q *ᵥ x)) = a.selfInt ((P * Q) *ᵥ x)
      rw [mulVec_mulVec]

theorem comp_one [Fintype ι] [DecidableEq ι] (a : HermitianForm w k ι) : a.comp 1 = a :=
  ext' (fun x y => by
      change a.pairing (1 *ᵥ x) (1 *ᵥ y) = _
      rw [one_mulVec, one_mulVec])
    fun x => by
      change a.selfInt (1 *ᵥ x) = _
      rw [one_mulVec]

theorem ofMatrix_comp [Fintype ι] [Fintype κ] (ψ : Matrix ι ι Λ) (P : Matrix ι κ Λ) :
    (ofMatrix (w := w) k ψ).comp P = ofMatrix k (Pᴴ * ψ * P) :=
  ext' (fun x y => ofMatrix_pairing_mulVec ψ P x y) fun x => ofMatrix_selfInt_mulVec ψ P x

section Representation

variable [Fintype ι] [DecidableEq ι] (a : HermitianForm w k ι)

def pairingHom (x : ι → Λ) : (ι → Λ) →+ Λ :=
  AddMonoidHom.mk' (a.pairing x) (a.pairing_add_right x)

theorem eq_sum_single (x : ι → Λ) : x = ∑ i, op (x i) • (Pi.single i 1 : ι → Λ) := by
  refine funext fun j => ?_
  rw [Finset.sum_apply, Finset.sum_eq_single j (fun i _ hij => ?_) (by simp)]
  · simp
  · simp [Pi.single_eq_of_ne hij.symm]

theorem pairing_right_sum (x y : ι → Λ) :
    a.pairing x y = ∑ j, a.pairing x (Pi.single j 1) * y j := by
  conv_lhs => rw [eq_sum_single y]
  change a.pairingHom x (∑ i, op (y i) • (Pi.single i 1 : ι → Λ)) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => a.pairing_smul_right _ _ _

theorem pairing_eq_dotProduct (x y : ι → Λ) : a.pairing x y = star x ⬝ᵥ a.gram *ᵥ y := by
  have h (j : ι) : a.pairing x (Pi.single j 1) = ∑ i, star (x i) * a.gram i j := by
    rw [a.pairing_swap, a.pairing_right_sum, star_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [star_mul, ← mul_smul_comm, ← a.pairing_swap]
    rfl
  rw [a.pairing_right_sum, dotProduct_mulVec]
  exact Finset.sum_congr rfl fun j _ => by
    rw [h]
    rfl

theorem exists_ofMatrix : ∃ ψ : Matrix ι ι Λ, a = ofMatrix k ψ := by
  have hlift (i : ι) : ∃ ν : Λ, QuadraticQuotient.mk ν = a.selfInt (Pi.single i 1) :=
    QuotientAddGroup.mk_surjective _
  choose ν hν using hlift
  let e := Fintype.equivFin ι
  set ψ : Matrix ι ι Λ :=
    Matrix.of fun i j => if i = j then ν i else if e i < e j then a.gram i j else 0 with hψ
  have hgram : ψ + sign k • ψᴴ = a.gram := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.add_apply, Matrix.smul_apply, conjTranspose_apply]
    rcases eq_or_ne i j with rfl | hne
    · have h : a.gram i i = ν i + sign k • star (ν i) := by
        change a.pairing _ _ = _
        rw [a.pairing_self, ← hν]
        rfl
      simp only [hψ, Matrix.of_apply, ite_true]
      exact h.symm
    rcases lt_or_gt_of_ne (e.injective.ne hne) with hlt | hlt
    · simp [hψ, hne, hne.symm, hlt, hlt.not_gt]
    · simp only [hψ, Matrix.of_apply, ite_eq_right hne, ite_eq_right hne.symm,
        ite_eq_right hlt.not_gt, ite_eq_left hlt, zero_add]
      exact (a.pairing_swap _ _).symm
  have hpair (x y : ι → Λ) : a.pairing x y = (ofMatrix (w := w) k ψ).pairing x y := by
    change _ = star x ⬝ᵥ (ψ + sign k • ψᴴ) *ᵥ y
    rw [hgram, a.pairing_eq_dotProduct]
  refine ⟨ψ, ext' hpair fun x => ?_⟩
  have hadd (x y : ι → Λ) : a.selfInt (x + y) - (ofMatrix (w := w) k ψ).selfInt (x + y) =
      (a.selfInt x - (ofMatrix (w := w) k ψ).selfInt x) +
        (a.selfInt y - (ofMatrix (w := w) k ψ).selfInt y) := by
    rw [a.selfInt_add, (ofMatrix (w := w) k ψ).selfInt_add, hpair]
    abel
  let δ := AddMonoidHom.mk' (fun x => a.selfInt x - (ofMatrix (w := w) k ψ).selfInt x) hadd
  have hbase (i : ι) : δ (Pi.single i 1) = 0 := by
    refine sub_eq_zero.2 ((hν i).symm.trans (congrArg QuadraticQuotient.mk ?_))
    rw [mulVec_single_one, ← Pi.single_star, star_one, single_one_dotProduct, col_apply]
    simp [hψ]
  refine sub_eq_zero.1 (show δ x = 0 from ?_)
  rw [eq_sum_single x, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  change a.selfInt (op (x i) • _) - (ofMatrix (w := w) k ψ).selfInt (op (x i) • _) = 0
  rw [a.selfInt_smul, (ofMatrix (w := w) k ψ).selfInt_smul, ← map_sub]
  exact (congrArg _ (hbase i)).trans (map_zero _)

end Representation

theorem IsIsometric.refl [Fintype ι] [DecidableEq ι] (a : HermitianForm w k ι) :
    a.IsIsometric a := by
  refine ⟨Equiv.refl ι, 1, one_mem _, fun x y => ?_, fun x => ?_⟩
  · rw [Units.val_one, one_mulVec, one_mulVec]
    rfl
  · rw [Units.val_one, one_mulVec]
    rfl

theorem IsIsometric.symm [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {a : HermitianForm w k ι} {b : HermitianForm w k κ} (h : a.IsIsometric b) :
    b.IsIsometric a := by
  obtain ⟨e, P, hP, hp, hs⟩ := h
  have key (x : κ → Λ) : P.val *ᵥ
      (((reindexGL e.symm P⁻¹).val *ᵥ (x ∘ e)) ∘ e.symm) = x := by
    have h := reindexGL_mulVec (w := w) e.symm P⁻¹ x
    rw [Equiv.symm_symm] at h
    rw [h, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id, mulVec_mulVec,
      Units.mul_inv, one_mulVec]
  refine ⟨e.symm, reindexGL e.symm P⁻¹, reindexGL_mem_simpleGL _ (inv_mem hP), fun x y => ?_,
    fun x => ?_⟩
  · rw [Equiv.symm_symm, ← hp, key, key]
  · rw [Equiv.symm_symm, ← hs, key]

theorem IsIsometric.trans [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ]
    [DecidableEq μ] {a : HermitianForm w k ι} {b : HermitianForm w k κ}
    {c : HermitianForm w k μ} (h : a.IsIsometric b) (h' : b.IsIsometric c) : a.IsIsometric c := by
  obtain ⟨e, P, hP, hp, hs⟩ := h
  obtain ⟨e', P', hP', hp', hs'⟩ := h'
  have key (x : ι → Λ) : ((P' * reindexGL e' P : GL μ Λ) : Matrix μ μ Λ) *ᵥ
      (x ∘ (e.trans e').symm) =
      (P' : Matrix μ μ Λ) *ᵥ (((P : Matrix κ κ Λ) *ᵥ (x ∘ e.symm)) ∘ e'.symm) := by
    rw [Units.val_mul, ← mulVec_mulVec, ← reindexGL_mulVec]
    rfl
  refine ⟨e.trans e', P' * reindexGL e' P, mul_mem hP' (reindexGL_mem_simpleGL _ hP),
    fun x y => ?_, fun x => ?_⟩
  · rw [key, key, hp', hp]
  · rw [key, hs', hs]

theorem isIsometric_comp [Fintype ι] [DecidableEq ι] (a : HermitianForm w k ι) {P : GL ι Λ}
    (hP : P ∈ simpleGL ι) : (a.comp (P : Matrix ι ι Λ)).IsIsometric a :=
  ⟨Equiv.refl ι, P, hP, fun _ _ => rfl, fun _ => rfl⟩

theorem isIsometric_reindex [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (a : HermitianForm w k ι) (e : ι ≃ κ) : a.IsIsometric (a.reindex e) := by
  refine ⟨e, 1, one_mem _, fun x y => ?_, fun x => ?_⟩
  · rw [Units.val_one, one_mulVec, one_mulVec]
    change a.pairing ((x ∘ e.symm) ∘ e) ((y ∘ e.symm) ∘ e) = _
    simp only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
  · rw [Units.val_one, one_mulVec]
    change a.selfInt ((x ∘ e.symm) ∘ e) = _
    simp only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]

theorem IsIsometric.sum {ι' κ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ι'] [DecidableEq ι'] [Fintype κ'] [DecidableEq κ'] {a : HermitianForm w k ι}
    {a' : HermitianForm w k ι'} {b : HermitianForm w k κ} {b' : HermitianForm w k κ'}
    (h : a.IsIsometric a') (h' : b.IsIsometric b') : (a.sum b).IsIsometric (a'.sum b') := by
  obtain ⟨e, P, hP, hp, hs⟩ := h
  obtain ⟨e', P', hP', hp', hs'⟩ := h'
  have left (x : ι ⊕ κ → Λ) : ((blockGL P P' : GL (ι' ⊕ κ') Λ) :
      Matrix (ι' ⊕ κ') (ι' ⊕ κ') Λ) *ᵥ (x ∘ (e.sumCongr e').symm) =
      Sum.elim ((P : Matrix ι' ι' Λ) *ᵥ ((x ∘ Sum.inl) ∘ e.symm))
        ((P' : Matrix κ' κ' Λ) *ᵥ ((x ∘ Sum.inr) ∘ e'.symm)) := by
    rw [blockGL_mulVec]
    rfl
  refine ⟨e.sumCongr e', blockGL P P', blockGL_mem_simpleGL hP hP', fun x y => ?_, fun x => ?_⟩
  · rw [left, left]
    change a'.pairing _ _ + b'.pairing _ _ = a.pairing _ _ + b.pairing _ _
    rw [Sum.elim_comp_inl, Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_comp_inr, hp, hp']
  · rw [left]
    change a'.selfInt _ + b'.selfInt _ = a.selfInt _ + b.selfInt _
    rw [Sum.elim_comp_inl, Sum.elim_comp_inr, hs, hs']

theorem isIsometric_sum_comm [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (a : HermitianForm w k ι) (b : HermitianForm w k κ) : (a.sum b).IsIsometric (b.sum a) := by
  have h : b.sum a = (a.sum b).reindex (Equiv.sumComm ι κ) :=
    ext' (fun x y => add_comm _ _) fun x => add_comm _ _
  exact h ▸ isIsometric_reindex _ _

theorem isIsometric_sum_assoc [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ]
    [DecidableEq μ] (a : HermitianForm w k ι) (b : HermitianForm w k κ)
    (c : HermitianForm w k μ) : ((a.sum b).sum c).IsIsometric (a.sum (b.sum c)) := by
  have h : a.sum (b.sum c) = ((a.sum b).sum c).reindex (Equiv.sumAssoc ι κ μ) :=
    ext' (fun x y => (add_assoc _ _ _).symm) fun x => (add_assoc _ _ _).symm
  exact h ▸ isIsometric_reindex _ _

theorem pairing_zero_left (a : HermitianForm w k ι) (y : ι → Λ) : a.pairing 0 y = 0 := by
  have h : a.pairing y 0 = 0 := by
    have := a.pairing_add_right y 0 0
    rwa [add_zero, left_eq_add] at this
  rw [a.pairing_swap, h, star_zero, smul_zero]

theorem pairing_zero_right (a : HermitianForm w k ι) (x : ι → Λ) : a.pairing x 0 = 0 := by
  rw [a.pairing_swap, pairing_zero_left, star_zero, smul_zero]

theorem selfInt_zero (a : HermitianForm w k ι) : a.selfInt 0 = 0 := by
  have h := a.selfInt_add 0 0
  rw [add_zero, pairing_zero_left, map_zero, add_zero, left_eq_add] at h
  exact h

theorem isIsometric_sum_of_isEmpty [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [IsEmpty κ] (a : HermitianForm w k ι) (b : HermitianForm w k κ) :
    a.IsIsometric (a.sum b) := by
  have h : a.sum b = a.reindex (Equiv.sumEmpty ι κ).symm := by
    refine ext' (fun x y => ?_) fun x => ?_
    · change a.pairing _ _ + b.pairing (x ∘ Sum.inr) _ = a.pairing _ _
      rw [show x ∘ Sum.inr = 0 from Subsingleton.elim _ _, pairing_zero_left, add_zero]
      rfl
    · change a.selfInt _ + b.selfInt (x ∘ Sum.inr) = a.selfInt _
      rw [show x ∘ Sum.inr = 0 from Subsingleton.elim _ _, selfInt_zero, add_zero]
      rfl
  exact h ▸ isIsometric_reindex _ _

theorem ofMatrix_sum [Fintype ι] [Fintype κ] (ψ : Matrix ι ι Λ) (φ : Matrix κ κ Λ) :
    (ofMatrix (w := w) k ψ).sum (ofMatrix k φ) = ofMatrix k (fromBlocks ψ 0 0 φ) := by
  have h (x y : ι ⊕ κ → Λ) (M : Matrix ι ι Λ) (N : Matrix κ κ Λ) :
      star x ⬝ᵥ fromBlocks M 0 0 N *ᵥ y =
        star (x ∘ Sum.inl) ⬝ᵥ M *ᵥ (y ∘ Sum.inl) +
          star (x ∘ Sum.inr) ⬝ᵥ N *ᵥ (y ∘ Sum.inr) := by
    rw [fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add]
    conv_lhs => rw [← Sum.elim_comp_inl_inr (star x)]
    rw [sumElim_dotProduct_sumElim]
    rfl
  refine ext' (fun x y => ?_) fun x => ?_
  · change _ + _ = star x ⬝ᵥ (fromBlocks ψ 0 0 φ + sign k • (fromBlocks ψ 0 0 φ)ᴴ) *ᵥ y
    simp only [fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_smul, smul_zero,
      fromBlocks_add, add_zero]
    rw [h]
    rfl
  · change QuadraticQuotient.mk _ + QuadraticQuotient.mk _ = QuadraticQuotient.mk _
    rw [← map_add, h]

theorem ofMatrix_reindex [Fintype ι] [Fintype κ] (ψ : Matrix ι ι Λ) (e : ι ≃ κ) :
    (ofMatrix (w := w) k ψ).reindex e = ofMatrix k (ψ.submatrix e.symm e.symm) := by
  have h (x y : κ → Λ) (M : Matrix ι ι Λ) :
      star (x ∘ e) ⬝ᵥ M *ᵥ (y ∘ e) = star x ⬝ᵥ M.submatrix e.symm e.symm *ᵥ y := by
    rw [submatrix_mulVec_equiv, Equiv.symm_symm, dotProduct_comp_equiv_symm]
    rfl
  refine ext' (fun x y => ?_) fun x => ?_
  · exact h x y _
  · exact congrArg QuadraticQuotient.mk (h x x ψ)

theorem isIsometric_hyperbolic_sum (r s : ℕ) :
    ((hyperbolic w k r).sum (hyperbolic w k s)).IsIsometric (hyperbolic w k (r + s)) := by
  set e : (Fin r ⊕ Fin r) ⊕ (Fin s ⊕ Fin s) ≃ Fin (r + s) ⊕ Fin (r + s) :=
    (Equiv.sumSumSumComm _ _ _ _).trans (finSumFinEquiv.sumCongr finSumFinEquiv)
  have h : hyperbolic w k (r + s) = ((hyperbolic w k r).sum (hyperbolic w k s)).reindex e := by
    rw [hyperbolic, hyperbolic, hyperbolic, ofMatrix_sum, ofMatrix_reindex]
    refine congrArg _ (Matrix.ext fun a b => ?_)
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    rw [submatrix_apply, e.symm_apply_apply, e.symm_apply_apply]
    rcases a with (a | a) | (a | a) <;> rcases b with (b | b) | (b | b) <;>
      simp [e, one_apply, Fin.ext_iff] <;> omega
  exact h ▸ isIsometric_reindex _ _

theorem neg_sum (a : HermitianForm w k ι) (b : HermitianForm w k κ) :
    (a.sum b).neg = a.neg.sum b.neg :=
  ext' (fun _ _ => neg_add _ _) fun _ => neg_add _ _

theorem IsIsometric.neg [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {a : HermitianForm w k ι} {b : HermitianForm w k κ} (h : a.IsIsometric b) :
    a.neg.IsIsometric b.neg := by
  obtain ⟨e, P, hP, hp, hs⟩ := h
  exact ⟨e, P, hP, fun x y => congrArg Neg.neg (hp x y), fun x => congrArg Neg.neg (hs x)⟩

theorem isIsometric_neg_hyperbolic (r : ℕ) :
    (hyperbolic w k r).neg.IsIsometric (hyperbolic w k r) := by
  set P : GL (Fin r ⊕ Fin r) Λ := blockGL 1 (diagonalSignGL fun _ => -1)
  have h : (hyperbolic w k r).neg = (hyperbolic w k r).comp P.val := by
    have hP (x : Fin r ⊕ Fin r → Λ) : P.val *ᵥ x =
        Sum.elim (x ∘ Sum.inl) (-(x ∘ Sum.inr)) := by
      have h : ((diagonalSignGL fun _ => -1 : GL (Fin r) Λ) : Matrix (Fin r) (Fin r) Λ) = -1 := by
        change diagonal _ = _
        rw [← diagonal_one, diagonal_neg]
        simp
      rw [blockGL_mulVec, Units.val_one, one_mulVec, h, neg_mulVec, one_mulVec]
    have key (x y : Fin r ⊕ Fin r → Λ) (M : Matrix (Fin r) (Fin r) Λ)
        (N : Matrix (Fin r) (Fin r) Λ) :
        star (P.val *ᵥ x) ⬝ᵥ fromBlocks 0 M N 0 *ᵥ (P.val *ᵥ y) =
          -(star x ⬝ᵥ fromBlocks 0 M N 0 *ᵥ y) := by
      rw [hP, hP, fromBlocks_mulVec, fromBlocks_mulVec]
      conv_rhs => rw [← Sum.elim_comp_inl_inr (star x)]
      rw [show star (Sum.elim (x ∘ Sum.inl) (-(x ∘ Sum.inr))) =
          Sum.elim (star x ∘ Sum.inl) (-(star x ∘ Sum.inr)) from by
        ext (i | i) <;> simp]
      simp only [sumElim_dotProduct_sumElim, zero_mulVec, zero_add, add_zero, Sum.elim_comp_inl,
        Sum.elim_comp_inr, mulVec_neg, dotProduct_neg, neg_dotProduct, neg_add, neg_zero]
    have hψ : (fromBlocks 0 1 0 0 : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) Λ) +
        sign k • (fromBlocks 0 1 0 0)ᴴ = fromBlocks 0 1 (sign k • 1) 0 := by
      rw [fromBlocks_conjTranspose, fromBlocks_smul, fromBlocks_add]
      simp
    refine ext' (fun x y => ?_) fun x => ?_
    · change -(star x ⬝ᵥ _ *ᵥ y) = star (P.val *ᵥ x) ⬝ᵥ _ *ᵥ (P.val *ᵥ y)
      rw [hψ, key]
    · change -QuadraticQuotient.mk (star x ⬝ᵥ _ *ᵥ x) =
        QuadraticQuotient.mk (star (P.val *ᵥ x) ⬝ᵥ _ *ᵥ (P.val *ᵥ x))
      rw [← map_neg, key]
  exact h ▸ isIsometric_comp _ (blockGL_mem_simpleGL (one_mem _) (diagonalSignGL_mem_simpleGL _))

def IsLagrangianBasis {r : ℕ} (a : HermitianForm w k (Fin r ⊕ Fin r)) : Prop :=
  (∀ x y : Fin r → Λ, a.pairing (Sum.elim x 0) (Sum.elim y 0) = 0) ∧
    (∀ x : Fin r → Λ, a.selfInt (Sum.elim x 0) = 0) ∧
      ∃ B ∈ simpleGL (w := w) (Fin r), (B : Matrix (Fin r) (Fin r) Λ) = a.gram.toBlocks₁₂

theorem isLagrangianBasis_hyperbolic (r : ℕ) : (hyperbolic w k r).IsLagrangianBasis := by
  have h (x y : Fin r → Λ) : star (Sum.elim x (0 : Fin r → Λ)) ⬝ᵥ
      (fromBlocks 0 1 0 0 : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) Λ) *ᵥ
        Sum.elim y (0 : Fin r → Λ) = 0 := by
    rw [fromBlocks_mulVec, show star (Sum.elim x (0 : Fin r → Λ)) = Sum.elim (star x) 0 from by
      ext (i | i) <;> simp]
    simp
  have hψ : (fromBlocks 0 1 0 0 : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) Λ) +
      sign k • (fromBlocks 0 1 0 0)ᴴ = fromBlocks 0 1 (sign k • 1) 0 := by
    rw [fromBlocks_conjTranspose, fromBlocks_smul, fromBlocks_add]
    simp
  have hone : (1 : GL (Fin r) (OrientedGroupRing w)) ∈ simpleGL (w := w) (Fin r) :=
    Subgroup.one_mem _
  refine And.intro (fun x y => ?_) (And.intro (fun x => ?_) (Exists.intro 1 (And.intro hone ?_)))
  · change star (Sum.elim x (0 : Fin r → Λ)) ⬝ᵥ
      (fromBlocks 0 1 0 0 + sign k • (fromBlocks 0 1 0 0)ᴴ :
        Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) Λ) *ᵥ Sum.elim y (0 : Fin r → Λ) = 0
    rw [hψ, fromBlocks_mulVec, show star (Sum.elim x (0 : Fin r → Λ)) = Sum.elim (star x) 0 from by
      ext (i | i) <;> simp]
    simp
  · change QuadraticQuotient.mk _ = 0
    rw [h, map_zero]
  · refine Matrix.ext fun i j => ?_
    change (1 : Matrix (Fin r) (Fin r) Λ) i j =
      star (Pi.single (Sum.inl i) 1 : Fin r ⊕ Fin r → Λ) ⬝ᵥ
        (fromBlocks 0 1 0 0 + sign k • (fromBlocks 0 1 0 0)ᴴ) *ᵥ
          (Pi.single (Sum.inr j) 1 : Fin r ⊕ Fin r → Λ)
    rw [mulVec_single_one, ← Pi.single_star, star_one, single_one_dotProduct, col_apply, hψ]
    rfl

theorem IsLagrangianBasis.exists_comp_eq_hyperbolic {r : ℕ}
    {a : HermitianForm w k (Fin r ⊕ Fin r)} (h : a.IsLagrangianBasis) :
    ∃ P ∈ simpleGL (w := w) (Fin r ⊕ Fin r),
      a.comp P.val = hyperbolic w k r ∧
        ∀ x : Fin r → Λ, P.val *ᵥ Sum.elim x 0 = Sum.elim x 0 := by
  obtain ⟨hp, hs, B, hB, hBa⟩ := h
  obtain ⟨ψ, rfl⟩ := a.exists_ofMatrix
  set J : Matrix (Fin r ⊕ Fin r) (Fin r) Λ := Matrix.fromRows 1 0
  have hJ (x : Fin r → Λ) : J *ᵥ x = Sum.elim x 0 := by
    rw [fromRows_mulVec, one_mulVec, zero_mulVec]
  have h11 : Jᴴ * ψ * J = ψ.toBlocks₁₁ := by
    conv_lhs => rw [← fromBlocks_toBlocks ψ]
    rw [show Jᴴ = Matrix.fromCols 1 0 from by
      rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, conjTranspose_one, conjTranspose_zero],
      fromCols_mul_fromBlocks, fromCols_mul_fromRows]
    simp
  have h0 : ofMatrix (w := w) k ψ.toBlocks₁₁ = ofMatrix k 0 := by
    rw [← h11, ← ofMatrix_comp]
    refine ext' (fun x y => ?_) fun x => ?_
    · change (ofMatrix k ψ).pairing (J *ᵥ x) (J *ᵥ y) = star x ⬝ᵥ (0 + sign k • 0ᴴ) *ᵥ y
      rw [hJ, hJ, hp]
      simp
    · change (ofMatrix k ψ).selfInt (J *ᵥ x) = QuadraticQuotient.mk (star x ⬝ᵥ 0 *ᵥ x)
      rw [hJ, hs, zero_mulVec, dotProduct_zero, map_zero]
  obtain ⟨χ, hχ⟩ := ofMatrix_eq_ofMatrix_iff.1 h0
  rw [zero_add] at hχ
  have hgram : (ofMatrix (w := w) k ψ).gram = ψ + sign k • ψᴴ := by
    refine Matrix.ext fun i j => ?_
    change star (Pi.single i 1) ⬝ᵥ _ *ᵥ Pi.single j 1 = _
    rw [mulVec_single_one, ← Pi.single_star, star_one, single_one_dotProduct, col_apply]
  have hB12 : (B : Matrix (Fin r) (Fin r) Λ) = ψ.toBlocks₁₂ + sign k • ψ.toBlocks₂₁ᴴ := by
    rw [hBa, hgram]
    rfl
  have hred : ofMatrix (w := w) k ψ = ofMatrix k (fromBlocks 0 B.val 0 ψ.toBlocks₂₂) := by
    refine ofMatrix_eq_ofMatrix_iff.2 ⟨fromBlocks χ 0 ψ.toBlocks₂₁ 0, ?_⟩
    conv_lhs => rw [← fromBlocks_toBlocks ψ]
    rw [fromBlocks_conjTranspose, fromBlocks_smul, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add,
      fromBlocks_add]
    congr 1
    · rw [zero_add, ← sub_eq_add_neg, ← hχ]
    · rw [hB12, zero_add, add_neg_cancel_right]
    · simp
    · simp
  set N : Matrix (Fin r) (Fin r) Λ :=
    ((B⁻¹ : GL (Fin r) Λ) : Matrix (Fin r) (Fin r) Λ)ᴴ * ψ.toBlocks₂₂ *
      ((B⁻¹ : GL (Fin r) Λ) : Matrix (Fin r) (Fin r) Λ)
  set P₁ : GL (Fin r ⊕ Fin r) Λ := blockGL 1 B⁻¹
  set P₂ : GL (Fin r ⊕ Fin r) Λ := upperGL (-(sign k • N))
  have h₁ : (ofMatrix (w := w) k ψ).comp P₁.val =
      ofMatrix k (fromBlocks 0 1 0 N) := by
    rw [hred, ofMatrix_comp, val_blockGL, fromBlocks_conjTranspose, fromBlocks_multiply,
      fromBlocks_multiply]
    simp [N]
  refine ⟨P₁ * P₂, mul_mem (blockGL_mem_simpleGL (one_mem _) (inv_mem hB))
    (upperGL_mem_simpleGL _), ?_, fun x => ?_⟩
  · rw [Units.val_mul, ← comp_comp, h₁, ofMatrix_comp, hyperbolic]
    refine ofMatrix_eq_ofMatrix_iff.2 ⟨fromBlocks 0 0 0 N, ?_⟩
    change (fromBlocks 1 (-(sign k • N)) 0 1)ᴴ * fromBlocks 0 1 0 N *
      fromBlocks 1 (-(sign k • N)) 0 1 = _
    rw [fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply,
      fromBlocks_conjTranspose, fromBlocks_smul, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add,
      fromBlocks_add]
    simp [add_comm]
    exact ((Int.cast_commute (sign k) _).eq).symm
  · have h₂ : P₂.val *ᵥ Sum.elim x 0 = Sum.elim x 0 := by
      change fromBlocks 1 (-(sign k • N)) 0 1 *ᵥ Sum.elim x 0 = _
      rw [fromBlocks_mulVec]
      simp
    have h₁ : P₁.val *ᵥ Sum.elim x 0 = Sum.elim x 0 := by
      rw [blockGL_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero, Units.val_one,
        one_mulVec]
    rw [Units.val_mul, ← mulVec_mulVec, h₂, h₁]

theorem exists_isIsometric_hyperbolic_iff [Fintype ι] [DecidableEq ι]
    (a : HermitianForm w k ι) :
    (∃ r, a.IsIsometric (hyperbolic w k r)) ↔
      ∃ r, ∃ b : HermitianForm w k (Fin r ⊕ Fin r), a.IsIsometric b ∧ b.IsLagrangianBasis := by
  constructor
  · rintro ⟨r, h⟩
    exact ⟨r, _, h, isLagrangianBasis_hyperbolic r⟩
  · rintro ⟨r, b, h, hb⟩
    obtain ⟨P, hP, hPb, -⟩ := hb.exists_comp_eq_hyperbolic
    exact ⟨r, h.trans (hPb ▸ (b.isIsometric_comp hP).symm)⟩

theorem hyperbolic_comp_hyperbolicGL {r : ℕ} (C : GL (Fin r) Λ) :
    (hyperbolic w k r).comp (hyperbolicGL C).val = hyperbolic w k r := by
  rw [hyperbolic, ofMatrix_comp, hyperbolicGL, val_blockGL, fromBlocks_conjTranspose,
    fromBlocks_multiply, fromBlocks_multiply]
  have h : (C : Matrix (Fin r) (Fin r) Λ)ᴴ *
      star ((C⁻¹ : GL (Fin r) Λ) : Matrix (Fin r) (Fin r) Λ) = 1 := by
    rw [← Matrix.star_eq_conjTranspose, ← star_mul, C.inv_mul, star_one]
  simp [h]

theorem IsLagrangianBasis.exists_extension {r : ℕ}
    {a b : HermitianForm w k (Fin r ⊕ Fin r)} (ha : a.IsLagrangianBasis)
    (hb : b.IsLagrangianBasis) {C : GL (Fin r) Λ} (hC : C ∈ simpleGL (Fin r)) :
    ∃ P ∈ simpleGL (w := w) (Fin r ⊕ Fin r), b.comp P.val = a ∧
      ∀ x : Fin r → Λ, P.val *ᵥ Sum.elim x 0 =
        Sum.elim ((C : Matrix (Fin r) (Fin r) Λ) *ᵥ x) 0 := by
  obtain ⟨P, hP, hPa, hPx⟩ := ha.exists_comp_eq_hyperbolic
  obtain ⟨Q, hQ, hQb, hQx⟩ := hb.exists_comp_eq_hyperbolic
  refine ⟨Q * hyperbolicGL C * P⁻¹,
    mul_mem (mul_mem hQ (hyperbolicGL_mem_simpleGL hC)) (inv_mem hP), ?_, fun x => ?_⟩
  · rw [Units.val_mul, Units.val_mul, ← comp_comp, ← comp_comp, hQb, hyperbolic_comp_hyperbolicGL,
      ← hPa, comp_comp, Units.mul_inv, comp_one]
  · have h : (P⁻¹).val *ᵥ Sum.elim x 0 = Sum.elim x 0 := by
      conv_lhs => rw [← hPx x]
      rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
    have h' : (hyperbolicGL C).val *ᵥ Sum.elim x 0 =
        Sum.elim ((C : Matrix (Fin r) (Fin r) Λ) *ᵥ x) 0 := by
      rw [hyperbolicGL, blockGL_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero]
    rw [Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec, h, h', hQx]

theorem exists_isIsometric_sum_neg {n : ℕ} {a : HermitianForm w k (Fin n)}
    (ha : a.IsNonsingular) : (a.sum a.neg).IsIsometric (hyperbolic w k n) := by
  obtain ⟨G, hG, hGa⟩ := ha
  set P : GL (Fin n ⊕ Fin n) Λ :=
    lowerGL 1 * blockGL 1 (diagonalSignGL fun _ => -1) * upperGL 1
  have hPm : P ∈ simpleGL (Fin n ⊕ Fin n) :=
    mul_mem (mul_mem (lowerGL_mem_simpleGL _)
      (blockGL_mem_simpleGL (one_mem _) (diagonalSignGL_mem_simpleGL _))) (upperGL_mem_simpleGL _)
  have hPv : P.val = fromBlocks 1 1 1 0 := by
    have h : ((diagonalSignGL fun _ => -1 : GL (Fin n) Λ) : Matrix (Fin n) (Fin n) Λ) = -1 := by
      change diagonal _ = _
      rw [← diagonal_one, diagonal_neg]
      simp
    change fromBlocks 1 0 1 1 * (blockGL 1 (diagonalSignGL fun _ => -1) :
      GL (Fin n ⊕ Fin n) Λ).val * fromBlocks 1 1 0 1 = _
    rw [val_blockGL, h, fromBlocks_multiply, fromBlocks_multiply]
    simp
  have hfirst (x : Fin n → Λ) : P.val *ᵥ Sum.elim x 0 = Sum.elim x x := by
    rw [hPv, fromBlocks_mulVec]
    simp
  have hsecond (x : Fin n → Λ) : P.val *ᵥ Sum.elim 0 x = Sum.elim x 0 := by
    rw [hPv, fromBlocks_mulVec]
    simp
  set b := (a.sum a.neg).comp P.val with hb
  have hlag : b.IsLagrangianBasis := by
    refine ⟨fun x y => ?_, fun x => ?_, G, hG, ?_⟩
    · change (a.sum a.neg).pairing (P.val *ᵥ Sum.elim x 0) (P.val *ᵥ Sum.elim y 0) = 0
      rw [hfirst, hfirst]
      exact add_neg_cancel (a.pairing x y)
    · change (a.sum a.neg).selfInt (P.val *ᵥ Sum.elim x 0) = 0
      rw [hfirst]
      exact add_neg_cancel (a.selfInt x)
    · refine hGa.trans (Matrix.ext fun i j => ?_)
      change _ = (a.sum a.neg).pairing (P.val *ᵥ Pi.single (Sum.inl i) 1)
        (P.val *ᵥ Pi.single (Sum.inr j) 1)
      rw [show (Pi.single (Sum.inl i) 1 : Fin n ⊕ Fin n → Λ) =
          Sum.elim (Pi.single i 1) (0 : Fin n → Λ) from (Sum.elim_single_zero _ _).symm,
        show (Pi.single (Sum.inr j) 1 : Fin n ⊕ Fin n → Λ) =
          Sum.elim (0 : Fin n → Λ) (Pi.single j 1) from (Sum.elim_zero_single _ _).symm,
        hfirst, hsecond]
      change _ = a.pairing (Pi.single i 1) (Pi.single j 1) + -a.pairing (Pi.single i 1) 0
      rw [pairing_zero_right, neg_zero, add_zero]
      rfl
  obtain ⟨Q, hQ, hQb, -⟩ := hlag.exists_comp_eq_hyperbolic
  exact ((a.sum a.neg).isIsometric_comp hPm).symm.trans (hQb ▸ (b.isIsometric_comp hQ).symm)

theorem gram_sum [DecidableEq ι] [DecidableEq κ] (a : HermitianForm w k ι)
    (b : HermitianForm w k κ) : (a.sum b).gram = fromBlocks a.gram 0 0 b.gram := by
  have hl (i : ι) : (Pi.single (Sum.inl i) 1 : ι ⊕ κ → Λ) =
      Sum.elim (Pi.single i 1) (0 : κ → Λ) :=
    (Sum.elim_single_zero _ _).symm
  have hr (i : κ) : (Pi.single (Sum.inr i) 1 : ι ⊕ κ → Λ) =
      Sum.elim (0 : ι → Λ) (Pi.single i 1) :=
    (Sum.elim_zero_single _ _).symm
  refine Matrix.ext fun i j => ?_
  rcases i with i | i <;> rcases j with j | j <;>
    change a.pairing _ _ + b.pairing _ _ = _ <;>
    simp only [hl, hr, Sum.elim_comp_inl, Sum.elim_comp_inr, pairing_zero_right,
      pairing_zero_left, add_zero, zero_add] <;> rfl

theorem IsNonsingular.sum [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {a : HermitianForm w k ι} {b : HermitianForm w k κ} (ha : a.IsNonsingular)
    (hb : b.IsNonsingular) : (a.sum b).IsNonsingular := by
  obtain ⟨P, hP, hPa⟩ := ha
  obtain ⟨Q, hQ, hQb⟩ := hb
  refine ⟨blockGL P Q, blockGL_mem_simpleGL hP hQ, ?_⟩
  rw [val_blockGL, hPa, hQb, gram_sum]

theorem IsNonsingular.reindex [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {a : HermitianForm w k ι} (ha : a.IsNonsingular) (e : ι ≃ κ) :
    (a.reindex e).IsNonsingular := by
  obtain ⟨P, hP, hPa⟩ := ha
  refine ⟨reindexGL e P, reindexGL_mem_simpleGL e hP, ?_⟩
  rw [val_reindexGL, hPa]
  refine Matrix.ext fun i j => ?_
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  rw [submatrix_apply, e.symm_apply_apply, e.symm_apply_apply]
  have h (x : ι) : (Pi.single (e x) 1 : κ → Λ) ∘ e = Pi.single x 1 := by
    refine funext fun y => ?_
    simp [Pi.single_apply, e.injective.eq_iff]
  change _ = a.pairing (Pi.single (e i) 1 ∘ e) (Pi.single (e j) 1 ∘ e)
  rw [h, h]
  rfl

theorem IsNonsingular.neg [Fintype ι] [DecidableEq ι] {a : HermitianForm w k ι}
    (ha : a.IsNonsingular) : a.neg.IsNonsingular := by
  obtain ⟨P, hP, hPa⟩ := ha
  refine ⟨P * diagonalSignGL fun _ => -1, mul_mem hP (diagonalSignGL_mem_simpleGL _), ?_⟩
  have h : ((diagonalSignGL fun _ => -1 : GL ι Λ) : Matrix ι ι Λ) = -1 := by
    change diagonal _ = _
    rw [← diagonal_one, diagonal_neg]
    simp
  rw [Units.val_mul, h, Matrix.mul_neg, Matrix.mul_one, hPa]
  rfl

end HermitianForm

namespace SimpleHermitianForm

open HermitianForm

def add (a b : SimpleHermitianForm w k) : SimpleHermitianForm w k :=
  ⟨a.rank + b.rank, (a.form.sum b.form).reindex finSumFinEquiv,
    (a.isNonsingular.sum b.isNonsingular).reindex _⟩

def neg (a : SimpleHermitianForm w k) : SimpleHermitianForm w k :=
  ⟨a.rank, a.form.neg, a.isNonsingular.neg⟩

def zero : SimpleHermitianForm w k :=
  ⟨0, ofMatrix k 0, 1, one_mem _, Matrix.ext fun i => i.elim0⟩

theorem isStablyIsometric_of_isIsometric {a b : SimpleHermitianForm w k}
    (h : a.form.IsIsometric b.form) : IsStablyIsometric a b :=
  ⟨0, 0, h.sum (IsIsometric.refl _)⟩

theorem isStablyIsometric_equivalence : Equivalence (IsStablyIsometric (w := w) (k := k)) where
  refl a := ⟨0, 0, IsIsometric.refl _⟩
  symm := fun ⟨r, s, h⟩ => ⟨s, r, h.symm⟩
  trans {a b c} := fun ⟨r, s, h⟩ ⟨t, u, h'⟩ => by
    have expand {n : ℕ} (d : HermitianForm w k (Fin n)) (p q : ℕ) :
        (d.sum (hyperbolic w k (p + q))).IsIsometric
          ((d.sum (hyperbolic w k p)).sum (hyperbolic w k q)) :=
      ((IsIsometric.refl d).sum (isIsometric_hyperbolic_sum p q).symm).trans
        (isIsometric_sum_assoc _ _ _).symm
    have swap {n : ℕ} (d : HermitianForm w k (Fin n)) (p q : ℕ) :
        ((d.sum (hyperbolic w k p)).sum (hyperbolic w k q)).IsIsometric
          ((d.sum (hyperbolic w k q)).sum (hyperbolic w k p)) :=
      (isIsometric_sum_assoc _ _ _).trans
        (((IsIsometric.refl d).sum (isIsometric_sum_comm _ _)).trans
          (isIsometric_sum_assoc _ _ _).symm)
    refine ⟨r + t, u + s, ?_⟩
    exact (expand a.form r t).trans <| (h.sum (IsIsometric.refl _)).trans <|
      (swap b.form s t).trans <| (h'.sum (IsIsometric.refl _)).trans (expand c.form u s).symm

instance setoid (w : π →* ℤˣ) (k : ℕ) : Setoid (SimpleHermitianForm w k) :=
  ⟨IsStablyIsometric, isStablyIsometric_equivalence⟩

theorem isIsometric_add (a b : SimpleHermitianForm w k) :
    (a.form.sum b.form).IsIsometric (a.add b).form :=
  isIsometric_reindex _ _

theorem add_congr {a a' b b' : SimpleHermitianForm w k} (h : IsStablyIsometric a a')
    (h' : IsStablyIsometric b b') : IsStablyIsometric (a.add b) (a'.add b') := by
  obtain ⟨r, s, h⟩ := h
  obtain ⟨t, u, h'⟩ := h'
  have four {n m : ℕ} (c : HermitianForm w k (Fin n)) (d : HermitianForm w k (Fin m)) (p q : ℕ) :
      ((c.sum d).sum (hyperbolic w k (p + q))).IsIsometric
        ((c.sum (hyperbolic w k p)).sum (d.sum (hyperbolic w k q))) := by
    refine ((IsIsometric.refl _).sum (isIsometric_hyperbolic_sum p q).symm).trans ?_
    set e := Equiv.sumSumSumComm (Fin n) (Fin m) (Fin p ⊕ Fin p) (Fin q ⊕ Fin q)
    have h : (c.sum (hyperbolic w k p)).sum (d.sum (hyperbolic w k q)) =
        ((c.sum d).sum ((hyperbolic w k p).sum (hyperbolic w k q))).reindex e :=
      ext' (fun x y => add_add_add_comm _ _ _ _) fun x => add_add_add_comm _ _ _ _
    exact h ▸ isIsometric_reindex _ _
  refine ⟨r + t, s + u, ?_⟩
  exact ((isIsometric_add a b).symm.sum (IsIsometric.refl _)).trans <|
    (four a.form b.form r t).trans <| (h.sum h').trans <|
    (four a'.form b'.form s u).symm.trans ((isIsometric_add a' b').sum (IsIsometric.refl _))

theorem neg_congr {a a' : SimpleHermitianForm w k} (h : IsStablyIsometric a a') :
    IsStablyIsometric a.neg a'.neg := by
  obtain ⟨r, s, h⟩ := h
  have key {n : ℕ} (c : HermitianForm w k (Fin n)) (p : ℕ) :
      (c.neg.sum (hyperbolic w k p)).IsIsometric (c.sum (hyperbolic w k p)).neg := by
    rw [neg_sum]
    exact (IsIsometric.refl _).sum (isIsometric_neg_hyperbolic p).symm
  exact ⟨r, s, (key a.form r).trans (h.neg.trans (key a'.form s).symm)⟩

end SimpleHermitianForm

namespace EvenLGroup

open HermitianForm SimpleHermitianForm

def mk (a : SimpleHermitianForm w k) : EvenLGroup w k := Quot.mk _ a

instance : Zero (EvenLGroup w k) := ⟨mk zero⟩

instance : Add (EvenLGroup w k) :=
  ⟨Quotient.map₂ SimpleHermitianForm.add fun _ _ h _ _ h' => add_congr h h'⟩

instance : Neg (EvenLGroup w k) :=
  ⟨Quotient.map SimpleHermitianForm.neg fun _ _ h => neg_congr h⟩

theorem mk_add_mk (a b : SimpleHermitianForm w k) : mk a + mk b = mk (a.add b) := rfl

theorem mk_eq_mk {a b : SimpleHermitianForm w k} (h : IsStablyIsometric a b) : mk a = mk b :=
  Quot.sound h

instance : AddCommGroup (EvenLGroup w k) where
  add_assoc x y z := by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    refine mk_eq_mk (isStablyIsometric_of_isIsometric ?_)
    exact (isIsometric_add _ c).symm.trans <|
      ((isIsometric_add a b).symm.sum (IsIsometric.refl _)).trans <|
      (isIsometric_sum_assoc _ _ _).trans <|
      ((IsIsometric.refl _).sum (isIsometric_add b c)).trans (isIsometric_add a _)
  zero_add x := by
    induction x using Quot.ind with | _ a =>
    refine mk_eq_mk (isStablyIsometric_of_isIsometric ?_)
    exact (isIsometric_add zero a).symm.trans <| (isIsometric_sum_comm _ _).trans
      (have : IsEmpty (Fin (zero (w := w) (k := k)).rank) := inferInstanceAs (IsEmpty (Fin 0))
       (isIsometric_sum_of_isEmpty a.form zero.form).symm)
  add_zero x := by
    induction x using Quot.ind with | _ a =>
    refine mk_eq_mk (isStablyIsometric_of_isIsometric ?_)
    have : IsEmpty (Fin (zero (w := w) (k := k)).rank) := inferInstanceAs (IsEmpty (Fin 0))
    exact (isIsometric_add a zero).symm.trans (isIsometric_sum_of_isEmpty a.form zero.form).symm
  neg_add_cancel x := by
    induction x using Quot.ind with | _ a =>
    refine mk_eq_mk ⟨0, a.rank, ?_⟩
    have h : (a.neg.add a).form.IsIsometric (hyperbolic w k a.rank) :=
      (isIsometric_add a.neg a).symm.trans <| (isIsometric_sum_comm _ _).trans
        (exists_isIsometric_sum_neg a.isNonsingular)
    have : IsEmpty (Fin (zero (w := w) (k := k)).rank) := inferInstanceAs (IsEmpty (Fin 0))
    have : IsEmpty (Fin 0 ⊕ Fin 0) := inferInstance
    exact (isIsometric_sum_of_isEmpty _ (hyperbolic w k 0)).symm.trans <| h.trans <|
      (isIsometric_sum_of_isEmpty (hyperbolic w k a.rank) zero.form).trans
        (isIsometric_sum_comm _ _)
  add_comm x y := by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    refine mk_eq_mk (isStablyIsometric_of_isIsometric ?_)
    exact (isIsometric_add a b).symm.trans <|
      (isIsometric_sum_comm _ _).trans (isIsometric_add b a)
  nsmul := nsmulRec
  zsmul := zsmulRec

end EvenLGroup

end Novikov.Wall
