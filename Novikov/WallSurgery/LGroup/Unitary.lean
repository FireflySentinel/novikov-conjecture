module

public import Novikov.WallSurgery.LGroup.Extend

@[expose] public section

noncomputable section

namespace Novikov.Wall

open Matrix MonoidAlgebra MulOpposite
open scoped Matrix

variable {π : Type*} [Group π] {w : π →* ℤˣ}

local notation "Λ" => OrientedGroupRing w

section Unitary

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}

omit [DecidableEq ι] in
theorem HermitianForm.ofMatrix_pairing_mulVec {κ : Type*} [Fintype κ] (ψ : Matrix κ κ Λ)
    (P : Matrix κ ι Λ) (x y : ι → Λ) :
    (HermitianForm.ofMatrix (w := w) k ψ).pairing (P *ᵥ x) (P *ᵥ y) =
      (HermitianForm.ofMatrix (w := w) k (Pᴴ * ψ * P)).pairing x y := by
  change star (P *ᵥ x) ⬝ᵥ (ψ + sign k • ψᴴ) *ᵥ (P *ᵥ y) =
    star x ⬝ᵥ (Pᴴ * ψ * P + sign k • (Pᴴ * ψ * P)ᴴ) *ᵥ y
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, conjTranspose_mul,
    conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc Pᴴ ψᴴ P, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

omit [DecidableEq ι] in
theorem HermitianForm.ofMatrix_selfInt_mulVec {κ : Type*} [Fintype κ] (ψ : Matrix κ κ Λ)
    (P : Matrix κ ι Λ) (x : ι → Λ) :
    (HermitianForm.ofMatrix (w := w) k ψ).selfInt (P *ᵥ x) =
      (HermitianForm.ofMatrix (w := w) k (Pᴴ * ψ * P)).selfInt x := by
  change QuadraticQuotient.mk (star (P *ᵥ x) ⬝ᵥ ψ *ᵥ (P *ᵥ x)) =
    QuadraticQuotient.mk (star x ⬝ᵥ (Pᴴ * ψ * P) *ᵥ x)
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]

omit [DecidableEq ι] in
theorem HermitianForm.ofMatrix_add_sub_conjTranspose (ψ χ : Matrix ι ι Λ) :
    HermitianForm.ofMatrix (w := w) k (ψ + (χ - sign k • χᴴ)) = HermitianForm.ofMatrix k ψ := by
  have hsym : ψ + (χ - sign k • χᴴ) + sign k • (ψ + (χ - sign k • χᴴ))ᴴ =
      ψ + sign k • ψᴴ := by
    rw [conjTranspose_add, conjTranspose_sub, conjTranspose_zsmul, conjTranspose_conjTranspose,
      smul_add, smul_sub, smul_smul, QuadraticQuotient.sign_mul_sign, one_smul]
    abel
  have hself : (HermitianForm.ofMatrix (w := w) k (ψ + (χ - sign k • χᴴ))).selfInt =
      (HermitianForm.ofMatrix (w := w) k ψ).selfInt := by
    refine funext fun x => (QuotientAddGroup.eq_iff_sub_mem).2 ⟨star x ⬝ᵥ χ *ᵥ x, ?_⟩
    have h : star (star x ⬝ᵥ χ *ᵥ x) = star x ⬝ᵥ χᴴ *ᵥ x := by
      rw [star_dotProduct, star_star, star_mulVec, ← dotProduct_mulVec]
    change star x ⬝ᵥ χ *ᵥ x - sign k • star (star x ⬝ᵥ χ *ᵥ x) = _
    rw [h, add_mulVec, dotProduct_add, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul,
      add_sub_cancel_left]
  have hpair : (HermitianForm.ofMatrix (w := w) k (ψ + (χ - sign k • χᴴ))).pairing =
      (HermitianForm.ofMatrix (w := w) k ψ).pairing := by
    refine funext fun x => funext fun y => ?_
    change star x ⬝ᵥ _ *ᵥ y = star x ⬝ᵥ _ *ᵥ y
    rw [hsym]
  change HermitianForm.mk _ _ _ _ _ _ _ _ = HermitianForm.mk _ _ _ _ _ _ _ _
  congr

theorem HermitianForm.ofMatrix_eq_ofMatrix_iff {ψ φ : Matrix ι ι Λ} :
    HermitianForm.ofMatrix (w := w) k φ = HermitianForm.ofMatrix k ψ ↔
      ∃ χ : Matrix ι ι Λ, φ = ψ + (χ - sign k • χᴴ) := by
  constructor
  swap
  · rintro ⟨χ, rfl⟩
    exact ofMatrix_add_sub_conjTranspose ψ χ
  intro h
  set D := φ - ψ with hD
  have entry (M : Matrix ι ι Λ) (i j : ι) :
      star (Pi.single i 1 : ι → Λ) ⬝ᵥ M *ᵥ Pi.single j 1 = M i j := by
    rw [mulVec_single_one, ← Pi.single_star, star_one, single_one_dotProduct, col_apply]
  have hpair : D + sign k • Dᴴ = 0 := by
    refine Matrix.ext fun i j => ?_
    have h' := congrArg (fun a : HermitianForm w k ι => a.pairing (Pi.single i 1) (Pi.single j 1)) h
    change star _ ⬝ᵥ _ *ᵥ _ = star _ ⬝ᵥ _ *ᵥ _ at h'
    rw [entry, entry] at h'
    have h'' : D + sign k • Dᴴ = (φ + sign k • φᴴ) - (ψ + sign k • ψᴴ) := by
      rw [hD, conjTranspose_sub, smul_sub]
      abel
    rw [h'', Matrix.sub_apply, h', sub_self, Matrix.zero_apply]
  have hdiag (i : ι) : ∃ ν : Λ, ν - sign k • star ν = D i i := by
    have h' := congrArg (fun a : HermitianForm w k ι => a.selfInt (Pi.single i 1)) h
    obtain ⟨ν, hν⟩ := (QuotientAddGroup.eq_iff_sub_mem).1 h'
    refine ⟨ν, ?_⟩
    rw [entry, entry] at hν
    exact hν
  choose ν hν using hdiag
  let e := Fintype.equivFin ι
  refine ⟨Matrix.of fun i j => if i = j then ν i else if e i < e j then D i j else 0, ?_⟩
  set χ := Matrix.of fun i j => if i = j then ν i else if e i < e j then D i j else 0 with hχ
  have h' : D = χ - sign k • χᴴ := by
    refine Matrix.ext fun i j => ?_
    have hij : D i j = -(sign k • star (D j i)) := by
      have := congrFun (congrFun hpair i) j
      rwa [Matrix.add_apply, Matrix.smul_apply, conjTranspose_apply, Matrix.zero_apply,
        add_eq_zero_iff_eq_neg] at this
    rw [Matrix.sub_apply, Matrix.smul_apply, conjTranspose_apply]
    rcases eq_or_ne i j with rfl | hne
    · simp only [hχ, Matrix.of_apply, ite_true]
      exact (hν i).symm
    rcases lt_or_gt_of_ne (e.injective.ne hne) with hlt | hlt
    · simp [hχ, hne, hne.symm, hlt, hlt.not_gt]
    · simp only [hχ, Matrix.of_apply, ite_eq_right hne, ite_eq_right hne.symm,
        ite_eq_right hlt.not_gt, ite_eq_left hlt, zero_sub]
      exact hij
  rw [← h', hD, add_sub_cancel]

theorem HermitianForm.mem_unitaryGroup_ofMatrix_iff {ψ : Matrix ι ι Λ} {U : GL ι Λ} :
    U ∈ (HermitianForm.ofMatrix (w := w) k ψ).unitaryGroup ↔
      HermitianForm.ofMatrix (w := w) k ((U : Matrix ι ι Λ)ᴴ * ψ * (U : Matrix ι ι Λ)) =
        HermitianForm.ofMatrix k ψ := by
  constructor
  · intro hU
    have hpair : (HermitianForm.ofMatrix (w := w) k
        ((U : Matrix ι ι Λ)ᴴ * ψ * (U : Matrix ι ι Λ))).pairing =
        (HermitianForm.ofMatrix (w := w) k ψ).pairing :=
      funext fun x => funext fun y => (ofMatrix_pairing_mulVec ψ _ x y).symm.trans (hU.1 x y)
    have hself : (HermitianForm.ofMatrix (w := w) k
        ((U : Matrix ι ι Λ)ᴴ * ψ * (U : Matrix ι ι Λ))).selfInt =
        (HermitianForm.ofMatrix (w := w) k ψ).selfInt :=
      funext fun x => (ofMatrix_selfInt_mulVec ψ _ x).symm.trans (hU.2 x)
    change HermitianForm.mk _ _ _ _ _ _ _ _ = HermitianForm.mk _ _ _ _ _ _ _ _
    congr
  · intro h
    constructor
    · intro x y
      rw [ofMatrix_pairing_mulVec, h]
    · intro x
      rw [ofMatrix_selfInt_mulVec, h]

theorem HermitianForm.extendGL_mem_unitaryGroup {κ : Type*} [Fintype κ] [DecidableEq κ]
    (f : ι ↪ κ) {φ : Matrix ι ι Λ} {ψ : Matrix κ κ Λ} (hff : ψ.submatrix f f = φ)
    (hl : ∀ (a : ι) (j : κ), j ∉ Set.range f → ψ (f a) j = 0)
    (hr : ∀ (a : ι) (j : κ), j ∉ Set.range f → ψ j (f a) = 0)
    {U : GL ι Λ} (hU : U ∈ (HermitianForm.ofMatrix (w := w) k φ).unitaryGroup) :
    extendGL f U ∈ (HermitianForm.ofMatrix (w := w) k ψ).unitaryGroup := by
  classical
  obtain ⟨χ, hχ⟩ := ofMatrix_eq_ofMatrix_iff.1 (mem_unitaryGroup_ofMatrix_iff.1 hU)
  set E := extendEquiv f
  set c : Matrix ↥(Set.range f)ᶜ ↥(Set.range f)ᶜ Λ := ψ.submatrix Subtype.val Subtype.val
  have hψ : ψ = Matrix.reindex E E (fromBlocks φ 0 0 c) := by
    have : ψ.submatrix E E = fromBlocks φ 0 0 c := by
      refine Matrix.ext fun a b => ?_
      rcases a with a | a <;> rcases b with b | b
      · exact congrFun (congrFun hff a) b
      · exact hl a b.1 b.2
      · exact hr b a.1 a.2
      · rfl
    rw [← this, reindex_apply, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]
  refine mem_unitaryGroup_ofMatrix_iff.2 (ofMatrix_eq_ofMatrix_iff.2
    ⟨Matrix.reindex E E (fromBlocks χ 0 0 0), ?_⟩)
  change (Matrix.reindex E E (fromBlocks (U : Matrix ι ι Λ) 0 0 1))ᴴ * ψ *
    Matrix.reindex E E (fromBlocks (U : Matrix ι ι Λ) 0 0 1) = _
  rw [hψ]
  simp only [reindex_apply, conjTranspose_submatrix, submatrix_mul_equiv, fromBlocks_conjTranspose,
    fromBlocks_multiply, conjTranspose_zero, conjTranspose_one, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, Matrix.one_mul, Matrix.mul_one]
  rw [hχ]
  refine Matrix.ext fun i j => ?_
  obtain ⟨a, rfl⟩ := E.surjective i
  obtain ⟨b, rfl⟩ := E.surjective j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, submatrix_apply,
    Equiv.symm_apply_apply]
  rcases a with a | a <;> rcases b with b | b <;>
    simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, conjTranspose_apply, Matrix.zero_apply,
      smul_zero, sub_zero, add_zero]

end Unitary

def planeEmbedding {r s : ℕ} (h : r ≤ s) : Fin r ⊕ Fin r ↪ Fin s ⊕ Fin s :=
  (Fin.castLEEmb h).sumMap (Fin.castLEEmb h)

theorem planeEmbedding_mem_range {r s : ℕ} (h : r ≤ s) (j : Fin s ⊕ Fin s) :
    j ∈ Set.range (planeEmbedding h) ↔ Sum.elim Fin.val Fin.val j < r := by
  constructor
  · rintro ⟨a | a, rfl⟩ <;> exact a.isLt
  · rcases j with j | j <;> intro hj
    · exact ⟨Sum.inl ⟨j, hj⟩, rfl⟩
    · exact ⟨Sum.inr ⟨j, hj⟩, rfl⟩

theorem extendGL_mem_SU {k r s : ℕ} (h : r ≤ s) {U : GL (Fin r ⊕ Fin r) Λ} (hU : U ∈ SU w k r) :
    extendGL (planeEmbedding h) U ∈ SU w k s := by
  refine ⟨HermitianForm.extendGL_mem_unitaryGroup (φ := fromBlocks 0 1 0 0) _ ?_ ?_ ?_ hU.1,
    extendGL_mem_simpleGL _ hU.2⟩
  · refine Matrix.ext fun a b => ?_
    rcases a with a | a <;> rcases b with b | b <;>
      simp [planeEmbedding, one_apply, Fin.castLE_inj]
  · rintro a (j | j) hj <;> rw [planeEmbedding_mem_range] at hj <;> rcases a with a | a <;>
      simp only [planeEmbedding, Function.Embedding.coe_sumMap, Sum.map_inl, Sum.map_inr,
        fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        Matrix.zero_apply]
    refine one_apply_ne fun e => hj ?_
    simp [← e]
  · rintro a (j | j) hj <;> rw [planeEmbedding_mem_range] at hj <;> rcases a with a | a <;>
      simp only [planeEmbedding, Function.Embedding.coe_sumMap, Sum.map_inl, Sum.map_inr,
        fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        Matrix.zero_apply]
    refine one_apply_ne fun e => hj ?_
    simp [e]

end Novikov.Wall
