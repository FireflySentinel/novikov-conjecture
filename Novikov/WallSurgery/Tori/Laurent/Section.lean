module

public import Novikov.WallSurgery.Tori.Laurent.Odd
public import Novikov.WallSurgery.Tori.Laurent.Transfer
public import Mathlib.LinearAlgebra.InvariantBasisNumber

@[expose] public section

noncomputable section

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.Wall
open Matrix
open scoped Matrix

section Forms

variable {π π' : Type*} [Group π] [Group π'] {w : π →* ℤˣ} {w' : π' →* ℤˣ} {k : ℕ}
  {ι κ ι' κ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ι']
  [DecidableEq ι'] [Fintype κ'] [DecidableEq κ']

local notation "Λ" => OrientedGroupRing w

omit [DecidableEq ι] [DecidableEq κ] [DecidableEq ι'] [DecidableEq κ'] in
theorem comp_submatrix (a : HermitianForm w k ι') (P : Matrix ι κ Λ) (e : ι' ≃ ι) (f : κ' ≃ κ) :
    a.comp (P.submatrix e f) = ((a.reindex e).comp P).reindex f.symm := by
  have h (x : κ' → Λ) : P.submatrix e f *ᵥ x = (P *ᵥ (x ∘ f.symm)) ∘ e :=
    submatrix_mulVec_equiv _ _ _ _
  refine HermitianForm.ext' (fun x y => ?_) fun x => ?_
  · change a.pairing (P.submatrix e f *ᵥ x) (P.submatrix e f *ᵥ y) =
      a.pairing ((P *ᵥ (x ∘ f.symm)) ∘ e) ((P *ᵥ (y ∘ f.symm)) ∘ e)
    rw [h, h]
  · change a.selfInt (P.submatrix e f *ᵥ x) = a.selfInt ((P *ᵥ (x ∘ f.symm)) ∘ e)
    rw [h]

omit [DecidableEq ι] [DecidableEq κ] [DecidableEq ι'] [DecidableEq κ'] in
theorem sum_comp_fromBlocks (a : HermitianForm w k ι) (b : HermitianForm w k κ)
    (X : Matrix ι ι' Λ) (Y : Matrix κ κ' Λ) :
    (a.sum b).comp (fromBlocks X 0 0 Y) = (a.comp X).sum (b.comp Y) := by
  have h (x : ι' ⊕ κ' → Λ) : fromBlocks X 0 0 Y *ᵥ x =
      Sum.elim (X *ᵥ (x ∘ Sum.inl)) (Y *ᵥ (x ∘ Sum.inr)) := by
    rw [fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add]
  refine HermitianForm.ext' (fun x y => ?_) fun x => ?_
  · change (a.sum b).pairing (fromBlocks X 0 0 Y *ᵥ x) (fromBlocks X 0 0 Y *ᵥ y) =
      a.pairing (X *ᵥ (x ∘ Sum.inl)) (X *ᵥ (y ∘ Sum.inl)) +
        b.pairing (Y *ᵥ (x ∘ Sum.inr)) (Y *ᵥ (y ∘ Sum.inr))
    rw [h, h]
    rfl
  · change (a.sum b).selfInt (fromBlocks X 0 0 Y *ᵥ x) =
      a.selfInt (X *ᵥ (x ∘ Sum.inl)) + b.selfInt (Y *ᵥ (x ∘ Sum.inr))
    rw [h]
    rfl

omit [DecidableEq ι] [DecidableEq ι'] in
theorem neg_comp (a : HermitianForm w k ι) (X : Matrix ι ι' Λ) :
    a.neg.comp X = (a.comp X).neg := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem neg_neg_form (a : HermitianForm w k ι) : a.neg.neg = a :=
  HermitianForm.ext' (fun _ _ => neg_neg _) fun _ => neg_neg _

theorem map_pairing (f : OrientedHom w w') (a : HermitianForm w k ι) (u v : ι → Λ) :
    (a.map f).pairing (f.ringHom ∘ u) (f.ringHom ∘ v) = f.ringHom (a.pairing u v) := by
  obtain ⟨ψ, rfl⟩ := a.exists_ofMatrix
  rw [HermitianForm.map_ofMatrix]
  change star (f.ringHom ∘ u) ⬝ᵥ (ψ.map f.ringHom + sign k • (ψ.map f.ringHom)ᴴ) *ᵥ
    (f.ringHom ∘ v) = f.ringHom (star u ⬝ᵥ (ψ + sign k • ψᴴ) *ᵥ v)
  have h : star (f.ringHom ∘ u) = f.ringHom ∘ star u :=
    funext fun i => (f.ringHom_star (u i)).symm
  have h' : ψ.map f.ringHom + sign k • (ψ.map f.ringHom)ᴴ =
      (ψ + sign k • ψᴴ).map f.ringHom := by
    rw [Matrix.map_add _ (map_add _), Matrix.map_smul _ _ (map_zsmul _ _), f.map_conjTranspose]
  rw [h, h', RingHom.map_dotProduct]
  exact congrArg _ (funext fun i => (RingHom.map_mulVec f.ringHom _ v i).symm)

theorem map_selfInt (f : OrientedHom w w') (a : HermitianForm w k ι) (v : ι → Λ) (ν : Λ)
    (h : a.selfInt v = QuadraticQuotient.mk ν) :
    (a.map f).selfInt (f.ringHom ∘ v) = QuadraticQuotient.mk (f.ringHom ν) := by
  obtain ⟨ψ, rfl⟩ := a.exists_ofMatrix
  rw [HermitianForm.map_ofMatrix]
  change QuadraticQuotient.mk (star v ⬝ᵥ ψ *ᵥ v) = QuadraticQuotient.mk ν at h
  change QuadraticQuotient.mk (star (f.ringHom ∘ v) ⬝ᵥ ψ.map f.ringHom *ᵥ (f.ringHom ∘ v)) =
    QuadraticQuotient.mk (f.ringHom ν)
  have hs : star (f.ringHom ∘ v) = f.ringHom ∘ star v :=
    funext fun i => (f.ringHom_star (v i)).symm
  have hv : ψ.map f.ringHom *ᵥ (f.ringHom ∘ v) = f.ringHom ∘ (ψ *ᵥ v) :=
    funext fun i => (RingHom.map_mulVec f.ringHom ψ v i).symm
  rw [hs, hv, ← RingHom.map_dotProduct]
  obtain ⟨χ, hχ⟩ := (QuotientAddGroup.eq_iff_sub_mem.1 h :
    star v ⬝ᵥ ψ *ᵥ v - ν ∈ formRelations w k)
  refine QuotientAddGroup.eq_iff_sub_mem.2 ⟨f.ringHom χ, ?_⟩
  change f.ringHom χ - sign k • star (f.ringHom χ) = _
  change χ - sign k • star χ = _ at hχ
  rw [← f.ringHom_star, ← map_zsmul, ← map_sub, hχ, map_sub]

theorem OddLGroup.mk_mul' {r : ℕ} (A B : SU w k r) :
    OddLGroup.mk (A * B) = OddLGroup.mk A + OddLGroup.mk B := by
  unfold OddLGroup.mk
  rw [map_mul, QuotientGroup.mk_mul, ofMul_mul]
  rfl

end Forms

section Data

variable {n m k : ℕ}

local notation "A" => LaurentCoeff n

local notation "B" => LaurentCoeff (n + 1)

def zDiag (n : ℕ) (ι : Type*) [DecidableEq ι] (j : ℤ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) (LaurentCoeff (n + 1)) :=
  fromBlocks 1 0 0 (zMon n j • 1)

section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem zDiag_mul (i j : ℤ) : zDiag n ι i * zDiag n ι j = zDiag n ι (i + j) := by
  rw [zDiag, zDiag, zDiag, fromBlocks_multiply, zMon_add]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one,
    Matrix.smul_mul, Matrix.one_mul, smul_smul]

omit [Fintype ι] in
theorem zDiag_zero : zDiag n ι 0 = 1 := by
  rw [zDiag, zMon_zero, one_smul, fromBlocks_one]

theorem zDiag_commute (K : Matrix ι κ A) :
    fromBlocks (K.map (incl n)) 0 0 (K.map (incl n)) * zDiag n κ 1 =
      zDiag n ι 1 * fromBlocks (K.map (incl n)) 0 0 (K.map (incl n)) := by
  rw [zDiag, zDiag, fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_smul, Matrix.smul_mul, smul_zero]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem map_incl_mul {μ : Type*} (P : Matrix ι κ A) (Q : Matrix κ μ A) :
    (P * Q).map (incl n) = P.map (incl n) * Q.map (incl n) :=
  Matrix.map_mul

omit [Fintype ι] in
theorem map_incl_one : (1 : Matrix ι ι A).map (incl n) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

theorem comp_zMon_smul (a : HermitianForm (1 : FreeAbelian (n + 1) →* ℤˣ) k ι) :
    a.comp (zMon n 1 • 1 : Matrix ι ι B) = a := by
  obtain ⟨ψ, rfl⟩ := a.exists_ofMatrix
  rw [HermitianForm.ofMatrix_comp]
  refine congrArg _ ?_
  rw [smul_one_eq_diagonal, diagonal_conjTranspose]
  refine Matrix.ext fun i j => ?_
  rw [mul_diagonal, diagonal_mul]
  change star (zMon n 1) * ψ i j * zMon n 1 = ψ i j
  rw [star_zMon, mul_right_comm, mul_comm (zMon n (-1)), zMon_mul_neg, one_mul]

theorem sum_neg_comp_zDiag (a : HermitianForm (1 : FreeAbelian (n + 1) →* ℤˣ) k ι) :
    (a.sum a.neg).comp (zDiag n ι 1) = a.sum a.neg := by
  rw [zDiag, sum_comp_fromBlocks, HermitianForm.comp_one, comp_zMon_smul]

end

structure SectionData {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : HermitianForm (1 : FreeAbelian n →* ℤˣ) k ι) (m : ℕ) where
  U : SU (1 : FreeAbelian (n + 1) →* ℤˣ) k m
  P : Matrix (ι ⊕ ι) (Fin m ⊕ Fin m) (LaurentCoeff n)
  Q : Matrix (Fin m ⊕ Fin m) (ι ⊕ ι) (LaurentCoeff n)
  hPQ : P * Q = 1
  hQP : Q * P = 1
  hP : (a.sum a.neg).comp P = HermitianForm.hyperbolic (1 : FreeAbelian n →* ℤˣ) k m
  hU : P.map (incl n) * U.1.val = zDiag n ι 1 * P.map (incl n)

namespace SectionData

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {a : HermitianForm (1 : FreeAbelian n →* ℤˣ) k ι}
  {b : HermitianForm (1 : FreeAbelian n →* ℤˣ) k κ}

theorem map_PQ (d : SectionData a m) : d.P.map (incl n) * d.Q.map (incl n) = 1 := by
  rw [← map_incl_mul, d.hPQ, map_incl_one]

theorem map_QP (d : SectionData a m) : d.Q.map (incl n) * d.P.map (incl n) = 1 := by
  rw [← map_incl_mul, d.hQP, map_incl_one]

theorem val_eq (d : SectionData a m) :
    d.U.1.val = d.Q.map (incl n) * zDiag n ι 1 * d.P.map (incl n) := by
  rw [Matrix.mul_assoc, ← d.hU, ← Matrix.mul_assoc, d.map_QP, Matrix.one_mul]

theorem val_inv (d : SectionData a m) :
    (d.U⁻¹).1.val = d.Q.map (incl n) * zDiag n ι (-1) * d.P.map (incl n) := by
  have hU : d.U.1.val * (d.U⁻¹).1.val = 1 := Units.mul_inv d.U.1
  have h : d.P.map (incl n) * (d.U⁻¹).1.val = zDiag n ι (-1) * d.P.map (incl n) := by
    have e : zDiag n ι (-1) * (d.P.map (incl n) * d.U.1.val) = d.P.map (incl n) := by
      rw [d.hU, ← Matrix.mul_assoc, zDiag_mul, neg_add_cancel, zDiag_zero, Matrix.one_mul]
    conv_lhs => rw [← e]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hU, Matrix.mul_one]
  rw [Matrix.mul_assoc, ← h, ← Matrix.mul_assoc, d.map_QP, Matrix.one_mul]

def ofBases (P : Matrix (ι ⊕ ι) (Fin m ⊕ Fin m) A) (Q : Matrix (Fin m ⊕ Fin m) (ι ⊕ ι) A)
    (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hP : (a.sum a.neg).comp P = HermitianForm.hyperbolic (1 : FreeAbelian n →* ℤˣ) k m) :
    SectionData a m := by
  have zPQ : P.map (incl n) * Q.map (incl n) = 1 := by
    rw [← map_incl_mul, hPQ, map_incl_one]
  have zQP : Q.map (incl n) * P.map (incl n) = 1 := by
    rw [← map_incl_mul, hQP, map_incl_one]
  have hmul (i j : ℤ) (h : i + j = 0) :
      (Q.map (incl n) * zDiag n ι i * P.map (incl n)) *
        (Q.map (incl n) * zDiag n ι j * P.map (incl n)) = 1 := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (P.map (incl n)), zPQ, Matrix.one_mul,
      ← Matrix.mul_assoc (zDiag n ι i), zDiag_mul, h, zDiag_zero, Matrix.one_mul, zQP]
  let U : GL (Fin m ⊕ Fin m) B :=
    ⟨Q.map (incl n) * zDiag n ι 1 * P.map (incl n),
      Q.map (incl n) * zDiag n ι (-1) * P.map (incl n), hmul 1 (-1) (add_neg_cancel 1),
      hmul (-1) 1 (neg_add_cancel 1)⟩
  have hU : P.map (incl n) * U.val = zDiag n ι 1 * P.map (incl n) := by
    change P.map (incl n) * (Q.map (incl n) * zDiag n ι 1 * P.map (incl n)) = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, zPQ, Matrix.one_mul]
  refine ⟨⟨U, (mem_unitaryGroup_iff_comp _ _).2 ?_,
    Novikov.Wall.simpleGL_freeAbelian U⟩, P, Q, hPQ, hQP, hP, hU⟩
  let ρ := untwisted (freeIncl n)
  set X := (a.sum a.neg).map ρ with hX
  have h1 : X.comp (P.map (incl n)) =
      HermitianForm.hyperbolic (1 : FreeAbelian (n + 1) →* ℤˣ) k m := by
    rw [hX, show P.map (incl n) = P.map ρ.ringHom from rfl, ← HermitianForm.map_comp_matrix, hP,
      HermitianForm.map_hyperbolic]
  have h2 : X.comp (zDiag n ι 1) = X := by
    rw [hX, HermitianForm.map_sum, HermitianForm.map_neg, sum_neg_comp_zDiag]
  have h3 : (HermitianForm.hyperbolic (1 : FreeAbelian (n + 1) →* ℤˣ) k m).comp
      (Q.map (incl n)) = X := by
    rw [← h1, HermitianForm.comp_comp, zPQ, HermitianForm.comp_one]
  change (HermitianForm.hyperbolic (1 : FreeAbelian (n + 1) →* ℤˣ) k m).comp
    (Q.map (incl n) * zDiag n ι 1 * P.map (incl n)) = _
  rw [← HermitianForm.comp_comp, ← HermitianForm.comp_comp, h3, h2, h1]

theorem mk_eq {m' : ℕ} (d : SectionData a m) (d' : SectionData a m') :
    OddLGroup.mk d.U = OddLGroup.mk d'.U := by
  have hCC : (d.Q * d'.P) * (d'.Q * d.P) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc d'.P, d'.hPQ, Matrix.one_mul, d.hQP]
  have hCC' : (d'.Q * d.P) * (d.Q * d'.P) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc d.P, d.hPQ, Matrix.one_mul, d'.hQP]
  obtain rfl : m = m' := by
    have h := card_eq_of_linearEquiv A (Matrix.toLin'OfInv hCC hCC')
    simp only [Fintype.card_sum, Fintype.card_fin] at h
    omega
  let C : GL (Fin m ⊕ Fin m) A := ⟨d.Q * d'.P, d'.Q * d.P, hCC, hCC'⟩
  have hC : C ∈ SU (1 : FreeAbelian n →* ℤˣ) k m := by
    refine ⟨(mem_unitaryGroup_iff_comp _ _).2 ?_, Novikov.Wall.simpleGL_freeAbelian C⟩
    change (HermitianForm.hyperbolic (1 : FreeAbelian n →* ℤˣ) k m).comp (d.Q * d'.P) = _
    have h : (HermitianForm.hyperbolic (1 : FreeAbelian n →* ℤˣ) k m).comp d.Q =
        a.sum a.neg := by
      rw [← d.hP, HermitianForm.comp_comp, d.hPQ, HermitianForm.comp_one]
    rw [← HermitianForm.comp_comp, h, d'.hP]
  let Cz := suMap (untwisted (freeIncl n)) k m ⟨C, hC⟩
  have hCz : Cz.1.val = d.Q.map (incl n) * d'.P.map (incl n) := map_incl_mul d.Q d'.P
  have h : d.U * Cz = Cz * d'.U := by
    refine Subtype.ext (Units.ext ?_)
    change d.U.1.val * Cz.1.val = Cz.1.val * d'.U.1.val
    have l : d.U.1.val * Cz.1.val =
        d.Q.map (incl n) * (zDiag n ι 1 * d'.P.map (incl n)) := by
      rw [hCz, d.val_eq]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (d.P.map (incl n)), d.map_PQ, Matrix.one_mul]
    rw [l, hCz, Matrix.mul_assoc, d'.hU]
  have h' := congrArg OddLGroup.mk h
  rw [OddLGroup.mk_mul', OddLGroup.mk_mul', add_comm (OddLGroup.mk Cz)] at h'
  exact add_right_cancel h'

def transport (d : SectionData a m) (K : Matrix κ ι A) (K' : Matrix ι κ A) (h : K * K' = 1)
    (h' : K' * K = 1) (hK : b.comp K = a) : SectionData b m where
  U := d.U
  P := fromBlocks K 0 0 K * d.P
  Q := d.Q * fromBlocks K' 0 0 K'
  hPQ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc d.P, d.hPQ, Matrix.one_mul, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, h, fromBlocks_one]
  hQP := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (fromBlocks K' 0 0 K'), fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, h', fromBlocks_one,
      Matrix.one_mul, d.hQP]
  hP := by
    rw [← HermitianForm.comp_comp, sum_comp_fromBlocks, neg_comp, hK, d.hP]
  hU := by
    have e : (fromBlocks K 0 0 K * d.P).map (incl n) =
        fromBlocks (K.map (incl n)) 0 0 (K.map (incl n)) * d.P.map (incl n) := by
      rw [map_incl_mul, fromBlocks_map, Matrix.map_zero _ (map_zero _)]
    rw [e, Matrix.mul_assoc, d.hU, ← Matrix.mul_assoc, zDiag_commute, Matrix.mul_assoc]

def reindex (d : SectionData a m) (e : ι ≃ κ) : SectionData (a.reindex e) m :=
  d.transport ((1 : Matrix ι ι A).submatrix e.symm id) ((1 : Matrix ι ι A).submatrix id e.symm)
    (by
      rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.one_mul, submatrix_one_equiv])
    (by
      rw [submatrix_mul_equiv, Matrix.one_mul, submatrix_id_id])
    (by
      have h := comp_submatrix (a.reindex e) (1 : Matrix ι ι A) e.symm (Equiv.refl ι)
      rw [Equiv.coe_refl] at h
      rw [h, HermitianForm.comp_one]
      obtain ⟨ψ, rfl⟩ := a.exists_ofMatrix
      rw [HermitianForm.ofMatrix_reindex, HermitianForm.ofMatrix_reindex, Equiv.refl_symm,
        HermitianForm.ofMatrix_reindex, submatrix_submatrix, Equiv.symm_symm]
      simp)

theorem hyperbolic_sum_reindex (r s : ℕ) :
    ((HermitianForm.hyperbolic (1 : FreeAbelian n →* ℤˣ) k r).sum
        (HermitianForm.hyperbolic (1 : FreeAbelian n →* ℤˣ) k s)).reindex
      ((Equiv.sumSumSumComm (Fin r) (Fin s) (Fin r) (Fin s)).symm.trans (sumIndex r s)) =
      HermitianForm.hyperbolic (1 : FreeAbelian n →* ℤˣ) k (r + s) := by
  rw [HermitianForm.hyperbolic, HermitianForm.hyperbolic, HermitianForm.hyperbolic,
    HermitianForm.ofMatrix_sum, HermitianForm.ofMatrix_reindex]
  refine congrArg _ (Matrix.ext fun x y => ?_)
  obtain ⟨x, rfl⟩ := ((Equiv.sumSumSumComm (Fin r) (Fin s) (Fin r) (Fin s)).symm.trans
    (sumIndex r s)).surjective x
  obtain ⟨y, rfl⟩ := ((Equiv.sumSumSumComm (Fin r) (Fin s) (Fin r) (Fin s)).symm.trans
    (sumIndex r s)).surjective y
  rw [submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rcases x with (x | x) | (x | x) <;> rcases y with (y | y) | (y | y) <;>
    simp [Equiv.sumSumSumComm, sumIndex, one_apply, Fin.ext_iff] <;> omega

def sum (d : SectionData a m) {l : ℕ} (e : SectionData b l) : SectionData (a.sum b) (m + l) := by
  let σ := Equiv.sumSumSumComm ι κ ι κ
  let J : Fin (m + l) ⊕ Fin (m + l) ≃ (Fin m ⊕ Fin m) ⊕ (Fin l ⊕ Fin l) :=
    (sumIndex m l).symm.trans (Equiv.sumSumSumComm (Fin m) (Fin l) (Fin m) (Fin l))
  let Pd := fromBlocks d.P 0 0 e.P
  let Qd := fromBlocks d.Q 0 0 e.Q
  have hPQd : Pd * Qd = 1 := by
    rw [fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, d.hPQ, e.hPQ, fromBlocks_one]
  have hQPd : Qd * Pd = 1 := by
    rw [fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, d.hQP, e.hQP, fromBlocks_one]
  have hsum : (a.sum b).sum (a.sum b).neg = ((a.sum a.neg).sum (b.sum b.neg)).reindex σ.symm := by
    refine HermitianForm.ext' (fun x y => ?_) fun x => ?_
    · change (_ + _) + -(_ + _) = (_ + -_) + (_ + -_)
      rw [neg_add, add_add_add_comm]
      rfl
    · change (_ + _) + -(_ + _) = (_ + -_) + (_ + -_)
      rw [neg_add, add_add_add_comm]
      rfl
  refine
    { U := sumSU d.U e.U
      P := Pd.submatrix σ J
      Q := Qd.submatrix J σ
      hPQ := by rw [submatrix_mul_equiv, hPQd, submatrix_one_equiv]
      hQP := by rw [submatrix_mul_equiv, hQPd, submatrix_one_equiv]
      hP := ?_
      hU := ?_ }
  · have h1 : ((a.sum b).sum (a.sum b).neg).reindex σ =
        (a.sum a.neg).sum (b.sum b.neg) := by
      rw [hsum]
      exact HermitianForm.reindex_symm_reindex _ σ
    rw [comp_submatrix, h1, sum_comp_fromBlocks, d.hP, e.hP]
    exact hyperbolic_sum_reindex m l
  · have hV : (sumSU d.U e.U).1.val = (fromBlocks d.U.1.val 0 0 e.U.1.val).submatrix J J := by
      have h := val_sumSU d.U e.U
      have hb : blockSum d.U.1.val e.U.1.val = (fromBlocks d.U.1.val 0 0 e.U.1.val).submatrix
          (Equiv.sumSumSumComm (Fin m) (Fin l) (Fin m) (Fin l))
          (Equiv.sumSumSumComm (Fin m) (Fin l) (Fin m) (Fin l)) := by
        refine Matrix.ext fun x y => ?_
        rcases x with (x | x) | (x | x) <;> rcases y with (y | y) | (y | y) <;> rfl
      rw [hb] at h
      refine Matrix.ext fun x y => ?_
      have e' := congrFun (congrFun h ((sumIndex m l).symm x)) ((sumIndex m l).symm y)
      rw [submatrix_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at e'
      exact e'
    have hD : (fromBlocks (zDiag n ι 1) 0 0 (zDiag n κ 1)).submatrix σ σ =
        zDiag n (ι ⊕ κ) 1 := by
      refine Matrix.ext fun x y => ?_
      rcases x with (x | x) | (x | x) <;> rcases y with (y | y) | (y | y) <;>
        simp [σ, zDiag, Equiv.sumSumSumComm, one_apply]
    have hm : fromBlocks d.P 0 0 e.P = Pd := rfl
    have hz : Pd.map (incl n) * fromBlocks d.U.1.val 0 0 e.U.1.val =
        fromBlocks (zDiag n ι 1) 0 0 (zDiag n κ 1) * Pd.map (incl n) := by
      rw [show Pd.map (incl n) = fromBlocks (d.P.map (incl n)) 0 0 (e.P.map (incl n)) by
        rw [← hm, fromBlocks_map, Matrix.map_zero _ (map_zero _),
          Matrix.map_zero _ (map_zero _)], fromBlocks_multiply, fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, d.hU, e.hU]
    rw [hV, ← submatrix_map, submatrix_mul_equiv, hz, ← hD, submatrix_mul_equiv]

end SectionData

theorem exists_sectionData (a : SimpleHermitianForm (1 : FreeAbelian n →* ℤˣ) k) :
    Nonempty (SectionData a.form a.rank) := by
  obtain ⟨e, P, _, h⟩ := (HermitianForm.isIsometric_iff _ _).1
    (HermitianForm.exists_isIsometric_sum_neg a.isNonsingular).symm
  have h1 : P.val * (P⁻¹).val = 1 := Units.mul_inv P
  have h2 : (P⁻¹).val * P.val = 1 := Units.inv_mul P
  refine ⟨SectionData.ofBases (P.val.submatrix id e) ((P⁻¹).val.submatrix e id) ?_ ?_ ?_⟩
  · rw [submatrix_mul_equiv, h1, submatrix_id_id]
  · rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, h2, submatrix_one_equiv]
  · have hc := comp_submatrix (a.form.sum a.form.neg) P.val (Equiv.refl _) e
    rw [Equiv.coe_refl] at hc
    have hr : (a.form.sum a.form.neg).reindex (Equiv.refl _) = a.form.sum a.form.neg :=
      HermitianForm.ext' (fun _ _ => rfl) fun _ => rfl
    rw [hc, hr, h]
    exact HermitianForm.reindex_symm_reindex _ e.symm

def sectionData (a : SimpleHermitianForm (1 : FreeAbelian n →* ℤˣ) k) :
    SectionData a.form a.rank :=
  Classical.choice (exists_sectionData a)

theorem exists_sectionData_hyperbolic (n k r : ℕ) :
    ∃ d : SectionData (HermitianForm.hyperbolic (1 : FreeAbelian n →* ℤˣ) k r) (r + r),
      OddLGroup.mk d.U = 0 := by
  set h := HermitianForm.hyperbolic (1 : FreeAbelian n →* ℤˣ) k r with hh
  set K : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) (LaurentCoeff n) := fromBlocks 1 0 0 (-1)
    with hK
  have hKK : K * K = 1 := by
    rw [hK, fromBlocks_multiply]
    simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one, Matrix.mul_neg,
      _root_.neg_neg, _root_.neg_zero, fromBlocks_one]
  have hneg : h.comp K = h.neg := by
    rw [hh, HermitianForm.hyperbolic, HermitianForm.ofMatrix_comp, HermitianForm.neg_ofMatrix]
    refine congrArg _ ?_
    rw [hK, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_neg]
    simp
  set E := fromBlocks (1 : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) (LaurentCoeff n)) 0 0 K with hE
  have hEE : E * E = 1 := by
    rw [hE, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one, hKK,
      fromBlocks_one]
  set J : Fin (r + r) ⊕ Fin (r + r) ≃ (Fin r ⊕ Fin r) ⊕ (Fin r ⊕ Fin r) :=
    (sumIndex r r).symm.trans (Equiv.sumSumSumComm (Fin r) (Fin r) (Fin r) (Fin r)) with hJ
  have hform : (h.sum h.neg).comp E = h.sum h := by
    have e : h.neg.comp K = h := by
      rw [neg_comp, hneg, neg_neg_form]
    rw [hE, sum_comp_fromBlocks, HermitianForm.comp_one, e]
  have hP : (h.sum h.neg).comp (E.submatrix id J) =
      HermitianForm.hyperbolic (1 : FreeAbelian n →* ℤˣ) k (r + r) := by
    have hc := comp_submatrix (h.sum h.neg) E (Equiv.refl _) J
    rw [Equiv.coe_refl] at hc
    have hr : (h.sum h.neg).reindex (Equiv.refl _) = h.sum h.neg :=
      HermitianForm.ext' (fun _ _ => rfl) fun _ => rfl
    rw [hc, hr, hform, ← SectionData.hyperbolic_sum_reindex r r]
    have e : J.symm =
        (Equiv.sumSumSumComm (Fin r) (Fin r) (Fin r) (Fin r)).symm.trans (sumIndex r r) := by
      rw [hJ, Equiv.symm_trans, Equiv.symm_symm]
    rw [e]
  refine ⟨SectionData.ofBases (E.submatrix id J) (E.submatrix J id)
    (by rw [submatrix_mul_equiv, hEE, submatrix_id_id])
    (by rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, hEE, submatrix_one_equiv]) hP, ?_⟩
  set d := SectionData.ofBases (a := h) (E.submatrix id J) (E.submatrix J id)
    (by rw [submatrix_mul_equiv, hEE, submatrix_id_id])
    (by rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, hEE, submatrix_one_equiv]) hP with hd
  have hval : d.U.1.val = (zDiag n (Fin r ⊕ Fin r) 1).submatrix J J := by
    have zEE : E.map (incl n) * E.map (incl n) = 1 := by
      rw [← map_incl_mul, hEE, map_incl_one]
    have hcomm : zDiag n (Fin r ⊕ Fin r) 1 * E.map (incl n) =
        E.map (incl n) * zDiag n (Fin r ⊕ Fin r) 1 := by
      rw [hE, fromBlocks_map, Matrix.map_zero _ (map_zero _), map_incl_one, zDiag,
        fromBlocks_multiply, fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one,
        Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, smul_zero]
    rw [d.val_eq]
    change (E.submatrix J id).map (incl n) * zDiag n (Fin r ⊕ Fin r) 1 *
      (E.submatrix id J).map (incl n) = _
    rw [← submatrix_map, ← submatrix_map]
    have e : (E.map (incl n)).submatrix J id * zDiag n (Fin r ⊕ Fin r) 1 *
        (E.map (incl n)).submatrix id J =
        (E.map (incl n) * zDiag n (Fin r ⊕ Fin r) 1 * E.map (incl n)).submatrix J J := by
      rw [submatrix_mul _ _ J id J Function.bijective_id,
        submatrix_mul _ _ J id id Function.bijective_id, submatrix_id_id]
    rw [e, ← hcomm, Matrix.mul_assoc, zEE, Matrix.mul_one]
  have hTU : d.U ∈ TU (1 : FreeAbelian (n + 1) →* ℤˣ) k (r + r) := by
    have h0 : d.U.1.val.toBlocks₂₁ = 0 := by
      refine Matrix.ext fun i j => ?_
      change d.U.1.val (.inr i) (.inl j) = 0
      rw [hval, submatrix_apply]
      obtain ⟨i, rfl⟩ := (finSumFinEquiv : Fin r ⊕ Fin r ≃ Fin (r + r)).surjective i
      obtain ⟨j, rfl⟩ := (finSumFinEquiv : Fin r ⊕ Fin r ≃ Fin (r + r)).surjective j
      have hi (i : Fin r ⊕ Fin r) : J (.inr (finSumFinEquiv i)) =
          Equiv.sumSumSumComm (Fin r) (Fin r) (Fin r) (Fin r) (.inr i) := by
        rw [hJ, Equiv.trans_apply]
        exact congrArg _ ((sumIndex r r).symm_apply_eq.2 rfl)
      have hj (i : Fin r ⊕ Fin r) : J (.inl (finSumFinEquiv i)) =
          Equiv.sumSumSumComm (Fin r) (Fin r) (Fin r) (Fin r) (.inl i) := by
        rw [hJ, Equiv.trans_apply]
        exact congrArg _ ((sumIndex r r).symm_apply_eq.2 rfl)
      rw [hi, hj]
      rcases i with i | i <;> rcases j with j | j <;>
        simp [zDiag, Equiv.sumSumSumComm]
    have h1 : (d.U.1.val.toBlocks₂₂)ᴴ * d.U.1.val.toBlocks₁₁ = 1 := by
      have h := congrArg (fun M : Matrix (Fin (r + r) ⊕ Fin (r + r)) (Fin (r + r) ⊕ Fin (r + r))
        (LaurentCoeff (n + 1)) => M.toBlocks₁₁) (Units.inv_mul d.U.1)
      change ((d.U⁻¹).1.val * d.U.1.val).toBlocks₁₁ =
        (1 : Matrix (Fin (r + r) ⊕ Fin (r + r)) (Fin (r + r) ⊕ Fin (r + r))
          (LaurentCoeff (n + 1))).toBlocks₁₁ at h
      rw [val_inv_eq, ← fromBlocks_one, toBlocks_fromBlocks₁₁] at h
      conv_lhs at h => rw [← fromBlocks_toBlocks d.U.1.val, h0]
      simpa only [fromBlocks_multiply, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
        toBlocks_fromBlocks₂₂, Matrix.mul_zero, add_zero] using h
    exact ⟨h0, ⟨d.U.1.val.toBlocks₁₁, (d.U.1.val.toBlocks₂₂)ᴴ, mul_eq_one_comm.1 h1, h1⟩,
      Novikov.Wall.simpleGL_freeAbelian _, rfl⟩
  unfold OddLGroup.mk
  rw [(QuotientGroup.eq_one_iff _).2 (StableSU.of_TU_mem_RU hTU)]
  rfl

def sectionClass (a : SimpleHermitianForm (1 : FreeAbelian n →* ℤˣ) k) :
    OddLGroup (1 : FreeAbelian (n + 1) →* ℤˣ) k :=
  OddLGroup.mk (sectionData a).U

theorem sectionClass_eq {m : ℕ} (a : SimpleHermitianForm (1 : FreeAbelian n →* ℤˣ) k)
    (d : SectionData a.form m) : sectionClass a = OddLGroup.mk d.U :=
  (sectionData a).mk_eq d

theorem sectionClass_congr {a b : SimpleHermitianForm (1 : FreeAbelian n →* ℤˣ) k}
    (h : IsStablyIsometric a b) : sectionClass a = sectionClass b := by
  obtain ⟨r, s, h⟩ := h
  obtain ⟨e, P, _, h⟩ := (HermitianForm.isIsometric_iff _ _).1 h
  obtain ⟨hr, hr0⟩ := exists_sectionData_hyperbolic n k r
  obtain ⟨hs, hs0⟩ := exists_sectionData_hyperbolic n k s
  have hK : (b.form.sum (HermitianForm.hyperbolic _ k s)).comp (P.val.submatrix id e) =
      a.form.sum (HermitianForm.hyperbolic _ k r) := by
    have hc := comp_submatrix (b.form.sum (HermitianForm.hyperbolic _ k s)) P.val
      (Equiv.refl _) e
    rw [Equiv.coe_refl] at hc
    have hr' : (b.form.sum (HermitianForm.hyperbolic _ k s)).reindex (Equiv.refl _) =
        b.form.sum (HermitianForm.hyperbolic _ k s) :=
      HermitianForm.ext' (fun _ _ => rfl) fun _ => rfl
    rw [hc, hr', h]
    exact HermitianForm.reindex_symm_reindex _ e.symm
  have h1 : P.val * (P⁻¹).val = 1 := Units.mul_inv P
  have h2 : (P⁻¹).val * P.val = 1 := Units.inv_mul P
  have key := (((sectionData a).sum hr).transport (P.val.submatrix id e)
    ((P⁻¹).val.submatrix e id) (by rw [submatrix_mul_equiv, h1, submatrix_id_id])
    (by rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, h2, submatrix_one_equiv])
    hK).mk_eq ((sectionData b).sum hs)
  change OddLGroup.mk (sumSU (sectionData a).U hr.U) =
    OddLGroup.mk (sumSU (sectionData b).U hs.U) at key
  rwa [OddLGroup.mk_sumSU, OddLGroup.mk_sumSU, hr0, hs0, add_zero, add_zero] at key

theorem sectionClass_add (a b : SimpleHermitianForm (1 : FreeAbelian n →* ℤˣ) k) :
    sectionClass (a.add b) = sectionClass a + sectionClass b := by
  have h := sectionClass_eq (a.add b)
    (((sectionData a).sum (sectionData b)).reindex finSumFinEquiv)
  rw [h]
  exact OddLGroup.mk_sumSU _ _

end Data

def residueSection (n k : ℕ) :
    EvenLGroup (1 : FreeAbelian n →* ℤˣ) k →+ OddLGroup (1 : FreeAbelian (n + 1) →* ℤˣ) k :=
  AddMonoidHom.mk' (Quot.lift sectionClass fun _ _ h => sectionClass_congr h) fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact sectionClass_add a b

theorem exists_residueSection_data {n k : ℕ}
    (a : SimpleHermitianForm (1 : FreeAbelian n →* ℤˣ) k) :
    ∃ (U : SU (1 : FreeAbelian (n + 1) →* ℤˣ) k a.rank)
      (P : Matrix (Fin a.rank ⊕ Fin a.rank) (Fin a.rank ⊕ Fin a.rank) (LaurentCoeff n))
      (Q : Matrix (Fin a.rank ⊕ Fin a.rank) (Fin a.rank ⊕ Fin a.rank) (LaurentCoeff n)),
      P * Q = 1 ∧ Q * P = 1 ∧
      (a.form.sum a.form.neg).comp P =
        HermitianForm.hyperbolic (1 : FreeAbelian n →* ℤˣ) k a.rank ∧
      P.map (incl n) * U.1.val = fromBlocks 1 0 0 (zMon n 1 • 1) * P.map (incl n) :=
  let d := sectionData a
  ⟨d.U, d.P, d.Q, d.hPQ, d.hQP, d.hP, d.hU⟩

theorem residueSection_mk {n k m : ℕ} (a : SimpleHermitianForm (1 : FreeAbelian n →* ℤˣ) k)
    (U : SU (1 : FreeAbelian (n + 1) →* ℤˣ) k m)
    (P : Matrix (Fin a.rank ⊕ Fin a.rank) (Fin m ⊕ Fin m) (LaurentCoeff n))
    (Q : Matrix (Fin m ⊕ Fin m) (Fin a.rank ⊕ Fin a.rank) (LaurentCoeff n))
    (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hP : (a.form.sum a.form.neg).comp P =
      HermitianForm.hyperbolic (1 : FreeAbelian n →* ℤˣ) k m)
    (hU : P.map (incl n) * U.1.val = fromBlocks 1 0 0 (zMon n 1 • 1) * P.map (incl n)) :
    residueSection n k (EvenLGroup.mk a) = OddLGroup.mk U :=
  sectionClass_eq a ⟨U, P, Q, hPQ, hQP, hP, hU⟩

theorem residueSection_map {n m : ℕ} (k : ℕ) (f : FreeAbelian n →* FreeAbelian m)
    (x : EvenLGroup (1 : FreeAbelian n →* ℤˣ) k) :
    residueSection m k (EvenLGroup.map (untwisted f) x) =
      OddLGroup.map (untwisted (freeStabilize f)) (residueSection n k x) := by
  induction x using Quot.ind with | _ a =>
  change residueSection m k (EvenLGroup.map (untwisted f) (EvenLGroup.mk a)) =
    OddLGroup.map (untwisted (freeStabilize f)) (OddLGroup.mk (sectionData a).U)
  set d := sectionData a
  set F := untwisted (freeStabilize f)
  rw [EvenLGroup.map_mk, OddLGroup.map_mk]
  have hF (x : LaurentCoeff n) : F.ringHom (incl n x) = incl m ((untwisted f).ringHom x) := by
    induction x using laurent_induction with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | single g c =>
      rw [incl_monomial, ringHom_monomial, ringHom_monomial, incl_monomial,
        freeStabilize_freeIncl]
  have hz : F.ringHom (zMon n 1) = zMon m 1 := by
    rw [zMon, ringHom_monomial, freeStabilize_freeVar, zMon]
  have hmap (M : Matrix (Fin a.rank ⊕ Fin a.rank) (Fin a.rank ⊕ Fin a.rank) (LaurentCoeff n)) :
      (M.map (untwisted f).ringHom).map (incl m) = (M.map (incl n)).map F.ringHom := by
    refine Matrix.ext fun i j => ?_
    exact (hF (M i j)).symm
  refine residueSection_mk (a.map (untwisted f)) (suMap F k a.rank d.U)
    (d.P.map (untwisted f).ringHom) (d.Q.map (untwisted f).ringHom) ?_ ?_ ?_ ?_
  · exact Matrix.map_mul.symm.trans ((congrArg (fun M => Matrix.map M (untwisted f).ringHom)
      d.hPQ).trans (Matrix.map_one _ (map_zero _) (map_one _)))
  · exact Matrix.map_mul.symm.trans ((congrArg (fun M => Matrix.map M (untwisted f).ringHom)
      d.hQP).trans (Matrix.map_one _ (map_zero _) (map_one _)))
  · change ((a.form.map (untwisted f)).sum (a.form.map (untwisted f)).neg).comp
      (d.P.map (untwisted f).ringHom) = _
    rw [← HermitianForm.map_neg, ← HermitianForm.map_sum, ← HermitianForm.map_comp_matrix, d.hP]
    exact HermitianForm.map_hyperbolic _ _
  · change (d.P.map (untwisted f).ringHom).map (incl m) * d.U.1.val.map F.ringHom =
      zDiag m (Fin a.rank) 1 * (d.P.map (untwisted f).ringHom).map (incl m)
    have hD : (zDiag n (Fin a.rank) 1).map F.ringHom = zDiag m (Fin a.rank) 1 := by
      have e : (zMon n 1 • (1 : Matrix (Fin a.rank) (Fin a.rank) (LaurentCoeff (n + 1)))).map
          F.ringHom = zMon m 1 • 1 := by
        rw [Matrix.map_smul' _ _ _ (map_mul _), hz, Matrix.map_one _ (map_zero _) (map_one _)]
      rw [zDiag, zDiag, fromBlocks_map, e, Matrix.map_one _ (map_zero _) (map_one _),
        Matrix.map_zero _ (map_zero _)]
    rw [hmap, ← Matrix.map_mul, d.hU, Matrix.map_mul, hD]

theorem residueOdd_residueSection (n k : ℕ) (x : EvenLGroup (1 : FreeAbelian n →* ℤˣ) k) :
    residueOdd n k (residueSection n k x) = x := by
  induction x using Quot.ind with | _ a =>
  change residueOdd n k (OddLGroup.mk (sectionData a).U) = EvenLGroup.mk a
  set d := sectionData a
  have coef_mulVec {I J : Type} [Fintype J] (M : Matrix I J (LaurentCoeff n))
      (y : J → LaurentCoeff (n + 1)) (j : ℤ) (i : I) :
      coef n j ((M.map (incl n) *ᵥ y) i) = (M *ᵥ fun t => coef n j (y t)) i := by
    change coef n j (∑ t, incl n (M i t) * y t) = ∑ t, M i t * coef n j (y t)
    rw [map_sum]
    exact Finset.sum_congr rfl fun t _ => coef_incl_mul _ _ _
  have degGE {I J : Type} [Fintype J] (M : Matrix I J (LaurentCoeff n))
      (y : J → LaurentCoeff (n + 1)) (N : ℤ) (h : HasDegreeGE N y) :
      HasDegreeGE N (M.map (incl n) *ᵥ y) := fun i j hj => by
    rw [coef_mulVec, show (fun t => coef n j (y t)) = 0 from funext fun t => h t j hj,
      mulVec_zero]
    rfl
  have degLT {I J : Type} [Fintype J] (M : Matrix I J (LaurentCoeff n))
      (y : J → LaurentCoeff (n + 1)) (N : ℤ) (h : HasDegreeLT N y) :
      HasDegreeLT N (M.map (incl n) *ᵥ y) := fun i j hj => by
    rw [coef_mulVec, show (fun t => coef n j (y t)) = 0 from funext fun t => h t j hj,
      mulVec_zero]
    rfl
  have hD (y : Fin a.rank ⊕ Fin a.rank → LaurentCoeff (n + 1)) :
      zDiag n (Fin a.rank) (-1) *ᵥ y =
        Sum.elim (y ∘ Sum.inl) (fun i => zMon n (-1) * y (.inr i)) := by
    rw [zDiag, fromBlocks_mulVec, one_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add,
      smul_mulVec, one_mulVec]
    rfl
  have hUinv (v : Fin a.rank ⊕ Fin a.rank → LaurentCoeff (n + 1)) :
      (d.U⁻¹).1.val *ᵥ v = d.Q.map (incl n) *ᵥ
        (zDiag n (Fin a.rank) (-1) *ᵥ (d.P.map (incl n) *ᵥ v)) := by
    rw [d.val_inv, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  have hPinv (v : Fin a.rank ⊕ Fin a.rank → LaurentCoeff (n + 1)) :
      d.P.map (incl n) *ᵥ (d.Q.map (incl n) *ᵥ v) = v := by
    rw [mulVec_mulVec, d.map_PQ, one_mulVec]
  have hQinv (v : Fin a.rank ⊕ Fin a.rank → LaurentCoeff (n + 1)) :
      d.Q.map (incl n) *ᵥ (d.P.map (incl n) *ᵥ v) = v := by
    rw [mulVec_mulVec, d.map_QP, one_mulVec]
  let c (u : Fin a.rank → LaurentCoeff n) : Fin a.rank ⊕ Fin a.rank → LaurentCoeff (n + 1) :=
    Sum.elim (fun i => incl n (u i)) 0
  have hc_add (u v : Fin a.rank → LaurentCoeff n) : c (u + v) = c u + c v := by
    funext i
    rcases i with i | i
    · exact map_add (incl n) _ _
    · exact (add_zero (0 : LaurentCoeff (n + 1))).symm
  let g : (Fin a.rank → LaurentCoeff n) →+ (Fin a.rank ⊕ Fin a.rank → LaurentCoeff (n + 1)) :=
    AddMonoidHom.mk' (fun u => d.Q.map (incl n) *ᵥ c u) fun u v => by
      rw [hc_add, mulVec_add]
  have hg (u : Fin a.rank → LaurentCoeff n) : g u = d.Q.map (incl n) *ᵥ c u := rfl
  have hPg (u : Fin a.rank → LaurentCoeff n) : d.P.map (incl n) *ᵥ g u = c u := by
    rw [hg, hPinv]
  have cGE (u : Fin a.rank → LaurentCoeff n) : HasDegreeGE 0 (c u) := fun i j hj => by
    rcases i with i | i
    · exact (coef_incl j (u i)).trans (ite_eq_right hj.ne)
    · exact map_zero (coef n j)
  have cLT (u : Fin a.rank → LaurentCoeff n) : HasDegreeLT 1 (c u) := fun i j hj => by
    rcases i with i | i
    · exact (coef_incl j (u i)).trans (ite_eq_right (by omega))
    · exact map_zero (coef n j)
  have hN (v : Fin a.rank ⊕ Fin a.rank → LaurentCoeff (n + 1)) (hv : HasDegreeGE 1 v) :
      HasDegreeGE 0 ((d.U⁻¹).1.val *ᵥ v) := by
    rw [hUinv]
    refine degGE _ _ _ ?_
    have h := degGE d.P v 1 hv
    rw [hD]
    intro i j hj
    rcases i with i | i
    · exact h (.inl i) j (by omega)
    · change coef n j (zMon n (-1) * _) = 0
      rw [coef_zMon_mul]
      exact h (.inr i) _ (by omega)
  refine residueOdd_mk d.U 1 hN a g (fun r v => ?_) (fun u v huv => ?_) (fun x => ?_)
    (fun u v => ?_) (fun v ν hν => ?_)
  · rw [hg, hg, ← mulVec_smul]
    refine congrArg _ (funext fun i => ?_)
    rcases i with i | i
    · exact map_mul (incl n) _ _
    · exact (mul_zero (incl n r)).symm
  · have h := congrArg (fun y => d.P.map (incl n) *ᵥ y) huv
    simp only [hPg] at h
    exact funext fun i => incl_injective (congrFun h (.inl i))
  · constructor
    · rintro ⟨u, rfl⟩
      have h : (d.U⁻¹).1.val *ᵥ g u = g u := by
        rw [hUinv, hPg, hD]
        refine congrArg _ (funext fun i => ?_)
        rcases i with i | i
        · rfl
        · exact mul_zero (zMon n (-1))
      rw [h]
      exact ⟨degGE _ _ _ (cGE u), degLT _ _ _ (cLT u)⟩
    · rintro ⟨h0, h1⟩
      set y := d.P.map (incl n) *ᵥ x with hy
      have hy0 : HasDegreeGE 0 (zDiag n (Fin a.rank) (-1) *ᵥ y) := by
        have h := degGE d.P _ 0 h0
        rwa [hUinv, hPinv] at h
      rw [hD] at hy0
      have hy1 : HasDegreeLT 1 y := degLT d.P x 1 h1
      have hr (i : Fin a.rank) : y (.inr i) = 0 := by
        refine laurent_ext fun j => ?_
        rw [map_zero]
        by_cases hj : 1 ≤ j
        · exact hy1 (.inr i) j hj
        · have h : coef n (j - 1) (zMon n (-1) * y (.inr i)) = 0 := hy0 (.inr i) (j - 1) (by omega)
          rwa [coef_zMon_mul, show j - 1 - -1 = j by ring] at h
      have hl (i : Fin a.rank) : y (.inl i) = incl n (coef n 0 (y (.inl i))) := by
        refine laurent_ext fun j => ?_
        rw [coef_incl]
        split_ifs with hj
        · rw [hj]
        · rcases lt_or_gt_of_ne hj with hj | hj
          · exact hy0 (.inl i) j hj
          · exact hy1 (.inl i) j (by omega)
      refine ⟨fun i => coef n 0 (y (.inl i)), ?_⟩
      have h : c (fun i => coef n 0 (y (.inl i))) = y := by
        funext i
        rcases i with i | i
        · exact (hl i).symm
        · exact (hr i).symm
      rw [hg, h, hy, hQinv]
  · have hH : HermitianForm.hyperbolic (1 : FreeAbelian (n + 1) →* ℤˣ) k a.rank =
        ((a.form.sum a.form.neg).map (untwisted (freeIncl n))).comp (d.P.map (incl n)) := by
      rw [show d.P.map (incl n) = d.P.map (untwisted (freeIncl n)).ringHom from rfl,
        ← HermitianForm.map_comp_matrix, d.hP, HermitianForm.map_hyperbolic]
    rw [hH]
    change _ = coef n 0 (((a.form.sum a.form.neg).map (untwisted (freeIncl n))).pairing
      (d.P.map (incl n) *ᵥ g u) (d.P.map (incl n) *ᵥ g v))
    rw [hPg, hPg, HermitianForm.map_sum, HermitianForm.map_neg]
    change _ = coef n 0 ((a.form.map (untwisted (freeIncl n))).pairing
        ((untwisted (freeIncl n)).ringHom ∘ u) ((untwisted (freeIncl n)).ringHom ∘ v) +
      -(a.form.map (untwisted (freeIncl n))).pairing 0 0)
    rw [map_pairing, HermitianForm.pairing_zero_left, _root_.neg_zero, add_zero]
    exact ((coef_incl 0 _).trans (ite_eq_left rfl)).symm
  · have hH : HermitianForm.hyperbolic (1 : FreeAbelian (n + 1) →* ℤˣ) k a.rank =
        ((a.form.sum a.form.neg).map (untwisted (freeIncl n))).comp (d.P.map (incl n)) := by
      rw [show d.P.map (incl n) = d.P.map (untwisted (freeIncl n)).ringHom from rfl,
        ← HermitianForm.map_comp_matrix, d.hP, HermitianForm.map_hyperbolic]
    obtain ⟨ν₀, hν₀⟩ := QuotientAddGroup.mk'_surjective
      (formRelations (1 : FreeAbelian n →* ℤˣ) k) (a.form.selfInt v)
    have e : a.form.selfInt v = QuadraticQuotient.mk ν₀ := hν₀.symm
    rw [e]
    rw [hH] at hν
    change _ = ((a.form.sum a.form.neg).map (untwisted (freeIncl n))).selfInt
      (d.P.map (incl n) *ᵥ g v) at hν
    rw [hPg, HermitianForm.map_sum, HermitianForm.map_neg] at hν
    change _ = (a.form.map (untwisted (freeIncl n))).selfInt
        ((untwisted (freeIncl n)).ringHom ∘ v) +
      -(a.form.map (untwisted (freeIncl n))).selfInt 0 at hν
    rw [map_selfInt _ _ _ _ e, HermitianForm.selfInt_zero, _root_.neg_zero, add_zero] at hν
    obtain ⟨χ, hχ⟩ := (QuotientAddGroup.eq_iff_sub_mem.1 hν :
      ν - incl n ν₀ ∈ formRelations (1 : FreeAbelian (n + 1) →* ℤˣ) k)
    refine (QuotientAddGroup.eq_iff_sub_mem.2 (?_ :
      coef n 0 ν - ν₀ ∈ formRelations (1 : FreeAbelian n →* ℤˣ) k)).symm
    refine ⟨coef n 0 χ, ?_⟩
    change χ - sign k • star χ = _ at hχ
    change coef n 0 χ - sign k • star (coef n 0 χ) = coef n 0 ν - ν₀
    have h := congrArg (coef n 0) hχ
    rw [map_sub, map_sub, map_zsmul, coef_star, _root_.neg_zero] at h
    rw [h, coef_incl, ite_eq_left rfl]

end Novikov.WallSurgery.Tori
