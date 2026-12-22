module

public import Novikov.WallSurgery.Tori.Laurent.OddResidueHom
public import Novikov.WallSurgery.Tori.Laurent.Transfer

@[expose] public section

noncomputable section

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.Wall
open Matrix
open scoped Matrix

variable {n k : ℕ}

theorem projClass_matrixRep {m d : ℕ} (ρ : MatrixRep n m d) {I : Type} [Fintype I] [DecidableEq I]
    {ψ e : Matrix I I (LaurentCoeff n)} (he : e * e = e) (h : IsNonsingularProjective k ψ e) :
    ρ.evenMap k (projClass k ψ e) = projClass k (ρ.mat ψ) (ρ.mat e) := by
  have he' : ρ.mat e * ρ.mat e = ρ.mat e := by rw [← ρ.mat_mul, he]
  have hs (M : Matrix I I (LaurentCoeff n)) : ρ.mat (symm k M) = symm k (ρ.mat M) := by
    rw [symm, symm, ρ.mat_add, ρ.mat_zsmul, ρ.mat_conjTranspose]
  have h' : IsNonsingularProjective k (ρ.mat ψ) (ρ.mat e) := by
    obtain ⟨θ, h1, h2, h3, h4⟩ := h
    refine ⟨ρ.mat θ, ?_, ?_, ?_, ?_⟩
    · rw [← ρ.mat_mul, h1]
    · rw [← ρ.mat_conjTranspose, ← ρ.mat_mul, h2]
    · rw [← ρ.mat_conjTranspose, ← hs, ← ρ.mat_mul, ← ρ.mat_mul, ← ρ.mat_mul, h3]
    · rw [← ρ.mat_conjTranspose, ← hs, ← ρ.mat_mul, ← ρ.mat_mul, ← ρ.mat_mul, h4]
  obtain ⟨s, hs'⟩ := exists_frame_double (n := n) he
  obtain ⟨F⟩ := hs' s le_rfl
  set E : (I × Fin d) ⊕ (Fin (s * d) ⊕ Fin (s * d)) ≃ (I ⊕ (Fin s ⊕ Fin s)) × Fin d :=
    ((Equiv.refl _).sumCongr (planeIndex s d).symm).trans (Equiv.sumProdDistrib _ _ _).symm
    with hE
  have hcomp : (Equiv.sumProdDistrib I (Fin s ⊕ Fin s) (Fin d)) ∘ E =
      (Equiv.refl (I × Fin d)).sumCongr (planeIndex s d).symm :=
    funext fun x => (Equiv.sumProdDistrib I (Fin s ⊕ Fin s) (Fin d)).apply_symm_apply _
  have mid (X : Matrix I I (LaurentCoeff n))
      (Y : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) (LaurentCoeff n)) :
      (ρ.mat (fromBlocks X 0 0 Y)).submatrix E E =
        fromBlocks (ρ.mat X) 0 0
          ((ρ.mat Y).submatrix (planeIndex s d).symm (planeIndex s d).symm) := by
    rw [ρ.mat_fromBlocks, ρ.mat_zero, ρ.mat_zero, submatrix_submatrix, hcomp]
    refine Matrix.ext fun x y => ?_
    rcases x with x | x <;> rcases y with y | y <;> rfl
  have VU : (ρ.mat F.V).submatrix finProdFinEquiv.symm E *
      (ρ.mat F.U).submatrix E finProdFinEquiv.symm = 1 := by
    rw [submatrix_mul_equiv, ← ρ.mat_mul, F.VU, ρ.mat_one, submatrix_one_equiv]
  have UV : (ρ.mat F.U).submatrix E finProdFinEquiv.symm *
      (ρ.mat F.V).submatrix finProdFinEquiv.symm E = Matrix.fromBlocks (ρ.mat e) 0 0 1 := by
    rw [submatrix_mul_equiv, ← ρ.mat_mul, F.UV, mid, ρ.mat_one, submatrix_one_equiv]
  set G : IdempotentFrame (ρ.mat e) (Fin (s * d) ⊕ Fin (s * d)) :=
    ⟨F.t * d, (ρ.mat F.U).submatrix E finProdFinEquiv.symm,
      (ρ.mat F.V).submatrix finProdFinEquiv.symm E, VU, UV⟩
  rw [projClass_eq he h F, projClass_eq he' h' G, MatrixRep.evenMap_mk]
  refine congrArg EvenLGroup.mk (simpleHermitianForm_eq
    (ρ.simple ⟨F.t, _, frameMatrix_isNonsingular h F⟩) _ (frameMatrix_isNonsingular h' G) ?_).symm
  change _ = (ρ.form (HermitianForm.ofMatrix k (frameMatrix ψ F))).reindex finProdFinEquiv
  rw [MatrixRep.form_ofMatrix, HermitianForm.ofMatrix_reindex]
  refine congrArg _ ?_
  have hh : (ρ.mat (hyp n s)).submatrix (planeIndex s d).symm (planeIndex s d).symm =
      hyp m (s * d) := by
    have h0 := ρ.mat_scalarBlocks s 0 1 0 0
    simp only [zero_smul, one_smul] at h0
    change (ρ.mat (fromBlocks 0 1 0 0)).submatrix _ _ = fromBlocks 0 1 0 0
    rw [h0, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]
  have hm : Matrix.fromBlocks (ρ.mat ψ) 0 0 (hyp m (s * d)) =
      (ρ.mat (fromBlocks ψ 0 0 (hyp n s))).submatrix E E := by
    rw [mid, hh]
  change ((ρ.mat F.U).submatrix E finProdFinEquiv.symm)ᴴ *
    Matrix.fromBlocks (ρ.mat ψ) 0 0 (hyp m (s * d)) *
      (ρ.mat F.U).submatrix E finProdFinEquiv.symm = _
  rw [hm, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
    ← ρ.mat_conjTranspose, ← ρ.mat_mul, ← ρ.mat_mul]
  rfl

theorem resOdd_map {n m : ℕ} (k : ℕ) (f : FreeAbelian n →* FreeAbelian m)
    (c : OddLGroup (1 : FreeAbelian (n + 1) →* ℤˣ) k) :
    resOdd m k (OddLGroup.map (untwisted (freeStabilize f)) c) =
      EvenLGroup.map (untwisted f) (resOdd n k c) := by
  obtain ⟨r, U, rfl⟩ := OddLGroup.exists_mk c
  rw [OddLGroup.map_mk, resOdd_mk, resOdd_mk]
  set F := untwisted (freeStabilize f) with hF
  set φ := (untwisted f).ringHom with hφ
  set V := suMap F k r U with hV
  have hcoef (j : ℤ) (x : LaurentCoeff (n + 1)) : coef m j (F.ringHom x) = φ (coef n j x) :=
    coef_ringHom f j x
  obtain ⟨N, hN⟩ := exists_matDegreeGE (uInv U)
  obtain ⟨M, hM⟩ := exists_matDegreeGE (uMat U)
  have deg {I J : Type} (d : ℤ) (T : Matrix I J (LaurentCoeff (n + 1))) (h : MatDegreeGE d T) :
      MatDegreeGE d (T.map F.ringHom) := fun i j e he => by
    rw [Matrix.map_apply, hcoef, h i j e he, map_zero]
  have hmat : uMat V = (uMat U).map F.ringHom := rfl
  have hinv : uInv V = (uInv U).map F.ringHom := by
    change ((suMap F k r U)⁻¹).1.val = _
    rw [← map_inv]
    rfl
  have hN' : MatDegreeGE (-(N : ℤ)) (uInv V) := hinv ▸ deg _ _ hN
  have hM' : MatDegreeGE (-(M : ℤ)) (uMat V) := hmat ▸ deg _ _ hM
  rw [resSU_eq hN', resSU_eq hN, ← cls_eq_resClass hN (windowModel hN hM),
    ← cls_eq_resClass hN' (windowModel hN' hM')]
  have vec {I J : Type} [Fintype J] (T : Matrix I J (LaurentCoeff (n + 1)))
      (x : J → LaurentCoeff (n + 1)) :
      (T.map F.ringHom) *ᵥ (F.ringHom ∘ x) = F.ringHom ∘ (T *ᵥ x) :=
    funext fun i => (RingHom.map_mulVec F.ringHom T x i).symm
  have tr {J : Type} (d : ℤ) (x : J → LaurentCoeff (n + 1)) :
      trGE d (F.ringHom ∘ x) = F.ringHom ∘ trGE d x := by
    refine funext fun i => laurent_ext fun e => ?_
    change coef m e (truncGE m d (F.ringHom (x i))) = coef m e (F.ringHom (truncGE n d (x i)))
    rw [coef_truncGE, hcoef, hcoef, coef_truncGE]
    split_ifs
    · rfl
    · rw [map_zero]
  have proj (x : Planes r → LaurentCoeff (n + 1)) :
      resProj V N (F.ringHom ∘ x) = F.ringHom ∘ resProj U N x := by
    rw [resProj, resProj, hmat, hinv, vec, tr, vec, tr]
    exact funext fun i => (map_sub F.ringHom _ _).symm
  have hwE : windowE m r N M = (windowE n r N M).map F.ringHom := by
    refine Matrix.ext fun i w => ?_
    change (if i = w.1 then zMon m ((w.2 : ℤ) - M) else 0) =
      F.ringHom (if i = w.1 then zMon n ((w.2 : ℤ) - M) else 0)
    split_ifs
    · exact (ringHom_zMon f _).symm
    · rw [map_zero]
  have hg : windowG V N M = (windowG U N M).map F.ringHom := by
    refine Matrix.ext fun i w => ?_
    change resProj V N (fun i' => windowE m r N M i' w) i =
      F.ringHom (resProj U N (fun i' => windowE n r N M i' w) i)
    rw [hwE]
    exact congrFun (proj fun i' => windowE n r N M i' w) i
  have he : windowIdem V N M = (windowIdem U N M).map φ := by
    refine Matrix.ext fun w w' => ?_
    change coef m ((w.2 : ℤ) - M) (windowG V N M w.1 w') =
      φ (coef n ((w.2 : ℤ) - M) (windowG U N M w.1 w'))
    rw [hg]
    exact hcoef _ _
  have hH : hyp (m + 1) r = (hyp (n + 1) r).map F.ringHom := by
    rw [hyp, hyp, fromBlocks_map, Matrix.map_zero _ (map_zero _),
      Matrix.map_one _ (map_zero _) (map_one _)]
  have hpsi : (windowModel hN' hM').psi (hyp (m + 1) r) =
      ((windowModel hN hM).psi (hyp (n + 1) r)).map φ := by
    change ((windowG V N M)ᴴ * hyp (m + 1) r * windowG V N M).map (coef m 0) =
      (((windowG U N M)ᴴ * hyp (n + 1) r * windowG U N M).map (coef n 0)).map φ
    rw [hg, hH, ← F.map_conjTranspose, ← Matrix.map_mul, ← Matrix.map_mul]
    refine Matrix.ext fun i j => ?_
    exact hcoef _ _
  change _ = EvenLGroup.map (untwisted f) (projClass k ((windowModel hN hM).psi (hyp (n + 1) r))
    (windowModel hN hM).e)
  change projClass k ((windowModel hN' hM').psi (hyp (m + 1) r)) (windowIdem V N M) = _
  rw [hpsi, he, map_projClass f (windowModel hN hM).idem (windowModel_nonsingular hN hM)]
  rfl

section Cosets

variable {m : ℕ} (l : Fin m → ℕ) (hl : ∀ i, l i ≠ 0)

def scaleHom : FreeAbelian m →* FreeAbelian m where
  toFun x := .ofAdd fun i => (l i : ℤ) * x.toAdd i
  map_one' := congrArg Multiplicative.ofAdd (funext fun _ => mul_zero _)
  map_mul' _ _ := congrArg Multiplicative.ofAdd (funext fun _ => mul_add _ _ _)

def cosetShift (b c : ∀ i, Fin (l i)) : FreeAbelian m :=
  .ofAdd fun i => (b i : ℤ) - c i

theorem transferRingHom_scale (y : LaurentCoeff m) :
    transferRingHom l hl ((untwisted (scaleHom l)).ringHom y) = diagonal fun _ => y := by
  induction y using laurent_induction with
  | zero => rw [map_zero, map_zero, diagonal_zero]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy]
    exact diagonal_add _ _
  | single g c =>
    refine Matrix.ext fun a b => ?_
    obtain ⟨u, rfl⟩ := finPiFinEquiv.surjective a
    obtain ⟨v, rfl⟩ := finPiFinEquiv.surjective b
    have h := coset_unique l hl (scaleHom l g).toAdd v v g.toAdd fun i => by
      change (v i : ℤ) + l i * g.toAdd i = l i * g.toAdd i + v i
      ring
    rw [ringHom_monomial, transferRingHom_monomial, h.1, h.2, ofAdd_toAdd, diagonal_apply]
    exact if_congr (eq_comm.trans finPiFinEquiv.injective.eq_iff.symm) rfl rfl

theorem transferRingHom_shift (a b c : ∀ i, Fin (l i)) :
    transferRingHom l hl (monomial (cosetShift l b c) 1) (finPiFinEquiv a) (finPiFinEquiv c) =
      if a = b then 1 else 0 := by
  have h := coset_unique l hl (cosetShift l b c).toAdd c b 0 fun i => by
    change (b i : ℤ) + l i * 0 = (b i : ℤ) - c i + c i
    ring
  rw [transferRingHom_monomial, h.1, h.2, ofAdd_zero, monomial_one]
  exact if_congr eq_comm rfl rfl

theorem transfer_reconstruct (c : ∀ i, Fin (l i)) (a : LaurentCoeff m) :
    a = ∑ b, monomial (cosetShift l b c) 1 * (untwisted (scaleHom l)).ringHom
      (transferRingHom l hl a (finPiFinEquiv b) (finPiFinEquiv c)) := by
  induction a using laurent_induction with
  | zero =>
    refine (Finset.sum_eq_zero fun b _ => ?_).symm
    rw [map_zero, Matrix.zero_apply, map_zero, mul_zero]
  | add x y hx hy =>
    conv_lhs => rw [hx, hy]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← mul_add, ← map_add, map_add (transferRingHom l hl)]
    rfl
  | single g d =>
    rw [Finset.sum_eq_single (cosetRem l hl g.toAdd c)]
    · rw [transferRingHom_monomial, ite_eq_left rfl, ringHom_monomial, monomial_mul_monomial,
        one_mul]
      refine congrArg (fun h => monomial h d) (Multiplicative.toAdd.injective (funext fun i => ?_))
      have h := coset_spec l hl g.toAdd c i
      change g.toAdd i = ((cosetRem l hl g.toAdd c i : ℤ) - c i) + l i * cosetQuot l g.toAdd c i
      omega
    · intro b _ hb
      rw [transferRingHom_monomial, ite_eq_right (Ne.symm hb), map_zero, mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h

def cosetVec (c : ∀ i, Fin (l i)) {J : Type} (x : J → LaurentCoeff m) :
    J × Fin (∏ i, l i) → LaurentCoeff m :=
  fun p => transferRingHom l hl (x p.1) p.2 (finPiFinEquiv c)

theorem cosetVec_mulVec (c : ∀ i, Fin (l i)) {J J' : Type} [Fintype J]
    (T : Matrix J' J (LaurentCoeff m)) (x : J → LaurentCoeff m) :
    cosetVec l hl c (T *ᵥ x) = (transferRep l hl).mat T *ᵥ cosetVec l hl c x := by
  refine funext fun p => ?_
  change transferRingHom l hl (∑ j, T p.1 j * x j) p.2 (finPiFinEquiv c) =
    ∑ q : J × Fin (∏ i, l i), transferRingHom l hl (T p.1 q.1) p.2 q.2 *
      transferRingHom l hl (x q.1) q.2 (finPiFinEquiv c)
  rw [map_sum, Matrix.sum_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, Matrix.mul_apply]

theorem cosetVec_injective (c : ∀ i, Fin (l i)) {J : Type} :
    Function.Injective (cosetVec l hl c (J := J)) := fun x y h => by
  refine funext fun j => ?_
  rw [transfer_reconstruct l hl c (x j), transfer_reconstruct l hl c (y j)]
  exact Finset.sum_congr rfl fun b _ => by
    rw [show transferRingHom l hl (x j) (finPiFinEquiv b) (finPiFinEquiv c) =
      transferRingHom l hl (y j) (finPiFinEquiv b) (finPiFinEquiv c) from
        congrFun h (j, finPiFinEquiv b)]

theorem cosetVec_surjective (c : ∀ i, Fin (l i)) {J : Type} :
    Function.Surjective (cosetVec l hl c (J := J)) := fun y => by
  refine ⟨fun j => ∑ b, monomial (cosetShift l b c) 1 *
    (untwisted (scaleHom l)).ringHom (y (j, finPiFinEquiv b)), funext fun ⟨j, i⟩ => ?_⟩
  obtain ⟨a, rfl⟩ := finPiFinEquiv.surjective i
  change transferRingHom l hl (∑ b, _) (finPiFinEquiv a) (finPiFinEquiv c) = _
  rw [map_sum, Matrix.sum_apply, Finset.sum_eq_single a]
  · rw [map_mul, transferRingHom_scale, mul_diagonal, transferRingHom_shift, ite_eq_left rfl,
      one_mul]
  · intro b _ hb
    rw [map_mul, transferRingHom_scale, mul_diagonal, transferRingHom_shift,
      ite_eq_right (Ne.symm hb), zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

end Cosets

def splitIndex (l : Fin (n + 1) → ℕ) :
    Fin (∏ i : Fin n, l i.castSucc) × Fin (l (Fin.last n)) ≃ Fin (∏ i, l i) :=
  (finPiFinEquiv.symm.prodCongr (Equiv.refl _)).trans <|
    (Equiv.prodComm _ _).trans <| (Fin.snocEquiv fun i => Fin (l i)).trans finPiFinEquiv

theorem splitIndex_apply (l : Fin (n + 1) → ℕ) (u : ∀ i : Fin n, Fin (l i.castSucc))
    (s : Fin (l (Fin.last n))) :
    splitIndex l (finPiFinEquiv u, s) =
      finPiFinEquiv (Fin.snoc (α := fun i => Fin (l i)) u s) := by
  simp only [splitIndex, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
    Equiv.symm_apply_apply]
  rfl

theorem coef_transferRingHom (l : Fin (n + 1) → ℕ) (hl : ∀ i, l i ≠ 0)
    (a : LaurentCoeff (n + 1)) (w : ℤ) (u v : Fin (∏ i : Fin n, l i.castSucc))
    (s t : Fin (l (Fin.last n))) :
    coef n w (transferRingHom l hl a (splitIndex l (u, s)) (splitIndex l (v, t))) =
      transferRingHom (fun i : Fin n => l i.castSucc) (fun i => hl i.castSucc)
        (coef n ((l (Fin.last n) : ℤ) * w + s - t) a) u v := by
  obtain ⟨u, rfl⟩ := finPiFinEquiv.surjective u
  obtain ⟨v, rfl⟩ := finPiFinEquiv.surjective v
  rw [splitIndex_apply, splitIndex_apply]
  induction a using laurent_induction with
  | zero => simp only [map_zero, Matrix.zero_apply]
  | add a b ha hb =>
    have e₁ : transferRingHom l hl (a + b) =
        transferRingHom l hl a + transferRingHom l hl b := map_add _ _ _
    have e₂ : coef n ((l (Fin.last n) : ℤ) * w + s - t) (a + b) =
        coef n ((l (Fin.last n) : ℤ) * w + s - t) a +
          coef n ((l (Fin.last n) : ℤ) * w + s - t) b := _root_.map_add _ _ _
    rw [e₁, e₂, map_add, Matrix.add_apply, _root_.map_add, ha, hb]
    rfl
  | single g c =>
    set j := g.toAdd (Fin.last n) with hj
    set g' := freeInit n g with hg'
    have hd0 : l (Fin.last n) ≠ 0 := hl _
    set q : ℤ := (j + t) / (l (Fin.last n) : ℤ) with hq
    have h0 := Int.emod_nonneg (j + t) (show (l (Fin.last n) : ℤ) ≠ 0 by omega)
    have h1 := Int.emod_lt_of_pos (j + t) (show (0 : ℤ) < l (Fin.last n) by omega)
    set z : Fin (l (Fin.last n)) := ⟨((j + t) % (l (Fin.last n) : ℤ)).toNat, by omega⟩ with hz
    have hrem : cosetRem l hl g.toAdd (Fin.snoc (α := fun i => Fin (l i)) v t) =
        Fin.snoc (α := fun i => Fin (l i))
          (cosetRem (fun i : Fin n => l i.castSucc) (fun i => hl i.castSucc) g'.toAdd v) z := by
      refine funext fun i => ?_
      induction i using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last]
        refine Fin.ext ?_
        change ((g.toAdd (Fin.last n) +
          ((Fin.snoc (α := fun i => Fin (l i)) v t (Fin.last n) : ℕ) : ℤ)) % (l (Fin.last n) : ℤ)).toNat = _
        rw [Fin.snoc_last]
      | cast i =>
        rw [Fin.snoc_castSucc]
        refine Fin.ext ?_
        change ((g.toAdd i.castSucc +
          ((Fin.snoc (α := fun i => Fin (l i)) v t i.castSucc : ℕ) : ℤ)) %
            (l i.castSucc : ℤ)).toNat = _
        rw [Fin.snoc_castSucc]
        rfl
    have hquot : cosetQuot l g.toAdd (Fin.snoc (α := fun i => Fin (l i)) v t) =
        Fin.snoc (α := fun _ => ℤ)
          (cosetQuot (fun i : Fin n => l i.castSucc) g'.toAdd v) q := by
      refine funext fun i => ?_
      induction i using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last]
        change (g.toAdd (Fin.last n) +
          ((Fin.snoc (α := fun i => Fin (l i)) v t (Fin.last n) : ℕ) : ℤ)) / (l (Fin.last n) : ℤ) = _
        rw [Fin.snoc_last]
      | cast i =>
        rw [Fin.snoc_castSucc]
        change (g.toAdd i.castSucc +
          ((Fin.snoc (α := fun i => Fin (l i)) v t i.castSucc : ℕ) : ℤ)) /
            (l i.castSucc : ℤ) = _
        rw [Fin.snoc_castSucc]
        rfl
    have key : (z = s ∧ q = w) ↔ j = (l (Fin.last n) : ℤ) * w + s - t := by
      have hs := s.isLt
      constructor
      · rintro ⟨h2, h3⟩
        have h4 : (j + t) % (l (Fin.last n) : ℤ) = s := by
          have := congrArg Fin.val h2
          change ((j + t) % (l (Fin.last n) : ℤ)).toNat = s at this
          omega
        have h5 := Int.emod_add_mul_ediv (j + t) (l (Fin.last n))
        rw [h4, ← hq, h3] at h5
        omega
      · intro h2
        have h3 : j + t = s + (l (Fin.last n) : ℤ) * w := by omega
        have h4 : (j + t) % (l (Fin.last n) : ℤ) = s := by
          rw [h3, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
        have h5 : q = w := by
          rw [hq, h3, Int.add_mul_ediv_left _ _ (show (l (Fin.last n) : ℤ) ≠ 0 by omega),
            Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
        refine ⟨Fin.ext ?_, h5⟩
        change ((j + t) % (l (Fin.last n) : ℤ)).toNat = s
        omega
    have hql : (Multiplicative.ofAdd (Fin.snoc (α := fun _ => ℤ)
        (cosetQuot (fun i : Fin n => l i.castSucc) g'.toAdd v) q) :
          FreeAbelian (n + 1)).toAdd (Fin.last n) = q := Fin.snoc_last (α := fun _ => ℤ) _ _
    have hqi : freeInit n (.ofAdd (Fin.snoc (α := fun _ => ℤ)
        (cosetQuot (fun i : Fin n => l i.castSucc) g'.toAdd v) q)) =
          .ofAdd (cosetQuot (fun i : Fin n => l i.castSucc) g'.toAdd v) :=
      congrArg Multiplicative.ofAdd (Fin.init_snoc (α := fun _ => ℤ) _ _)
    rw [transferRingHom_monomial, coef_monomial, ← hj, ← hg', hrem, hquot]
    simp only [Fin.snoc_inj]
    by_cases hr : cosetRem (fun i : Fin n => l i.castSucc) (fun i => hl i.castSucc) g'.toAdd v = u
    · by_cases hc : j = (l (Fin.last n) : ℤ) * w + s - t
      · have h := key.2 hc
        rw [ite_eq_left ⟨hr, h.1⟩, ite_eq_left hc, coef_monomial, hql, ite_eq_left h.2, hqi,
          transferRingHom_monomial, ite_eq_left hr]
      · rw [ite_eq_right hc, map_zero, Matrix.zero_apply]
        split_ifs with h2
        · rw [coef_monomial, hql, ite_eq_right fun h => hc (key.1 ⟨h2.2, h⟩)]
        · rw [map_zero]
    · rw [ite_eq_right fun h => hr h.1, map_zero]
      split_ifs
      · rw [transferRingHom_monomial, ite_eq_right hr]
      · rw [map_zero, Matrix.zero_apply]

theorem matrix_ext_incl {I J : Type} [Fintype J] [DecidableEq J]
    (X Y : Matrix I J (LaurentCoeff (n + 1)))
    (h : ∀ v : J → LaurentCoeff n, X *ᵥ (incl n ∘ v) = Y *ᵥ (incl n ∘ v)) : X = Y := by
  refine Matrix.ext fun i j => ?_
  have e : incl n ∘ (Pi.single j (1 : LaurentCoeff n)) = Pi.single j 1 :=
    funext fun a => by
      rcases eq_or_ne a j with rfl | ha
      · simp
      · simp [Pi.single_eq_of_ne ha]
  have h' := congrFun (h (Pi.single j 1)) i
  rwa [e, mulVec_single_one, mulVec_single_one] at h'

theorem resOdd_transfer (n k : ℕ) (l : Fin (n + 1) → ℕ) (hl : ∀ i, l i ≠ 0)
    (c : OddLGroup (1 : FreeAbelian (n + 1) →* ℤˣ) k) :
    resOdd n k ((transferRep l hl).oddMap k c) =
      (transferRep (Fin.init l) (fun i => hl i.castSucc)).evenMap k (resOdd n k c) := by
  change _ = (transferRep (fun i : Fin n => l i.castSucc) (fun i => hl i.castSucc)).evenMap k
    (resOdd n k c)
  obtain ⟨r, U, rfl⟩ := OddLGroup.exists_mk c
  rw [MatrixRep.oddMap_mk, resOdd_mk, resOdd_mk]
  set l₀ : Fin n → ℕ := fun i => l i.castSucc with hl₀'
  have hl₀ : ∀ i, l₀ i ≠ 0 := fun i => hl i.castSucc
  set d := l (Fin.last n) with hd
  have hd0 : d ≠ 0 := hl _
  set D := ∏ i, l i with hD
  set ρ := transferRep l hl with hρ
  set ρ₀ := transferRep l₀ hl₀ with hρ₀
  set V := ρ.suMap k r U with hV
  set π := planeIndex r D with hπ
  obtain ⟨N, hN⟩ := exists_matDegreeGE (uInv U)
  obtain ⟨M, hM⟩ := exists_matDegreeGE (uMat U)
  have hNd : MatDegreeGE (-((N * d : ℕ) : ℤ)) (uInv U) := fun i j e he => by
    have : N ≤ N * d := Nat.le_mul_of_pos_right N (Nat.pos_of_ne_zero hd0)
    exact hN i j e (by omega)
  have hinv : uInv V = (ρ.mat (uInv U)).submatrix π.symm π.symm := by
    change ((ρ.suMap k r U)⁻¹).1.val = _
    rw [← map_inv]
    exact ρ.val_suMap _
  have hN' : MatDegreeGE (-(N : ℤ)) (uInv V) := by
    intro a b w hw
    rw [hinv, submatrix_apply]
    change coef n w (transferRingHom l hl (uInv U (π.symm a).1 (π.symm b).1) (π.symm a).2
      (π.symm b).2) = 0
    obtain ⟨⟨u, s⟩, hu⟩ := (splitIndex l).surjective (π.symm a).2
    obtain ⟨⟨v, t⟩, hv⟩ := (splitIndex l).surjective (π.symm b).2
    have hlt : (d : ℤ) * w + s - t < -(N : ℤ) := by
      have hs : (s : ℤ) < d := by exact_mod_cast s.isLt
      have h1 : (d : ℤ) * w ≤ d * (-(N : ℤ) - 1) :=
        mul_le_mul_of_nonneg_left (by omega) (by omega)
      have h2 : (N : ℤ) ≤ d * N :=
        le_mul_of_one_le_left (by omega) (by omega)
      have h3 : (d : ℤ) * (-(N : ℤ) - 1) = -(d * N) - d := by ring
      omega
    rw [← hu, ← hv, coef_transferRingHom, hN _ _ _ hlt, map_zero, Matrix.zero_apply]
  rw [resSU_eq hN', resSU_eq hNd, ← cls_eq_resClass hNd (windowModel hNd hM)]
  set m := windowModel hNd hM with hm
  set c₀ : ∀ i, Fin (l₀ i) := fun i => ⟨0, Nat.pos_of_ne_zero (hl₀ i)⟩ with hc₀
  set t₀ : Fin d := ⟨0, Nat.pos_of_ne_zero hd0⟩ with ht₀
  set c₁ : ∀ i, Fin (l i) := fun i => ⟨0, Nat.pos_of_ne_zero (hl i)⟩ with hc₁
  have hc : finPiFinEquiv c₁ = splitIndex l (finPiFinEquiv c₀, t₀) := by
    rw [splitIndex_apply]
    refine congrArg finPiFinEquiv (funext fun i => ?_)
    induction i using Fin.lastCases with
    | last => rw [Fin.snoc_last]
    | cast i => rw [Fin.snoc_castSucc]
  have coefΦ {J : Type} (x : J → LaurentCoeff (n + 1)) (w : ℤ) (j : J)
      (u : Fin (∏ i, l₀ i)) (s : Fin d) :
      coef n w (cosetVec l hl c₁ x (j, splitIndex l (u, s))) =
        cosetVec l₀ hl₀ c₀ (fun j => coef n ((d : ℤ) * w + s) (x j)) (j, u) := by
    change coef n w (transferRingHom l hl (x j) (splitIndex l (u, s)) (finPiFinEquiv c₁)) =
      transferRingHom l₀ hl₀ (coef n ((d : ℤ) * w + s) (x j)) u (finPiFinEquiv c₀)
    rw [hc, coef_transferRingHom]
    change transferRingHom l₀ hl₀ (coef n ((d : ℤ) * w + s - ((0 : ℕ) : ℤ)) (x j)) u
      (finPiFinEquiv c₀) = _
    rw [Nat.cast_zero, sub_zero]
  have zeroΦ₀ {J : Type} : cosetVec l₀ hl₀ c₀ (0 : J → LaurentCoeff n) = 0 := by
    refine funext fun p => ?_
    change transferRingHom l₀ hl₀ 0 p.2 (finPiFinEquiv c₀) = 0
    rw [map_zero, Matrix.zero_apply]
  have zeroΦ {J : Type} : cosetVec l hl c₁ (0 : J → LaurentCoeff (n + 1)) = 0 := by
    refine funext fun p => ?_
    change transferRingHom l hl 0 p.2 (finPiFinEquiv c₁) = 0
    rw [map_zero, Matrix.zero_apply]
  have hGE {J : Type} (x : J → LaurentCoeff (n + 1)) :
      HasDegreeGE 0 (cosetVec l hl c₁ x) ↔ HasDegreeGE 0 x := by
    constructor
    · intro h j e he
      have hd' : (0 : ℤ) < d := by omega
      have h1 := Int.emod_nonneg e (show (d : ℤ) ≠ 0 by omega)
      have h2 := Int.emod_lt_of_pos e hd'
      have h3 := Int.emod_add_mul_ediv e d
      have hw : e / (d : ℤ) < 0 := Int.ediv_neg_of_neg_of_pos he hd'
      set s : Fin d := ⟨(e % (d : ℤ)).toNat, by omega⟩ with hs
      have hs' : ((s : ℕ) : ℤ) = e % (d : ℤ) := Int.toNat_of_nonneg h1
      have h4 : cosetVec l₀ hl₀ c₀ (fun j => coef n e (x j)) = 0 := by
        refine funext fun ⟨j, u⟩ => ?_
        have h5 := coefΦ x (e / (d : ℤ)) j u s
        rw [show (d : ℤ) * (e / (d : ℤ)) + (s : ℕ) = e by omega] at h5
        rw [← h5]
        exact h _ _ hw
      exact congrFun (cosetVec_injective l₀ hl₀ c₀ (h4.trans zeroΦ₀.symm)) j
    · intro h ⟨j, i⟩ w hw
      obtain ⟨⟨u, s⟩, rfl⟩ := (splitIndex l).surjective i
      have hs : (s : ℤ) < d := by exact_mod_cast s.isLt
      have h1 : (d : ℤ) * w ≤ d * (-1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
      rw [coefΦ, show (fun j => coef n ((d : ℤ) * w + s) (x j)) = 0 from
        funext fun j => h j _ (by omega), zeroΦ₀]
      rfl
  have hLT {J : Type} (x : J → LaurentCoeff (n + 1)) :
      HasDegreeLT N (cosetVec l hl c₁ x) ↔ HasDegreeLT ((N * d : ℕ) : ℤ) x := by
    have hd' : (0 : ℤ) < d := by omega
    constructor
    · intro h j e he
      have h1 := Int.emod_nonneg e (show (d : ℤ) ≠ 0 by omega)
      have h2 := Int.emod_lt_of_pos e hd'
      have h3 := Int.emod_add_mul_ediv e d
      have hw : (N : ℤ) ≤ e / (d : ℤ) := by
        refine (Int.le_ediv_iff_mul_le hd').2 ?_
        exact_mod_cast he
      set s : Fin d := ⟨(e % (d : ℤ)).toNat, by omega⟩ with hs
      have hs' : ((s : ℕ) : ℤ) = e % (d : ℤ) := Int.toNat_of_nonneg h1
      have h4 : cosetVec l₀ hl₀ c₀ (fun j => coef n e (x j)) = 0 := by
        refine funext fun ⟨j, u⟩ => ?_
        have h5 := coefΦ x (e / (d : ℤ)) j u s
        rw [show (d : ℤ) * (e / (d : ℤ)) + (s : ℕ) = e by omega] at h5
        rw [← h5]
        exact h _ _ hw
      exact congrFun (cosetVec_injective l₀ hl₀ c₀ (h4.trans zeroΦ₀.symm)) j
    · intro h ⟨j, i⟩ w hw
      obtain ⟨⟨u, s⟩, rfl⟩ := (splitIndex l).surjective i
      have h1 : (d : ℤ) * N ≤ d * w := mul_le_mul_of_nonneg_left hw (by omega)
      have h2 : ((N * d : ℕ) : ℤ) = (d : ℤ) * N := by
        push_cast
        ring
      rw [coefΦ, show (fun j => coef n ((d : ℤ) * w + s) (x j)) = 0 from
        funext fun j => h j _ (by omega), zeroΦ₀]
      rfl
  have hlat (x : Planes r → LaurentCoeff (n + 1)) :
      resLattice V N (cosetVec l hl c₁ x ∘ π.symm) ↔ resLattice U (N * d) x := by
    have h : uInv V *ᵥ (cosetVec l hl c₁ x ∘ π.symm) =
        cosetVec l hl c₁ (uInv U *ᵥ x) ∘ π.symm := by
      rw [hinv, submatrix_mulVec_equiv, Equiv.symm_symm, Function.comp_assoc,
        Equiv.symm_comp_self, Function.comp_id, cosetVec_mulVec]
    have ge (z : Planes r × Fin D → LaurentCoeff (n + 1)) (e : ℤ) :
        HasDegreeGE e (z ∘ π.symm) ↔ HasDegreeGE e z :=
      ⟨fun h i j hj => by
        have := h (π i) j hj
        rwa [Function.comp_apply, π.symm_apply_apply] at this, fun h i j hj => h _ j hj⟩
    have lt (z : Planes r × Fin D → LaurentCoeff (n + 1)) (e : ℤ) :
        HasDegreeLT e (z ∘ π.symm) ↔ HasDegreeLT e z :=
      ⟨fun h i j hj => by
        have := h (π i) j hj
        rwa [Function.comp_apply, π.symm_apply_apply] at this, fun h i j hj => h _ j hj⟩
    rw [resLattice, resLattice, h, ge, lt, hGE, hLT]
  have hΦincl (w : m.I → LaurentCoeff n) (j : m.I) (u : Fin (∏ i, l₀ i)) (s : Fin d) :
      cosetVec l hl c₁ (incl n ∘ w) (j, splitIndex l (u, s)) =
        if s = t₀ then incl n (cosetVec l₀ hl₀ c₀ w (j, u)) else 0 := by
    refine laurent_ext fun z => ?_
    rw [coefΦ]
    have hs : (s : ℤ) < d := by exact_mod_cast s.isLt
    have key : (d : ℤ) * z + s = 0 ↔ z = 0 ∧ s = t₀ := by
      constructor
      · intro h
        have hz : z = 0 := by
          rcases lt_trichotomy z 0 with hz | hz | hz
          · have := mul_le_mul_of_nonneg_left (show z ≤ -1 by omega) (show (0 : ℤ) ≤ d by omega)
            omega
          · exact hz
          · have := mul_le_mul_of_nonneg_left (show 1 ≤ z by omega) (show (0 : ℤ) ≤ d by omega)
            omega
        refine ⟨hz, Fin.ext ?_⟩
        change (s : ℕ) = 0
        rw [hz, mul_zero, zero_add] at h
        omega
      · rintro ⟨rfl, rfl⟩
        rw [mul_zero, zero_add]
        rfl
    have hc' : (fun j => coef n ((d : ℤ) * z + s) ((incl n ∘ w) j)) =
        if (d : ℤ) * z + s = 0 then w else 0 := by
      refine funext fun j => ?_
      rw [Function.comp_apply, coef_incl]
      split_ifs <;> rfl
    rw [hc']
    by_cases hst : s = t₀
    · rw [ite_eq_left hst, coef_incl]
      by_cases hz : z = 0
      · rw [ite_eq_left (key.2 ⟨hz, hst⟩), ite_eq_left hz]
      · rw [ite_eq_right fun h => hz (key.1 h).1, ite_eq_right hz, zeroΦ₀]
        rfl
    · rw [ite_eq_right hst, map_zero, ite_eq_right fun h => hst (key.1 h).2, zeroΦ₀]
      rfl
  set col : m.I × Fin (∏ i, l₀ i) → m.I × Fin D := fun q => (q.1, splitIndex l (q.2, t₀))
    with hcol
  have hkey {J : Type} (X : Matrix J m.I (LaurentCoeff (n + 1))) (w : m.I → LaurentCoeff n) :
      ρ.mat X *ᵥ cosetVec l hl c₁ (incl n ∘ w) =
        (ρ.mat X).submatrix id col *ᵥ (incl n ∘ cosetVec l₀ hl₀ c₀ w) := by
    refine funext fun a => ?_
    change ∑ b : m.I × Fin D, ρ.mat X a b * cosetVec l hl c₁ (incl n ∘ w) b =
      ∑ q : m.I × Fin (∏ i, l₀ i), ρ.mat X a (col q) * incl n (cosetVec l₀ hl₀ c₀ w q)
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Equiv.sum_comp (splitIndex l), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single t₀]
    · rw [hΦincl, ite_eq_left rfl]
    · intro s _ hs
      rw [hΦincl, ite_eq_right hs, mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  set g' : Matrix (Planes (r * D)) (m.I × Fin (∏ i, l₀ i)) (LaurentCoeff (n + 1)) :=
    (ρ.mat m.g).submatrix π.symm col with hg'
  set e' : Matrix (m.I × Fin (∏ i, l₀ i)) (m.I × Fin (∏ i, l₀ i)) (LaurentCoeff n) :=
    ρ₀.mat m.e with he'
  have hgv (w : m.I → LaurentCoeff n) : g' *ᵥ (incl n ∘ cosetVec l₀ hl₀ c₀ w) =
      cosetVec l hl c₁ (m.g *ᵥ (incl n ∘ w)) ∘ π.symm := by
    rw [cosetVec_mulVec, hkey]
    rfl
  have hev (w : m.I → LaurentCoeff n) :
      e' *ᵥ cosetVec l₀ hl₀ c₀ w = cosetVec l₀ hl₀ c₀ (m.e *ᵥ w) :=
    (cosetVec_mulVec l₀ hl₀ c₀ m.e w).symm
  have ge (w : m.I → LaurentCoeff n) :
      m.g *ᵥ (incl n ∘ (m.e *ᵥ w)) = m.g *ᵥ (incl n ∘ w) := by
    have h : incl n ∘ (m.e *ᵥ w) = m.e.map (incl n) *ᵥ (incl n ∘ w) :=
      funext fun i => RingHom.map_mulVec (incl n) m.e w i
    rw [h, mulVec_mulVec, m.g_mul]
  set m' : LatticeModel (resLattice V N) :=
    { I := m.I × Fin (∏ i, l₀ i)
      g := g'
      e := e'
      idem := by
        rw [he', ← ρ₀.mat_mul, m.idem]
      g_mul := by
        refine matrix_ext_incl _ _ fun v => ?_
        obtain ⟨w, rfl⟩ := cosetVec_surjective l₀ hl₀ c₀ v
        have h : e'.map (incl n) *ᵥ (incl n ∘ cosetVec l₀ hl₀ c₀ w) =
            incl n ∘ (e' *ᵥ cosetVec l₀ hl₀ c₀ w) :=
          funext fun i => (RingHom.map_mulVec (incl n) e' _ i).symm
        rw [← mulVec_mulVec, h, hev, hgv, hgv, ge]
      mem := fun v => by
        obtain ⟨w, rfl⟩ := cosetVec_surjective l₀ hl₀ c₀ v
        rw [hgv]
        exact (hlat _).2 (m.mem w)
      surj := fun y hy => by
        obtain ⟨x, hx⟩ := cosetVec_surjective l hl c₁ (y ∘ π)
        have hy' : cosetVec l hl c₁ x ∘ π.symm = y := by
          rw [hx, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
        rw [← hy'] at hy
        obtain ⟨w, hw⟩ := m.surj x ((hlat x).1 hy)
        exact ⟨cosetVec l₀ hl₀ c₀ w, by rw [hgv, hw, hy']⟩
      ker := fun v hv => by
        obtain ⟨w, rfl⟩ := cosetVec_surjective l₀ hl₀ c₀ v
        rw [hgv] at hv
        have h : cosetVec l hl c₁ (m.g *ᵥ (incl n ∘ w)) = 0 := by
          refine funext fun i => ?_
          have := congrFun hv (π i)
          rwa [Function.comp_apply, π.symm_apply_apply] at this
        have h' := cosetVec_injective l hl c₁ (h.trans zeroΦ.symm)
        rw [hev, m.ker w h', zeroΦ₀] } with hm'
  rw [← cls_eq_resClass hN' m']
  have hpsi : m'.psi (hyp (n + 1) (r * D)) = ρ₀.mat (m.psi (hyp (n + 1) r)) := by
    have hH : hyp (n + 1) (r * D) = (ρ.mat (hyp (n + 1) r)).submatrix π.symm π.symm := by
      have h0 := ρ.mat_scalarBlocks r 0 1 0 0
      simp only [zero_smul, one_smul] at h0
      change fromBlocks 0 1 0 0 = (ρ.mat (fromBlocks 0 1 0 0)).submatrix π.symm π.symm
      rw [h0, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]
    have h : g'ᴴ * hyp (n + 1) (r * D) * g' =
        (ρ.mat (m.gᴴ * hyp (n + 1) r * m.g)).submatrix col col := by
      rw [hH, hg', conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
        ← ρ.mat_conjTranspose, ← ρ.mat_mul, ← ρ.mat_mul]
    change (g'ᴴ * hyp (n + 1) (r * D) * g').map (coef n 0) = _
    rw [h]
    refine Matrix.ext fun a b => ?_
    change coef n 0 (transferRingHom l hl ((m.gᴴ * hyp (n + 1) r * m.g) a.1 b.1)
        (splitIndex l (a.2, t₀)) (splitIndex l (b.2, t₀))) =
      transferRingHom l₀ hl₀ (coef n 0 ((m.gᴴ * hyp (n + 1) r * m.g) a.1 b.1)) a.2 b.2
    rw [coef_transferRingHom]
    change transferRingHom l₀ hl₀ (coef n ((d : ℤ) * 0 + ((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) _)
      a.2 b.2 = _
    rw [mul_zero, Nat.cast_zero, add_zero, sub_zero]
  change projClass k (m'.psi (hyp (n + 1) (r * D))) e' =
    ρ₀.evenMap k (projClass k (m.psi (hyp (n + 1) r)) m.e)
  rw [hpsi]
  exact (projClass_matrixRep ρ₀ m.idem (windowModel_nonsingular hNd hM)).symm

end Novikov.WallSurgery.Tori
