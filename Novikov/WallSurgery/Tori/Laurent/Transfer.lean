module

public import Novikov.WallSurgery.Tori.Laurent.Coefficients
public import Novikov.WhiteheadGroup.BassHellerSwan
public import Mathlib.Data.Matrix.Composition
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

noncomputable section

namespace Novikov.Wall

open Matrix
open scoped Matrix
open Novikov.WallSurgery.Tori (FreeAbelian WallLAux WallL monomial laurent_induction)

abbrev LaurentRing (n : ℕ) := OrientedGroupRing (1 : FreeAbelian n →* ℤˣ)

theorem simpleGL_freeAbelian {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : GL ι (LaurentRing n)) : A ∈ simpleGL ι :=
  (mem_simpleGL_iff_mk (Fintype.equivFin ι) A).2 (WhiteheadGroup.freeAbelian_eq_zero n _)

namespace HermitianForm

variable {π : Type*} [Group π] {w : π →* ℤˣ} {k : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
theorem reindex_comp (a : HermitianForm w k ι) (P : Matrix ι ι (OrientedGroupRing w)) (e : ι ≃ κ) :
    (a.comp P).reindex e = (a.reindex e).comp (P.submatrix e.symm e.symm) := by
  obtain ⟨ψ, rfl⟩ := a.exists_ofMatrix
  rw [ofMatrix_comp, ofMatrix_reindex, ofMatrix_reindex, ofMatrix_comp, conjTranspose_submatrix,
    submatrix_mul_equiv, submatrix_mul_equiv]

omit [DecidableEq κ] in
theorem reindex_symm_reindex (a : HermitianForm w k ι) (e : κ ≃ ι) :
    (a.reindex e.symm).reindex e = a := by
  obtain ⟨ψ, rfl⟩ := a.exists_ofMatrix
  rw [ofMatrix_reindex, ofMatrix_reindex, submatrix_submatrix, Equiv.symm_symm,
    Equiv.self_comp_symm, submatrix_id_id]

end HermitianForm

def planeIndex (r d : ℕ) : (Fin r ⊕ Fin r) × Fin d ≃ Fin (r * d) ⊕ Fin (r * d) :=
  (Equiv.sumProdDistrib (Fin r) (Fin r) (Fin d)).trans
    (finProdFinEquiv.sumCongr finProdFinEquiv)

theorem planeIndex_inl (r d : ℕ) (a : Fin r) (u : Fin d) :
    planeIndex r d (.inl a, u) = .inl (finProdFinEquiv (a, u)) := rfl

theorem planeIndex_inr (r d : ℕ) (a : Fin r) (u : Fin d) :
    planeIndex r d (.inr a, u) = .inr (finProdFinEquiv (a, u)) := rfl

theorem fromBlocks_submatrix_sumCongr {α β R : Type*} (f : α ≃ β) (A B C D : Matrix β β R) :
    (fromBlocks A B C D).submatrix (f.sumCongr f) (f.sumCongr f) =
      fromBlocks (A.submatrix f f) (B.submatrix f f) (C.submatrix f f) (D.submatrix f f) := by
  refine Matrix.ext fun x y => ?_
  rcases x with x | x <;> rcases y with y | y <;> rfl

structure MatrixRep (n m d : ℕ) where
  toRingHom : LaurentRing n →+* Matrix (Fin d) (Fin d) (LaurentRing m)
  map_star : ∀ a, toRingHom (star a) = (toRingHom a)ᴴ

namespace MatrixRep

variable {n m p d d' e : ℕ} (ρ : MatrixRep n m d) {α β γ ι κ : Type*}

def mat (A : Matrix α β (LaurentRing n)) : Matrix (α × Fin d) (β × Fin d) (LaurentRing m) :=
  Matrix.of fun x y => ρ.toRingHom (A x.1 y.1) x.2 y.2

theorem mat_add (A B : Matrix α β (LaurentRing n)) : ρ.mat (A + B) = ρ.mat A + ρ.mat B := by
  refine Matrix.ext fun x y => ?_
  change ρ.toRingHom (A x.1 y.1 + B x.1 y.1) x.2 y.2 =
    ρ.toRingHom (A x.1 y.1) x.2 y.2 + ρ.toRingHom (B x.1 y.1) x.2 y.2
  rw [map_add]
  rfl

def matAddHom (α β : Type*) :
    Matrix α β (LaurentRing n) →+ Matrix (α × Fin d) (β × Fin d) (LaurentRing m) :=
  AddMonoidHom.mk' ρ.mat ρ.mat_add

theorem mat_zero : ρ.mat (0 : Matrix α β (LaurentRing n)) = 0 := map_zero (ρ.matAddHom α β)

theorem mat_sub (A B : Matrix α β (LaurentRing n)) : ρ.mat (A - B) = ρ.mat A - ρ.mat B :=
  map_sub (ρ.matAddHom α β) A B

theorem mat_zsmul (z : ℤ) (A : Matrix α β (LaurentRing n)) : ρ.mat (z • A) = z • ρ.mat A :=
  map_zsmul (ρ.matAddHom α β) z A

theorem mat_mul [Fintype β] (A : Matrix α β (LaurentRing n)) (B : Matrix β γ (LaurentRing n)) :
    ρ.mat (A * B) = ρ.mat A * ρ.mat B := by
  refine Matrix.ext fun x y => ?_
  change ρ.toRingHom (∑ j, A x.1 j * B j y.1) x.2 y.2 =
    ∑ z : β × Fin d, ρ.toRingHom (A x.1 z.1) x.2 z.2 * ρ.toRingHom (B z.1 y.1) z.2 y.2
  rw [map_sum, Matrix.sum_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, Matrix.mul_apply]

theorem mat_one [DecidableEq α] : ρ.mat (1 : Matrix α α (LaurentRing n)) = 1 := by
  refine Matrix.ext fun ⟨a, u⟩ ⟨b, v⟩ => ?_
  change ρ.toRingHom ((1 : Matrix α α (LaurentRing n)) a b) u v =
    (1 : Matrix (α × Fin d) (α × Fin d) (LaurentRing m)) (a, u) (b, v)
  by_cases h : a = b
  · subst h
    rw [one_apply_eq, map_one]
    simp only [one_apply, Prod.mk.injEq, true_and]
  · rw [one_apply_ne h, map_zero, one_apply_ne fun h' => h (congrArg Prod.fst h')]
    rfl

theorem mat_conjTranspose (A : Matrix α β (LaurentRing n)) : ρ.mat Aᴴ = (ρ.mat A)ᴴ := by
  refine Matrix.ext fun x y => ?_
  change ρ.toRingHom (star (A y.1 x.1)) x.2 y.2 = star (ρ.toRingHom (A y.1 x.1) y.2 x.2)
  rw [ρ.map_star]
  rfl

theorem mat_fromBlocks (A : Matrix α γ (LaurentRing n)) (B : Matrix α κ (LaurentRing n))
    (C : Matrix β γ (LaurentRing n)) (D : Matrix β κ (LaurentRing n)) :
    ρ.mat (fromBlocks A B C D) =
      (fromBlocks (ρ.mat A) (ρ.mat B) (ρ.mat C) (ρ.mat D)).submatrix
        (Equiv.sumProdDistrib α β (Fin d)) (Equiv.sumProdDistrib γ κ (Fin d)) := by
  refine Matrix.ext fun ⟨x, u⟩ ⟨y, v⟩ => ?_
  rcases x with x | x <;> rcases y with y | y <;> rfl

theorem mat_scalarBlocks (r : ℕ) (z₁ z₂ z₃ z₄ : ℤ) :
    ρ.mat (fromBlocks (z₁ • 1) (z₂ • 1) (z₃ • 1) (z₄ • 1) :
        Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) (LaurentRing n)) =
      (fromBlocks (z₁ • 1) (z₂ • 1) (z₃ • 1) (z₄ • 1) :
        Matrix (Fin (r * d) ⊕ Fin (r * d)) (Fin (r * d) ⊕ Fin (r * d))
          (LaurentRing m)).submatrix (planeIndex r d) (planeIndex r d) := by
  have h : (planeIndex r d : (Fin r ⊕ Fin r) × Fin d → Fin (r * d) ⊕ Fin (r * d)) =
      (finProdFinEquiv.sumCongr finProdFinEquiv) ∘ Equiv.sumProdDistrib (Fin r) (Fin r) (Fin d) :=
    rfl
  rw [mat_fromBlocks, h, ← submatrix_submatrix, fromBlocks_submatrix_sumCongr]
  simp only [mat_zsmul, mat_one, submatrix_smul, Pi.smul_apply, submatrix_one_equiv]

def matRingHom (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix ι ι (LaurentRing n) →+* Matrix (ι × Fin d) (ι × Fin d) (LaurentRing m) where
  toFun := ρ.mat
  map_one' := ρ.mat_one
  map_mul' := ρ.mat_mul
  map_zero' := ρ.mat_zero
  map_add' := ρ.mat_add

def mapGL (ι : Type*) [Fintype ι] [DecidableEq ι] :
    GL ι (LaurentRing n) →* GL (ι × Fin d) (LaurentRing m) :=
  Units.map (ρ.matRingHom ι).toMonoidHom

section Form

variable {k : ℕ} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def form (a : HermitianForm (1 : FreeAbelian n →* ℤˣ) k ι) :
    HermitianForm (1 : FreeAbelian m →* ℤˣ) k (ι × Fin d) :=
  .ofMatrix k (ρ.mat a.exists_ofMatrix.choose)

theorem form_ofMatrix (ψ : Matrix ι ι (LaurentRing n)) :
    ρ.form (k := k) (.ofMatrix k ψ) = .ofMatrix k (ρ.mat ψ) := by
  have h := (HermitianForm.ofMatrix (w := (1 : FreeAbelian n →* ℤˣ)) k
    ψ).exists_ofMatrix.choose_spec
  obtain ⟨χ, hχ⟩ := HermitianForm.ofMatrix_eq_ofMatrix_iff.1 h.symm
  refine HermitianForm.ofMatrix_eq_ofMatrix_iff.2 ⟨ρ.mat χ, ?_⟩
  rw [hχ, ρ.mat_add, ρ.mat_sub, ρ.mat_zsmul, ρ.mat_conjTranspose]

theorem form_comp (a : HermitianForm (1 : FreeAbelian n →* ℤˣ) k ι)
    (P : Matrix ι ι (LaurentRing n)) : ρ.form (a.comp P) = (ρ.form a).comp (ρ.mat P) := by
  obtain ⟨ψ, rfl⟩ := a.exists_ofMatrix
  rw [HermitianForm.ofMatrix_comp, form_ofMatrix, form_ofMatrix, HermitianForm.ofMatrix_comp,
    mat_mul, mat_mul, mat_conjTranspose]

theorem form_reindex (a : HermitianForm (1 : FreeAbelian n →* ℤˣ) k ι) (f : ι ≃ κ) :
    ρ.form (a.reindex f) = (ρ.form a).reindex (f.prodCongr (Equiv.refl _)) := by
  obtain ⟨ψ, rfl⟩ := a.exists_ofMatrix
  rw [HermitianForm.ofMatrix_reindex, form_ofMatrix, form_ofMatrix,
    HermitianForm.ofMatrix_reindex]
  rfl

theorem form_sum (a : HermitianForm (1 : FreeAbelian n →* ℤˣ) k ι)
    (b : HermitianForm (1 : FreeAbelian n →* ℤˣ) k κ) :
    ρ.form (a.sum b) =
      ((ρ.form a).sum (ρ.form b)).reindex (Equiv.sumProdDistrib ι κ (Fin d)).symm := by
  obtain ⟨ψ, rfl⟩ := a.exists_ofMatrix
  obtain ⟨φ, rfl⟩ := b.exists_ofMatrix
  rw [HermitianForm.ofMatrix_sum, form_ofMatrix, form_ofMatrix, form_ofMatrix,
    HermitianForm.ofMatrix_sum, HermitianForm.ofMatrix_reindex, mat_fromBlocks, mat_zero,
    mat_zero, Equiv.symm_symm]

theorem form_hyperbolic (r : ℕ) :
    ρ.form (HermitianForm.hyperbolic (1 : FreeAbelian n →* ℤˣ) k r) =
      (HermitianForm.hyperbolic (1 : FreeAbelian m →* ℤˣ) k (r * d)).reindex
        (planeIndex r d).symm := by
  have h := ρ.mat_scalarBlocks r 0 1 0 0
  simp only [zero_smul, one_smul] at h
  rw [HermitianForm.hyperbolic, HermitianForm.hyperbolic, form_ofMatrix,
    HermitianForm.ofMatrix_reindex, Equiv.symm_symm, h]

theorem form_isNonsingular {a : HermitianForm (1 : FreeAbelian n →* ℤˣ) k ι}
    (ha : a.IsNonsingular) : (ρ.form a).IsNonsingular := by
  obtain ⟨P, _, hPa⟩ := ha
  refine ⟨ρ.mapGL ι P, simpleGL_freeAbelian _, ?_⟩
  change ρ.mat P.val = _
  obtain ⟨ψ, rfl⟩ := a.exists_ofMatrix
  rw [hPa, form_ofMatrix, HermitianForm.gram_ofMatrix, HermitianForm.gram_ofMatrix, mat_add,
    mat_zsmul, mat_conjTranspose]

theorem form_isIsometric {a : HermitianForm (1 : FreeAbelian n →* ℤˣ) k ι}
    {b : HermitianForm (1 : FreeAbelian n →* ℤˣ) k κ} (h : a.IsIsometric b) :
    (ρ.form a).IsIsometric (ρ.form b) := by
  obtain ⟨f, P, _, h⟩ := (HermitianForm.isIsometric_iff a b).1 h
  refine (HermitianForm.isIsometric_iff _ _).2
    ⟨f.prodCongr (Equiv.refl _), ρ.mapGL κ P, simpleGL_freeAbelian _, ?_⟩
  change (ρ.form b).comp (ρ.mat P.val) = _
  rw [← form_comp, h, form_reindex]

end Form

section Even

variable {k : ℕ}

def simple (a : SimpleHermitianForm (1 : FreeAbelian n →* ℤˣ) k) :
    SimpleHermitianForm (1 : FreeAbelian m →* ℤˣ) k :=
  ⟨a.rank * d, (ρ.form a.form).reindex finProdFinEquiv,
    (ρ.form_isNonsingular a.isNonsingular).reindex _⟩

theorem isIsometric_simple (a : SimpleHermitianForm (1 : FreeAbelian n →* ℤˣ) k) :
    (ρ.form a.form).IsIsometric (ρ.simple a).form :=
  HermitianForm.isIsometric_reindex _ _

theorem isIsometric_stabilized (a : SimpleHermitianForm (1 : FreeAbelian n →* ℤˣ) k) (r : ℕ) :
    (ρ.form (a.form.sum (HermitianForm.hyperbolic _ k r))).IsIsometric
      ((ρ.simple a).form.sum (HermitianForm.hyperbolic _ k (r * d))) := by
  rw [form_sum, form_hyperbolic]
  exact (HermitianForm.isIsometric_reindex _ _).symm.trans
    ((ρ.isIsometric_simple a).sum (HermitianForm.isIsometric_reindex _ _).symm)

theorem simple_congr {a b : SimpleHermitianForm (1 : FreeAbelian n →* ℤˣ) k}
    (h : IsStablyIsometric a b) : IsStablyIsometric (ρ.simple a) (ρ.simple b) := by
  obtain ⟨r, s, h⟩ := h
  exact ⟨r * d, s * d, (ρ.isIsometric_stabilized a r).symm.trans
    ((ρ.form_isIsometric h).trans (ρ.isIsometric_stabilized b s))⟩

def evenMap (k : ℕ) :
    EvenLGroup (1 : FreeAbelian n →* ℤˣ) k →+ EvenLGroup (1 : FreeAbelian m →* ℤˣ) k :=
  AddMonoidHom.mk' (Quotient.map ρ.simple fun _ _ h => ρ.simple_congr h) fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    refine EvenLGroup.mk_eq_mk (SimpleHermitianForm.isStablyIsometric_of_isIsometric ?_)
    have h : (ρ.form (a.add b).form).IsIsometric ((ρ.simple a).add (ρ.simple b)).form := by
      change (ρ.form ((a.form.sum b.form).reindex finSumFinEquiv)).IsIsometric
        (((ρ.simple a).form.sum (ρ.simple b).form).reindex finSumFinEquiv)
      rw [form_reindex, form_sum]
      exact (HermitianForm.isIsometric_reindex _ _).symm.trans
        ((HermitianForm.isIsometric_reindex _ _).symm.trans
          (((ρ.isIsometric_simple a).sum (ρ.isIsometric_simple b)).trans
            (HermitianForm.isIsometric_reindex _ _)))
    exact (ρ.isIsometric_simple (a.add b)).symm.trans h

theorem evenMap_mk (a : SimpleHermitianForm (1 : FreeAbelian n →* ℤˣ) k) :
    ρ.evenMap k (EvenLGroup.mk a) = EvenLGroup.mk (ρ.simple a) := rfl

end Even

section Odd

variable (k r : ℕ)

def suMap : SU (1 : FreeAbelian n →* ℤˣ) k r →* SU (1 : FreeAbelian m →* ℤˣ) k (r * d) :=
  ((reindexGL (w := (1 : FreeAbelian m →* ℤˣ)) (planeIndex r d)).comp
    ((ρ.mapGL (Fin r ⊕ Fin r)).comp (SU _ k r).subtype)).codRestrict (SU _ k (r * d)) fun U => by
    refine ⟨(mem_unitaryGroup_iff_comp _ _).2 ?_, simpleGL_freeAbelian _⟩
    have h := congrArg ρ.form ((mem_unitaryGroup_iff_comp _ _).1 U.2.1)
    rw [form_comp, form_hyperbolic] at h
    have h' := congrArg (HermitianForm.reindex (planeIndex r d)) h
    rw [HermitianForm.reindex_comp, HermitianForm.reindex_symm_reindex] at h'
    refine Eq.trans ?_ h'
    exact congrArg _ (val_reindexGL (planeIndex r d) (ρ.mapGL _ U.1))

variable {k r}

theorem val_suMap (U : SU (1 : FreeAbelian n →* ℤˣ) k r) :
    (ρ.suMap k r U).1.val =
      (ρ.mat U.1.val).submatrix (planeIndex r d).symm (planeIndex r d).symm :=
  val_reindexGL (planeIndex r d) (ρ.mapGL _ U.1)

theorem val_suMap_apply (U : SU (1 : FreeAbelian n →* ℤˣ) k r) (a b : Fin r ⊕ Fin r)
    (u v : Fin d) :
    (ρ.suMap k r U).1.val (planeIndex r d (a, u)) (planeIndex r d (b, v)) =
      ρ.toRingHom (U.1.val a b) u v := by
  rw [val_suMap, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

theorem val_suMap_blocks (U : SU (1 : FreeAbelian n →* ℤˣ) k r) :
    (ρ.suMap k r U).1.val = fromBlocks
      ((ρ.mat (blockMatrix U.1).toBlocks₁₁).submatrix finProdFinEquiv.symm finProdFinEquiv.symm)
      ((ρ.mat (blockMatrix U.1).toBlocks₁₂).submatrix finProdFinEquiv.symm finProdFinEquiv.symm)
      ((ρ.mat (blockMatrix U.1).toBlocks₂₁).submatrix finProdFinEquiv.symm finProdFinEquiv.symm)
      ((ρ.mat (blockMatrix U.1).toBlocks₂₂).submatrix finProdFinEquiv.symm
        finProdFinEquiv.symm) := by
  rw [val_suMap]
  conv_lhs => rw [show U.1.val = blockMatrix U.1 from rfl, ← fromBlocks_toBlocks (blockMatrix U.1),
    mat_fromBlocks]
  refine Matrix.ext fun x y => ?_
  rcases x with x | x <;> rcases y with y | y <;> rfl

theorem suMap_mem_TU {U : SU (1 : FreeAbelian n →* ℤˣ) k r} (hU : U ∈ TU _ k r) :
    ρ.suMap k r U ∈ TU _ k (r * d) := by
  obtain ⟨h0, A, _, hAU⟩ := hU
  refine ⟨?_, reindexGL (w := (1 : FreeAbelian m →* ℤˣ)) finProdFinEquiv (ρ.mapGL (Fin r) A),
    simpleGL_freeAbelian _, ?_⟩
  · change (ρ.suMap k r U).1.val.toBlocks₂₁ = 0
    rw [val_suMap_blocks, toBlocks_fromBlocks₂₁, h0, mat_zero, submatrix_zero]
    rfl
  · change _ = (ρ.suMap k r U).1.val.toBlocks₁₁
    rw [val_suMap_blocks, toBlocks_fromBlocks₁₁, ← hAU]
    exact val_reindexGL finProdFinEquiv (ρ.mapGL (Fin r) A)

theorem suMap_sigmaSU (r : ℕ) : ρ.suMap k r (sigmaSU _ k r) = sigmaSU _ k (r * d) := by
  refine Subtype.ext (Units.ext ?_)
  have h := ρ.mat_scalarBlocks r 0 1 (sign k) 0
  simp only [zero_smul, one_smul] at h
  rw [val_suMap]
  change (ρ.mat (fromBlocks 0 1 (sign k • 1) 0)).submatrix _ _ = fromBlocks 0 1 (sign k • 1) 0
  rw [h, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]

theorem suMap_suInclusion {s : ℕ} (h : r ≤ s) (U : SU (1 : FreeAbelian n →* ℤˣ) k r) :
    ρ.suMap k s (suInclusion _ k h U) =
      suInclusion _ k (Nat.mul_le_mul_right d h) (ρ.suMap k r U) := by
  refine Subtype.ext (Units.ext (Eq.symm ?_))
  have key (a : Fin r ⊕ Fin r) (u : Fin d) :
      planeEmbedding (Nat.mul_le_mul_right d h) (planeIndex r d (a, u)) =
        planeIndex s d (planeEmbedding h a, u) := by
    rcases a with a | a <;> rfl
  have hval (a b : Fin s ⊕ Fin s) (u v : Fin d) :
      (ρ.suMap k s (suInclusion _ k h U)).1.val (planeIndex s d (a, u)) (planeIndex s d (b, v)) =
        ρ.toRingHom (extendMatrix (planeEmbedding h) U.1.val a b) u v :=
    ρ.val_suMap_apply _ a b u v
  have hone (a b : Fin s ⊕ Fin s) (u v : Fin d) :
      ρ.toRingHom ((1 : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) (LaurentRing n)) a b) u v =
        (1 : Matrix (Fin (s * d) ⊕ Fin (s * d)) (Fin (s * d) ⊕ Fin (s * d)) (LaurentRing m))
          (planeIndex s d (a, u)) (planeIndex s d (b, v)) := by
    change ρ.mat (1 : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) (LaurentRing n)) (a, u) (b, v) = _
    rw [mat_one]
    simp only [one_apply, (planeIndex s d).injective.eq_iff]
  have hrange (a : Fin s ⊕ Fin s) (u : Fin d)
      (ha : planeIndex s d (a, u) ∉ Set.range (planeEmbedding (Nat.mul_le_mul_right d h))) :
      a ∉ Set.range (planeEmbedding h) := by
    rintro ⟨a', rfl⟩
    exact ha ⟨planeIndex r d (a', u), key a' u⟩
  refine extendMatrix_eq_of _ _ _ (Matrix.ext fun i j => ?_) (fun i hi j => ?_) fun i j hj => ?_
  · obtain ⟨⟨a, u⟩, rfl⟩ := (planeIndex r d).surjective i
    obtain ⟨⟨b, v⟩, rfl⟩ := (planeIndex r d).surjective j
    rw [submatrix_apply, key, key, hval, extendMatrix_apply]
    exact (ρ.val_suMap_apply U a b u v).symm
  · obtain ⟨⟨a, u⟩, rfl⟩ := (planeIndex s d).surjective i
    obtain ⟨⟨b, v⟩, rfl⟩ := (planeIndex s d).surjective j
    rw [hval, extendMatrix_apply_left _ _ (hrange a u hi), hone]
  · obtain ⟨⟨a, u⟩, rfl⟩ := (planeIndex s d).surjective i
    obtain ⟨⟨b, v⟩, rfl⟩ := (planeIndex s d).surjective j
    rw [hval, extendMatrix_apply_right _ _ _ (hrange b v hj), hone]

def stableMap (k : ℕ) :
    StableSU (1 : FreeAbelian n →* ℤˣ) k →* StableSU (1 : FreeAbelian m →* ℤˣ) k where
  toFun := DirectLimit.lift (fun _ _ h => suInclusion _ k h)
    (fun r U => StableSU.of _ k (r * d) (ρ.suMap k r U)) fun r s h U => by
      rw [suMap_suInclusion, StableSU.of_suInclusion]
  map_one' := by
    rw [← map_one (StableSU.of (1 : FreeAbelian n →* ℤˣ) k 0)]
    change StableSU.of _ k (0 * d) (ρ.suMap k 0 1) = 1
    rw [map_one, map_one]
  map_mul' x y := by
    obtain ⟨r, U, V, rfl, rfl⟩ := StableSU.exists_of₂ x y
    rw [← map_mul]
    change StableSU.of _ k (r * d) (ρ.suMap k r (U * V)) =
      StableSU.of _ k (r * d) (ρ.suMap k r U) * StableSU.of _ k (r * d) (ρ.suMap k r V)
    rw [map_mul, map_mul]

theorem RU_le_comap (k : ℕ) : RU _ k ≤ (RU _ k).comap (ρ.stableMap k) := by
  refine (Subgroup.closure_le _).2 ?_
  rintro x (hx | hx)
  · obtain ⟨r, U, hU, rfl⟩ := Set.mem_iUnion.1 hx
    exact StableSU.of_TU_mem_RU (ρ.suMap_mem_TU hU)
  · obtain rfl := hx
    change StableSU.of _ k (1 * d) (ρ.suMap k 1 (sigmaSU _ k 1)) ∈ RU _ k
    rw [suMap_sigmaSU]
    exact of_sigmaSU_mem_RU _

def oddMap (k : ℕ) :
    OddLGroup (1 : FreeAbelian n →* ℤˣ) k →+ OddLGroup (1 : FreeAbelian m →* ℤˣ) k :=
  MonoidHom.toAdditive (QuotientGroup.map (RU _ k) (RU _ k) (ρ.stableMap k) (ρ.RU_le_comap k))

theorem oddMap_mk (U : SU (1 : FreeAbelian n →* ℤˣ) k r) :
    ρ.oddMap k (OddLGroup.mk U) = OddLGroup.mk (ρ.suMap k r U) := rfl

end Odd

def lMap : ∀ j k : ℕ, WallLAux (FreeAbelian n) j k →+ WallLAux (FreeAbelian m) j k
  | 0, k => ρ.evenMap k
  | 1, k => ρ.oddMap k
  | j + 2, k => lMap j (k + 1)

def comp {n m p d e : ℕ} (ρ₂ : MatrixRep m p e) (ρ₁ : MatrixRep n m d) : MatrixRep n p (d * e) where
  toRingHom := (reindexRingEquiv (LaurentRing p) finProdFinEquiv).toRingHom.comp
    ((ρ₂.matRingHom (Fin d)).comp ρ₁.toRingHom)
  map_star a := by
    change (ρ₂.mat (ρ₁.toRingHom (star a))).submatrix finProdFinEquiv.symm finProdFinEquiv.symm =
      ((ρ₂.mat (ρ₁.toRingHom a)).submatrix finProdFinEquiv.symm finProdFinEquiv.symm)ᴴ
    rw [ρ₁.map_star, ρ₂.mat_conjTranspose, conjTranspose_submatrix]

theorem _root_.Novikov.Wall.OddLGroup.mk_embSU {π : Type*} [Group π] {w : π →* ℤˣ} {k s t : ℕ}
    (f : Fin s ↪ Fin t) (U : SU w k s) :
    OddLGroup.mk (embSU w k f U) = OddLGroup.mk U := by
  have h : s ≤ t := by simpa using Fintype.card_le_of_embedding f
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair f (Fin.castLEEmb h) f.injective
    (Fin.castLEEmb h).injective
  have hf : f.trans σ.toEmbedding = Fin.castLEEmb h := Function.Embedding.ext hσ
  have key := congrArg (fun x => (QuotientGroup.mk (StableSU.of w k t x) : StableSU w k ⧸ RU w k))
    (permSU_conj σ f U)
  simp only [hf, map_mul, QuotientGroup.mk_mul, StableSU.of_embSU_castLE] at key
  rw [mul_comm] at key
  exact congrArg Additive.ofMul (mul_right_cancel key).symm

theorem _root_.Novikov.Wall.OddLGroup.mk_eq_of_apply {π : Type*} [Group π] {w : π →* ℤˣ}
    {k s t : ℕ} {U : SU w k s} {V : SU w k t} (σ : Fin s ≃ Fin t)
    (h : ∀ x y, V.1.val (σ.sumCongr σ x) (σ.sumCongr σ y) = U.1.val x y) :
    OddLGroup.mk V = OddLGroup.mk U := by
  have hV : V = embSU w k σ.toEmbedding U := by
    refine Subtype.ext (Units.ext ?_)
    have h' : V.1.val = U.1.val.submatrix (σ.sumCongr σ).symm (σ.sumCongr σ).symm := by
      refine Matrix.ext fun x y => ?_
      rw [submatrix_apply, ← h, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact h'.trans (val_reindexGL (σ.sumCongr σ) U.1).symm
  rw [hV, OddLGroup.mk_embSU]

theorem _root_.Novikov.Wall.OddLGroup.mk_sumSU {π : Type*} [Group π] {w : π →* ℤˣ} {k r s : ℕ}
    (U : SU w k r) (V : SU w k s) :
    OddLGroup.mk (sumSU U V) = OddLGroup.mk U + OddLGroup.mk V := by
  have h : OddLGroup.mk (sumSU U V) =
      OddLGroup.mk (embSU w k (leftPlanes r s) U) +
        OddLGroup.mk (embSU w k (rightPlanes r s) V) := by
    unfold OddLGroup.mk sumSU
    rw [map_mul, QuotientGroup.mk_mul, ofMul_mul]
    rfl
  rw [h, OddLGroup.mk_embSU, OddLGroup.mk_embSU]

theorem form_comp_rep {n m p d e : ℕ} (ρ₂ : MatrixRep m p e) (ρ₁ : MatrixRep n m d) {k : ℕ}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : HermitianForm (1 : FreeAbelian n →* ℤˣ) k ι) :
    (ρ₂.comp ρ₁).form a = (ρ₂.form (ρ₁.form a)).reindex
      ((Equiv.prodAssoc ι (Fin d) (Fin e)).trans
        ((Equiv.refl ι).prodCongr finProdFinEquiv)) := by
  obtain ⟨ψ, rfl⟩ := a.exists_ofMatrix
  rw [form_ofMatrix, form_ofMatrix, form_ofMatrix, HermitianForm.ofMatrix_reindex]
  rfl

theorem evenMap_comp {n m p d e : ℕ} (ρ₂ : MatrixRep m p e) (ρ₁ : MatrixRep n m d) {k : ℕ}
    (x : EvenLGroup (1 : FreeAbelian n →* ℤˣ) k) :
    ρ₂.evenMap k (ρ₁.evenMap k x) = (ρ₂.comp ρ₁).evenMap k x := by
  induction x using Quot.ind with | _ a =>
  refine EvenLGroup.mk_eq_mk (SimpleHermitianForm.isStablyIsometric_of_isIsometric ?_)
  refine (ρ₂.isIsometric_simple (ρ₁.simple a)).symm.trans ?_
  refine (ρ₂.form_isIsometric (ρ₁.isIsometric_simple a).symm).trans ?_
  refine HermitianForm.IsIsometric.trans ?_ ((ρ₂.comp ρ₁).isIsometric_simple a)
  rw [form_comp_rep]
  exact HermitianForm.isIsometric_reindex _ _

theorem oddMap_comp {n m p d e : ℕ} (ρ₂ : MatrixRep m p e) (ρ₁ : MatrixRep n m d) {k : ℕ}
    (x : OddLGroup (1 : FreeAbelian n →* ℤˣ) k) :
    ρ₂.oddMap k (ρ₁.oddMap k x) = (ρ₂.comp ρ₁).oddMap k x := by
  obtain ⟨r, U, rfl⟩ := OddLGroup.exists_mk x
  rw [oddMap_mk, oddMap_mk, oddMap_mk]
  let τ : Fin (r * d * e) ≃ Fin (r * (d * e)) :=
    finProdFinEquiv.symm.trans <| (finProdFinEquiv.symm.prodCongr (Equiv.refl _)).trans <|
      (Equiv.prodAssoc _ _ _).trans <| ((Equiv.refl _).prodCongr finProdFinEquiv).trans
        finProdFinEquiv
  have hτ (a : Fin r ⊕ Fin r) (u : Fin d) (v : Fin e) :
      τ.sumCongr τ (planeIndex (r * d) e (planeIndex r d (a, u), v)) =
        planeIndex r (d * e) (a, finProdFinEquiv (u, v)) := by
    rcases a with a | a <;>
      simp only [τ, planeIndex_inl, planeIndex_inr, Equiv.sumCongr_apply, Sum.map_inl,
        Sum.map_inr, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodCongr_apply,
        Prod.map_apply, Equiv.prodAssoc_apply, Equiv.refl_apply]
  refine (OddLGroup.mk_eq_of_apply τ fun x y => ?_).symm
  obtain ⟨⟨x, v⟩, rfl⟩ := (planeIndex (r * d) e).surjective x
  obtain ⟨⟨a, u⟩, rfl⟩ := (planeIndex r d).surjective x
  obtain ⟨⟨y, t⟩, rfl⟩ := (planeIndex (r * d) e).surjective y
  obtain ⟨⟨b, s⟩, rfl⟩ := (planeIndex r d).surjective y
  rw [hτ, hτ, val_suMap_apply, val_suMap_apply, val_suMap_apply]
  change ρ₂.toRingHom (ρ₁.toRingHom (U.1.val a b)
    (finProdFinEquiv.symm (finProdFinEquiv (u, v))).1
    (finProdFinEquiv.symm (finProdFinEquiv (s, t))).1)
    (finProdFinEquiv.symm (finProdFinEquiv (u, v))).2
    (finProdFinEquiv.symm (finProdFinEquiv (s, t))).2 = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

theorem lMap_comp {n m p d e : ℕ} (ρ₂ : MatrixRep m p e) (ρ₁ : MatrixRep n m d) :
    ∀ (j k : ℕ) (x : WallLAux (FreeAbelian n) j k),
      ρ₂.lMap j k (ρ₁.lMap j k x) = (ρ₂.comp ρ₁).lMap j k x
  | 0, _, x => evenMap_comp ρ₂ ρ₁ x
  | 1, _, x => oddMap_comp ρ₂ ρ₁ x
  | j + 2, k, x => lMap_comp ρ₂ ρ₁ j (k + 1) x

section Reindex

variable {n m d d' : ℕ} (ρ : MatrixRep n m d) (ρ' : MatrixRep n m d') (τ : Fin d ≃ Fin d')
  (h : ∀ a u v, ρ'.toRingHom a (τ u) (τ v) = ρ.toRingHom a u v)

include h

theorem evenMap_reindex {k : ℕ} (x : EvenLGroup (1 : FreeAbelian n →* ℤˣ) k) :
    ρ'.evenMap k x = ρ.evenMap k x := by
  induction x using Quot.ind with | _ a =>
  refine EvenLGroup.mk_eq_mk (SimpleHermitianForm.isStablyIsometric_of_isIsometric ?_)
  refine (ρ'.isIsometric_simple a).symm.trans
    (HermitianForm.IsIsometric.trans ?_ (ρ.isIsometric_simple a))
  have hf : ρ'.form a.form = (ρ.form a.form).reindex ((Equiv.refl _).prodCongr τ) := by
    obtain ⟨ψ, hψ⟩ := a.form.exists_ofMatrix
    rw [hψ, form_ofMatrix, form_ofMatrix, HermitianForm.ofMatrix_reindex]
    refine congrArg _ (Matrix.ext fun ⟨i, u⟩ ⟨j, v⟩ => ?_)
    obtain ⟨u, rfl⟩ := τ.surjective u
    obtain ⟨v, rfl⟩ := τ.surjective v
    change ρ'.toRingHom (ψ i j) (τ u) (τ v) =
      ρ.toRingHom (ψ i j) (τ.symm (τ u)) (τ.symm (τ v))
    rw [h, τ.symm_apply_apply, τ.symm_apply_apply]
  rw [hf]
  exact (HermitianForm.isIsometric_reindex _ _).symm

theorem oddMap_reindex {k : ℕ} (x : OddLGroup (1 : FreeAbelian n →* ℤˣ) k) :
    ρ'.oddMap k x = ρ.oddMap k x := by
  obtain ⟨r, U, rfl⟩ := OddLGroup.exists_mk x
  rw [oddMap_mk, oddMap_mk]
  let σ : Fin (r * d) ≃ Fin (r * d') :=
    finProdFinEquiv.symm.trans <| ((Equiv.refl _).prodCongr τ).trans finProdFinEquiv
  have hσ (a : Fin r ⊕ Fin r) (u : Fin d) :
      σ.sumCongr σ (planeIndex r d (a, u)) = planeIndex r d' (a, τ u) := by
    rcases a with a | a <;>
      simp only [σ, planeIndex_inl, planeIndex_inr, Equiv.sumCongr_apply, Sum.map_inl,
        Sum.map_inr, Equiv.trans_apply, Equiv.symm_apply_apply] <;> rfl
  refine OddLGroup.mk_eq_of_apply σ fun x y => ?_
  obtain ⟨⟨a, u⟩, rfl⟩ := (planeIndex r d).surjective x
  obtain ⟨⟨b, v⟩, rfl⟩ := (planeIndex r d).surjective y
  rw [hσ, hσ, val_suMap_apply, val_suMap_apply, h]

theorem lMap_reindex :
    ∀ (j k : ℕ) (x : WallLAux (FreeAbelian n) j k), ρ'.lMap j k x = ρ.lMap j k x
  | 0, _, x => evenMap_reindex ρ ρ' τ h x
  | 1, _, x => oddMap_reindex ρ ρ' τ h x
  | j + 2, k, x => lMap_reindex j (k + 1) x

end Reindex

section Sum

variable {n m d₁ d₂ : ℕ} (ρ : MatrixRep n m (d₁ + d₂)) (ρ₁ : MatrixRep n m d₁)
  (ρ₂ : MatrixRep n m d₂)
  (h₁₁ : ∀ a u v, ρ.toRingHom a (finSumFinEquiv (.inl u)) (finSumFinEquiv (.inl v)) =
    ρ₁.toRingHom a u v)
  (h₁₂ : ∀ a u v, ρ.toRingHom a (finSumFinEquiv (.inl u)) (finSumFinEquiv (.inr v)) = 0)
  (h₂₁ : ∀ a u v, ρ.toRingHom a (finSumFinEquiv (.inr u)) (finSumFinEquiv (.inl v)) = 0)
  (h₂₂ : ∀ a u v, ρ.toRingHom a (finSumFinEquiv (.inr u)) (finSumFinEquiv (.inr v)) =
    ρ₂.toRingHom a u v)

include h₁₁ h₁₂ h₂₁ h₂₂

theorem evenMap_sum {k : ℕ} (x : EvenLGroup (1 : FreeAbelian n →* ℤˣ) k) :
    ρ.evenMap k x = ρ₁.evenMap k x + ρ₂.evenMap k x := by
  induction x using Quot.ind with | _ a =>
  refine EvenLGroup.mk_eq_mk (SimpleHermitianForm.isStablyIsometric_of_isIsometric ?_)
  have hf : ρ.form a.form = ((ρ₁.form a.form).sum (ρ₂.form a.form)).reindex
      ((Equiv.prodSumDistrib _ _ _).symm.trans ((Equiv.refl _).prodCongr finSumFinEquiv)) := by
    obtain ⟨ψ, hψ⟩ := a.form.exists_ofMatrix
    rw [hψ, form_ofMatrix, form_ofMatrix, form_ofMatrix, HermitianForm.ofMatrix_sum,
      HermitianForm.ofMatrix_reindex]
    refine congrArg _ (Matrix.ext fun ⟨i, u⟩ ⟨j, v⟩ => ?_)
    obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective u
    obtain ⟨v, rfl⟩ := finSumFinEquiv.surjective v
    have hs (i : Fin a.rank) (u : Fin d₁ ⊕ Fin d₂) :
        ((Equiv.prodSumDistrib _ _ _).symm.trans
          ((Equiv.refl _).prodCongr finSumFinEquiv)).symm (i, finSumFinEquiv u) =
            Equiv.prodSumDistrib _ _ _ (i, u) := by
      rw [Equiv.symm_apply_eq, Equiv.trans_apply, Equiv.symm_apply_apply]
      rfl
    change ρ.toRingHom (ψ i j) (finSumFinEquiv u) (finSumFinEquiv v) =
      fromBlocks (ρ₁.mat ψ) 0 0 (ρ₂.mat ψ) _ _
    rw [hs, hs]
    rcases u with u | u <;> rcases v with v | v
    · exact h₁₁ _ _ _
    · exact h₁₂ _ _ _
    · exact h₂₁ _ _ _
    · exact h₂₂ _ _ _
  have h : (ρ.form a.form).IsIsometric ((ρ₁.simple a).add (ρ₂.simple a)).form := by
    rw [hf]
    exact (HermitianForm.isIsometric_reindex _ _).symm.trans
      (((ρ₁.isIsometric_simple a).sum (ρ₂.isIsometric_simple a)).trans
        (HermitianForm.isIsometric_reindex _ _))
  exact (ρ.isIsometric_simple a).symm.trans h

theorem oddMap_sum {k : ℕ} (x : OddLGroup (1 : FreeAbelian n →* ℤˣ) k) :
    ρ.oddMap k x = ρ₁.oddMap k x + ρ₂.oddMap k x := by
  obtain ⟨r, U, rfl⟩ := OddLGroup.exists_mk x
  rw [oddMap_mk, oddMap_mk, oddMap_mk, ← OddLGroup.mk_sumSU]
  set V₁ := ρ₁.suMap k r U with hV₁
  set V₂ := ρ₂.suMap k r U with hV₂
  let σ : Fin (r * d₁ + r * d₂) ≃ Fin (r * (d₁ + d₂)) :=
    finSumFinEquiv.symm.trans <| (finProdFinEquiv.symm.sumCongr finProdFinEquiv.symm).trans <|
      (Equiv.prodSumDistrib _ _ _).symm.trans <|
        ((Equiv.refl _).prodCongr finSumFinEquiv).trans finProdFinEquiv
  let I := sumIndex (r * d₁) (r * d₂)
  have hl (a : Fin r ⊕ Fin r) (u : Fin d₁) :
      σ.sumCongr σ (I (Sum.map Sum.inl Sum.inl (planeIndex r d₁ (a, u)))) =
        planeIndex r (d₁ + d₂) (a, finSumFinEquiv (.inl u)) := by
    rcases a with a | a <;>
      simp only [σ, I, sumIndex, planeIndex_inl, planeIndex_inr, Equiv.sumCongr_apply,
        Sum.map_inl, Sum.map_inr, Equiv.trans_apply, Equiv.symm_apply_apply] <;> rfl
  have hr (a : Fin r ⊕ Fin r) (u : Fin d₂) :
      σ.sumCongr σ (I (Sum.map Sum.inr Sum.inr (planeIndex r d₂ (a, u)))) =
        planeIndex r (d₁ + d₂) (a, finSumFinEquiv (.inr u)) := by
    rcases a with a | a <;>
      simp only [σ, I, sumIndex, planeIndex_inl, planeIndex_inr, Equiv.sumCongr_apply,
        Sum.map_inl, Sum.map_inr, Equiv.trans_apply, Equiv.symm_apply_apply] <;> rfl
  have cover (x : Fin (r * d₁ + r * d₂) ⊕ Fin (r * d₁ + r * d₂)) :
      (∃ a u, x = I (Sum.map Sum.inl Sum.inl (planeIndex r d₁ (a, u)))) ∨
        ∃ a u, x = I (Sum.map Sum.inr Sum.inr (planeIndex r d₂ (a, u))) := by
    obtain ⟨z, rfl⟩ := I.surjective x
    have left (y : Fin (r * d₁) ⊕ Fin (r * d₁)) : ∃ a u, I (Sum.map Sum.inl Sum.inl y) =
        I (Sum.map Sum.inl Sum.inl (planeIndex r d₁ (a, u))) := by
      obtain ⟨⟨a, u⟩, rfl⟩ := (planeIndex r d₁).surjective y
      exact ⟨a, u, rfl⟩
    have right (y : Fin (r * d₂) ⊕ Fin (r * d₂)) : ∃ a u, I (Sum.map Sum.inr Sum.inr y) =
        I (Sum.map Sum.inr Sum.inr (planeIndex r d₂ (a, u))) := by
      obtain ⟨⟨a, u⟩, rfl⟩ := (planeIndex r d₂).surjective y
      exact ⟨a, u, rfl⟩
    rcases z with (i | i) | (i | i)
    · exact Or.inl (left (.inl i))
    · exact Or.inr (right (.inl i))
    · exact Or.inl (left (.inr i))
    · exact Or.inr (right (.inr i))
  have hsum (z z' : (Fin (r * d₁) ⊕ Fin (r * d₂)) ⊕ (Fin (r * d₁) ⊕ Fin (r * d₂))) :
      (sumSU V₁ V₂).1.val (I z) (I z') = blockSum V₁.1.val V₂.1.val z z' := by
    rw [← val_sumSU V₁ V₂]
    rfl
  refine OddLGroup.mk_eq_of_apply σ fun x y => ?_
  rcases cover x with ⟨a, u, rfl⟩ | ⟨a, u, rfl⟩ <;>
    rcases cover y with ⟨b, v, rfl⟩ | ⟨b, v, rfl⟩
  · rw [hl, hl, val_suMap_apply, h₁₁, hsum, hV₁, ← val_suMap_apply ρ₁]
    rcases a with a | a <;> rcases b with b | b <;> rfl
  · rw [hl, hr, val_suMap_apply, h₁₂, hsum]
    rcases a with a | a <;> rcases b with b | b <;> rfl
  · rw [hr, hl, val_suMap_apply, h₂₁, hsum]
    rcases a with a | a <;> rcases b with b | b <;> rfl
  · rw [hr, hr, val_suMap_apply, h₂₂, hsum, hV₂, ← val_suMap_apply ρ₂]
    rcases a with a | a <;> rcases b with b | b <;> rfl

theorem lMap_sum :
    ∀ (j k : ℕ) (x : WallLAux (FreeAbelian n) j k),
      ρ.lMap j k x = ρ₁.lMap j k x + ρ₂.lMap j k x
  | 0, _, x => evenMap_sum ρ ρ₁ ρ₂ h₁₁ h₁₂ h₂₁ h₂₂ x
  | 1, _, x => oddMap_sum ρ ρ₁ ρ₂ h₁₁ h₁₂ h₂₁ h₂₂ x
  | j + 2, k, x => lMap_sum j (k + 1) x

end Sum

end MatrixRep

end Novikov.Wall

namespace Novikov.WallSurgery.Tori

open Matrix
open scoped Matrix
open Novikov.Wall

variable {n : ℕ} (l : Fin n → ℕ) (hl : ∀ i, l i ≠ 0)

def cosetRem (g : Fin n → ℤ) (v : ∀ i, Fin (l i)) : ∀ i, Fin (l i) := fun i =>
  ⟨((g i + v i) % (l i : ℤ)).toNat, by
    have h := hl i
    have h1 := Int.emod_nonneg (g i + v i) (show (l i : ℤ) ≠ 0 by omega)
    have h2 := Int.emod_lt_of_pos (g i + v i) (show (0 : ℤ) < l i by omega)
    omega⟩

def cosetQuot (g : Fin n → ℤ) (v : ∀ i, Fin (l i)) : Fin n → ℤ := fun i =>
  (g i + v i) / (l i : ℤ)

theorem coset_spec (g : Fin n → ℤ) (v : ∀ i, Fin (l i)) (i : Fin n) :
    (cosetRem l hl g v i : ℤ) + l i * cosetQuot l g v i = g i + v i := by
  have h := hl i
  change ((((g i + v i) % (l i : ℤ)).toNat : ℕ) : ℤ) + l i * ((g i + v i) / (l i : ℤ)) = _
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (show (l i : ℤ) ≠ 0 by omega)),
    Int.emod_add_mul_ediv]

theorem coset_unique (g : Fin n → ℤ) (v u : ∀ i, Fin (l i)) (q : Fin n → ℤ)
    (h : ∀ i, (u i : ℤ) + l i * q i = g i + v i) :
    cosetRem l hl g v = u ∧ cosetQuot l g v = q := by
  have main (i : Fin n) : (g i + v i) % (l i : ℤ) = u i ∧ (g i + v i) / (l i : ℤ) = q i := by
    have h0 : (l i : ℤ) ≠ 0 := by have := hl i; omega
    have h1 : (0 : ℤ) ≤ u i := by omega
    have h2 : (u i : ℤ) < l i := by have := (u i).isLt; omega
    rw [← h i, Int.add_mul_emod_self_left, Int.emod_eq_of_lt h1 h2,
      Int.add_mul_ediv_left _ _ h0, Int.ediv_eq_zero_of_lt h1 h2, zero_add]
    exact ⟨rfl, rfl⟩
  refine ⟨funext fun i => Fin.ext ?_, funext fun i => (main i).2⟩
  change ((g i + v i) % (l i : ℤ)).toNat = u i
  rw [(main i).1, Int.toNat_natCast]

def cosetMatrix (g : FreeAbelian n) :
    Matrix (∀ i, Fin (l i)) (∀ i, Fin (l i)) (MonoidAlgebra ℤ (FreeAbelian n)) :=
  Matrix.of fun u v =>
    if cosetRem l hl g.toAdd v = u then
      MonoidAlgebra.single (Multiplicative.ofAdd (cosetQuot l g.toAdd v)) 1
    else 0

def cosetHom : FreeAbelian n →*
    Matrix (∀ i, Fin (l i)) (∀ i, Fin (l i)) (MonoidAlgebra ℤ (FreeAbelian n)) where
  toFun := cosetMatrix l hl
  map_one' := by
    refine Matrix.ext fun u v => ?_
    have h := coset_unique l hl (1 : FreeAbelian n).toAdd v v 0 fun i => by simp
    change (if cosetRem l hl (1 : FreeAbelian n).toAdd v = u then
      MonoidAlgebra.single (Multiplicative.ofAdd (cosetQuot l (1 : FreeAbelian n).toAdd v)) 1
      else 0) = (1 : Matrix (∀ i, Fin (l i)) (∀ i, Fin (l i))
        (MonoidAlgebra ℤ (FreeAbelian n))) u v
    rw [h.1, h.2, one_apply, ofAdd_zero, ← MonoidAlgebra.one_def]
    exact if_congr eq_comm rfl rfl
  map_mul' g g' := by
    refine Matrix.ext fun u v => ?_
    set x := cosetRem l hl g'.toAdd v
    have h := coset_unique l hl (g * g').toAdd v (cosetRem l hl g.toAdd x)
      (cosetQuot l g.toAdd x + cosetQuot l g'.toAdd v) fun i => by
        have h1 := coset_spec l hl g'.toAdd v i
        have h2 := coset_spec l hl g.toAdd x i
        rw [toAdd_mul, Pi.add_apply, Pi.add_apply]
        linear_combination h1 + h2
    rw [Matrix.mul_apply, Finset.sum_eq_single x]
    · change (if cosetRem l hl (g * g').toAdd v = u then
          MonoidAlgebra.single (Multiplicative.ofAdd (cosetQuot l (g * g').toAdd v)) 1 else 0) =
        (if cosetRem l hl g.toAdd x = u then
          MonoidAlgebra.single (Multiplicative.ofAdd (cosetQuot l g.toAdd x)) 1 else 0) *
        (if x = x then
          MonoidAlgebra.single (Multiplicative.ofAdd (cosetQuot l g'.toAdd v)) 1 else 0)
      rw [h.1, h.2, ite_eq_left rfl, ite_mul, zero_mul, MonoidAlgebra.single_mul_single, ofAdd_add,
        one_mul]
    · intro y _ hy
      change _ * (if x = y then _ else 0) = 0
      rw [ite_eq_right (Ne.symm hy), mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h

def transferRingHom : LaurentRing n →+* Matrix (Fin (∏ i, l i)) (Fin (∏ i, l i)) (LaurentRing n) :=
  (reindexRingEquiv (LaurentRing n) finPiFinEquiv).toRingHom.comp
    ((OrientedGroupRing.toGroupRing (w := (1 : FreeAbelian n →* ℤˣ))).symm.toRingHom.mapMatrix.comp
      ((MonoidAlgebra.lift ℤ (Matrix (∀ i, Fin (l i)) (∀ i, Fin (l i))
          (MonoidAlgebra ℤ (FreeAbelian n))) (FreeAbelian n) (cosetHom l hl)).toRingHom.comp
        (OrientedGroupRing.toGroupRing (w := (1 : FreeAbelian n →* ℤˣ))).toRingHom))

theorem transferRingHom_monomial (g : FreeAbelian n) (c : ℤ) (u v : ∀ i, Fin (l i)) :
    transferRingHom l hl (monomial g c) (finPiFinEquiv u) (finPiFinEquiv v) =
      if cosetRem l hl g.toAdd v = u then
        monomial (Multiplicative.ofAdd (cosetQuot l g.toAdd v)) c
      else 0 := by
  change OrientedGroupRing.toGroupRing.symm
    (MonoidAlgebra.lift ℤ (Matrix (∀ i, Fin (l i)) (∀ i, Fin (l i))
      (MonoidAlgebra ℤ (FreeAbelian n))) (FreeAbelian n) (cosetHom l hl)
        (MonoidAlgebra.single g c) (finPiFinEquiv.symm (finPiFinEquiv u))
        (finPiFinEquiv.symm (finPiFinEquiv v))) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, MonoidAlgebra.lift_single,
    Matrix.smul_apply]
  change OrientedGroupRing.toGroupRing.symm (c • (if cosetRem l hl g.toAdd v = u then
    MonoidAlgebra.single (Multiplicative.ofAdd (cosetQuot l g.toAdd v)) (1 : ℤ) else 0)) = _
  split_ifs
  · rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rfl
  · rw [smul_zero, map_zero]

theorem transferRingHom_star (a : LaurentRing n) :
    transferRingHom l hl (star a) = (transferRingHom l hl a)ᴴ := by
  induction a using laurent_induction with
  | zero => rw [star_zero, map_zero, conjTranspose_zero]
  | add x y hx hy => rw [star_add, map_add, map_add, conjTranspose_add, hx, hy]
  | single g c =>
    refine Matrix.ext fun i j => ?_
    obtain ⟨u, rfl⟩ := finPiFinEquiv.surjective i
    obtain ⟨v, rfl⟩ := finPiFinEquiv.surjective j
    rw [star_monomial, conjTranspose_apply, transferRingHom_monomial,
      transferRingHom_monomial]
    have flip (g : Fin n → ℤ) (u v : ∀ i, Fin (l i)) (h : cosetRem l hl g u = v) :
        cosetRem l hl (-g) v = u ∧ cosetQuot l (-g) v = -cosetQuot l g u := by
      refine coset_unique l hl _ _ _ _ fun i => ?_
      have h1 := coset_spec l hl g u i
      rw [h] at h1
      rw [Pi.neg_apply, Pi.neg_apply]
      linear_combination -h1
    by_cases h : cosetRem l hl g.toAdd u = v
    · have h' := flip _ _ _ h
      rw [toAdd_inv, ite_eq_left h'.1, ite_eq_left h, h'.2, star_monomial, ofAdd_neg]
    · have h' : ¬cosetRem l hl (g⁻¹).toAdd v = u := fun h' => by
        have := (flip _ _ _ h').1
        rw [toAdd_inv, neg_neg] at this
        exact h this
      rw [ite_eq_right h', ite_eq_right h, star_zero]

def transferRep : MatrixRep n n (∏ i, l i) :=
  ⟨transferRingHom l hl, transferRingHom_star l hl⟩

def transfer (m : ℕ) : WallL (FreeAbelian n) m →+ WallL (FreeAbelian n) m :=
  (transferRep l hl).lMap m 0

def wallMapAux {n m : ℕ} (f : FreeAbelian n →* FreeAbelian m) :
    ∀ j k : ℕ, WallLAux (FreeAbelian n) j k →+ WallLAux (FreeAbelian m) j k
  | 0, _ => EvenLGroup.map (untwisted f)
  | 1, _ => OddLGroup.map (untwisted f)
  | j + 2, k => wallMapAux f j (k + 1)

def inclusion (m : ℕ) : WallL (FreeAbelian n) m →+ WallL (FreeAbelian (n + 1)) m :=
  wallMapAux (freeIncl n) m 0

def scalarRep {n m : ℕ} (f : FreeAbelian n →* FreeAbelian m) (d : ℕ) : MatrixRep n m d where
  toRingHom := (Matrix.scalar (Fin d)).comp (untwisted f).ringHom
  map_star a := by
    change diagonal (fun _ : Fin d => (untwisted f).ringHom (star a)) =
      (diagonal fun _ : Fin d => (untwisted f).ringHom a)ᴴ
    rw [diagonal_conjTranspose, (untwisted f).ringHom_star]
    rfl

theorem scalarRep_apply {n m : ℕ} (f : FreeAbelian n →* FreeAbelian m) (d : ℕ)
    (a : LaurentRing n) (u v : Fin d) :
    (scalarRep f d).toRingHom a u v = if u = v then (untwisted f).ringHom a else 0 := rfl

theorem wallMapAux_eq_lMap {n m : ℕ} (f : FreeAbelian n →* FreeAbelian m) :
    ∀ (j k : ℕ) (x : WallLAux (FreeAbelian n) j k),
      wallMapAux f j k x = (scalarRep f 1).lMap j k x
  | 0, k, x => by
    change EvenLGroup.map (untwisted f) x = (scalarRep f 1).evenMap k x
    induction x using Quot.ind with | _ a =>
    refine EvenLGroup.mk_eq_mk (SimpleHermitianForm.isStablyIsometric_of_isIsometric ?_)
    change (a.form.map (untwisted f)).IsIsometric ((scalarRep f 1).simple a).form
    refine HermitianForm.IsIsometric.trans ?_ ((scalarRep f 1).isIsometric_simple a)
    have h : (scalarRep f 1).form a.form =
        (a.form.map (untwisted f)).reindex (Equiv.prodUnique (Fin a.rank) (Fin 1)).symm := by
      obtain ⟨ψ, hψ⟩ := a.form.exists_ofMatrix
      rw [hψ, MatrixRep.form_ofMatrix, HermitianForm.map_ofMatrix,
        HermitianForm.ofMatrix_reindex]
      refine congrArg _ (Matrix.ext fun ⟨i, u⟩ ⟨j, v⟩ => ?_)
      change (scalarRep f 1).toRingHom (ψ i j) u v = (untwisted f).ringHom (ψ i j)
      rw [scalarRep_apply, ite_eq_left (Subsingleton.elim u v)]
    rw [h]
    exact HermitianForm.isIsometric_reindex _ _
  | 1, k, x => by
    change OddLGroup.map (untwisted f) x = (scalarRep f 1).oddMap k x
    obtain ⟨r, U, rfl⟩ := OddLGroup.exists_mk x
    rw [OddLGroup.map_mk, MatrixRep.oddMap_mk]
    let σ : Fin r ≃ Fin (r * 1) := (Equiv.prodUnique (Fin r) (Fin 1)).symm.trans finProdFinEquiv
    have hσ (a : Fin r ⊕ Fin r) : σ.sumCongr σ a = planeIndex r 1 (a, 0) := by
      rcases a with a | a <;> rfl
    refine (OddLGroup.mk_eq_of_apply σ fun a b => ?_).symm
    rw [hσ, hσ, MatrixRep.val_suMap_apply]
    rfl
  | j + 2, k, x => wallMapAux_eq_lMap f j (k + 1) x

theorem lMap_scalarRep_id {n : ℕ} (d j k : ℕ) (x : WallLAux (FreeAbelian n) j k) :
    (scalarRep (MonoidHom.id (FreeAbelian n)) d).lMap j k x = d • x := by
  have one (j k : ℕ) (x : WallLAux (FreeAbelian n) j k) :
      (scalarRep (MonoidHom.id (FreeAbelian n)) 1).lMap j k x = x := by
    rw [← wallMapAux_eq_lMap]
    induction j using Nat.twoStepInduction generalizing k with
    | zero => exact EvenLGroup.map_id x
    | one => exact OddLGroup.map_id x
    | more j ih _ => exact ih (k + 1) x
  have add (d e : ℕ) : (scalarRep (MonoidHom.id (FreeAbelian n)) (d + e)).lMap j k x =
      (scalarRep (MonoidHom.id (FreeAbelian n)) d).lMap j k x +
        (scalarRep (MonoidHom.id (FreeAbelian n)) e).lMap j k x := by
    refine MatrixRep.lMap_sum _ _ _ (fun a u v => ?_) (fun a u v => ?_) (fun a u v => ?_)
      (fun a u v => ?_) j k x
    · simp only [scalarRep_apply, finSumFinEquiv.injective.eq_iff, Sum.inl.injEq]
    · simp only [scalarRep_apply, finSumFinEquiv.injective.eq_iff, reduceCtorEq, ite_false]
    · simp only [scalarRep_apply, finSumFinEquiv.injective.eq_iff, reduceCtorEq, ite_false]
    · simp only [scalarRep_apply, finSumFinEquiv.injective.eq_iff, Sum.inr.injEq]
  induction d with
  | zero =>
    rw [zero_nsmul]
    exact left_eq_add.1 (add 0 0)
  | succ d ih => rw [add, ih, one, succ_nsmul]

theorem transfer_congr {n : ℕ} {l l' : Fin n → ℕ} {hl : ∀ i, l i ≠ 0} {hl' : ∀ i, l' i ≠ 0}
    (h : l = l') (m : ℕ) : transfer l hl m = transfer l' hl' m := by
  subst h
  rfl

theorem coset_comp {n : ℕ} (l l' : Fin n → ℕ) (hl : ∀ i, l i ≠ 0) (hl' : ∀ i, l' i ≠ 0)
    (g : Fin n → ℤ) (v : ∀ i, Fin (l i)) (v' : ∀ i, Fin (l' i))
    (w : ∀ i, Fin ((l * l') i)) (hw : ∀ i, (w i : ℕ) = v' i + l' i * v i) :
    (∀ u u', (∀ i, (u i : ℕ) = u' i + l' i *
          (cosetRem l hl (cosetQuot l' g v') v i : ℕ)) →
        cosetRem l' hl' g v' = u' →
        cosetRem (l * l') (fun i => mul_ne_zero (hl i) (hl' i)) g w = u) ∧
      cosetQuot (l * l') g w = cosetQuot l (cosetQuot l' g v') v := by
  let z : ∀ i, Fin ((l * l') i) := fun i =>
    ⟨cosetRem l' hl' g v' i + l' i * cosetRem l hl (cosetQuot l' g v') v i, by
      have h1 := (cosetRem l' hl' g v' i).isLt
      have h2 := (cosetRem l hl (cosetQuot l' g v') v i).isLt
      change _ < l i * l' i
      nlinarith⟩
  have h := coset_unique (l * l') (fun i => mul_ne_zero (hl i) (hl' i)) g w z
    (cosetQuot l (cosetQuot l' g v') v) fun i => by
      have h1 := coset_spec l' hl' g v' i
      have h2 := coset_spec l hl (cosetQuot l' g v') v i
      change ((cosetRem l' hl' g v' i + l' i * cosetRem l hl (cosetQuot l' g v') v i : ℕ) : ℤ) +
        ((l i * l' i : ℕ) : ℤ) * _ = g i + (w i : ℕ)
      rw [hw]
      push_cast
      linear_combination h1 + (l' i : ℤ) * h2
  refine ⟨fun u u' hu hu' => h.1.trans (funext fun i => Fin.ext ?_), h.2⟩
  rw [hu, ← hu']

theorem transfer_transfer {n : ℕ} (l l' : Fin n → ℕ) (hl : ∀ i, l i ≠ 0) (hl' : ∀ i, l' i ≠ 0)
    (m : ℕ) (x : WallL (FreeAbelian n) m) :
    transfer l hl m (transfer l' hl' m x) =
      transfer (l * l') (fun i => mul_ne_zero (hl i) (hl' i)) m x := by
  let D (i : Fin n) : Fin (l' i) × Fin (l i) ≃ Fin ((l * l') i) :=
    (Equiv.prodComm _ _).trans finProdFinEquiv
  let τ : Fin ((∏ i, l' i) * ∏ i, l i) ≃ Fin (∏ i, (l * l') i) :=
    finProdFinEquiv.symm.trans <| (finPiFinEquiv.symm.prodCongr finPiFinEquiv.symm).trans <|
      (Equiv.arrowProdEquivProdArrow _ _ _).symm.trans <|
        (Equiv.piCongrRight D).trans finPiFinEquiv
  have hτ (u' : ∀ i, Fin (l' i)) (u : ∀ i, Fin (l i)) :
      τ (finProdFinEquiv (finPiFinEquiv u', finPiFinEquiv u)) =
        finPiFinEquiv fun i => D i (u' i, u i) := by
    simp only [τ, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodCongr_apply, Prod.map]
    rfl
  refine (MatrixRep.lMap_comp _ _ m 0 x).trans
    (MatrixRep.lMap_reindex _ _ τ (fun a i j => ?_) m 0 x).symm
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective j
  obtain ⟨u', rfl⟩ := finPiFinEquiv.surjective i₁
  obtain ⟨u, rfl⟩ := finPiFinEquiv.surjective i₂
  obtain ⟨v', rfl⟩ := finPiFinEquiv.surjective j₁
  obtain ⟨v, rfl⟩ := finPiFinEquiv.surjective j₂
  have hcomp (b : LaurentRing n) :
      ((transferRep l hl).comp (transferRep l' hl')).toRingHom b
        (finProdFinEquiv (finPiFinEquiv u', finPiFinEquiv u))
        (finProdFinEquiv (finPiFinEquiv v', finPiFinEquiv v)) =
      transferRingHom l hl (transferRingHom l' hl' b (finPiFinEquiv u') (finPiFinEquiv v'))
        (finPiFinEquiv u) (finPiFinEquiv v) := by
    change transferRingHom l hl (transferRingHom l' hl' b
      (finProdFinEquiv.symm (finProdFinEquiv (finPiFinEquiv u', finPiFinEquiv u))).1
      (finProdFinEquiv.symm (finProdFinEquiv (finPiFinEquiv v', finPiFinEquiv v))).1)
      (finProdFinEquiv.symm (finProdFinEquiv (finPiFinEquiv u', finPiFinEquiv u))).2
      (finProdFinEquiv.symm (finProdFinEquiv (finPiFinEquiv v', finPiFinEquiv v))).2 = _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rw [hτ, hτ, hcomp]
  change transferRingHom (l * l') _ a _ _ = _
  induction a using laurent_induction with
  | zero => simp only [map_zero, Matrix.zero_apply]
  | add a b ha hb => simp only [map_add, Matrix.add_apply, ha, hb]
  | single g c =>
    have hD (i : Fin n) (y' : Fin (l' i)) (y : Fin (l i)) :
        (D i (y', y) : ℕ) = y' + l' i * y := rfl
    have hc := coset_comp l l' hl hl' g.toAdd v v' (fun i => D i (v' i, v i))
      fun i => hD i (v' i) (v i)
    have hrem : cosetRem (l * l') (fun i => mul_ne_zero (hl i) (hl' i)) g.toAdd
        (fun i => D i (v' i, v i)) = fun i => D i (cosetRem l' hl' g.toAdd v' i,
          cosetRem l hl (cosetQuot l' g.toAdd v') v i) :=
      hc.1 _ _ (fun i => hD i _ _) rfl
    have hiff : (cosetRem (l * l') (fun i => mul_ne_zero (hl i) (hl' i)) g.toAdd
        (fun i => D i (v' i, v i)) = fun i => D i (u' i, u i)) ↔
          cosetRem l' hl' g.toAdd v' = u' ∧
            cosetRem l hl (cosetQuot l' g.toAdd v') v = u := by
      rw [hrem]
      constructor
      · intro h
        have h' (i : Fin n) := Prod.ext_iff.1 ((D i).injective (congrFun h i))
        exact ⟨funext fun i => (h' i).1, funext fun i => (h' i).2⟩
      · rintro ⟨h1, h2⟩
        rw [h2, h1]
    rw [transferRingHom_monomial, transferRingHom_monomial, hc.2]
    by_cases h1 : cosetRem l' hl' g.toAdd v' = u'
    · rw [ite_eq_left h1, transferRingHom_monomial]
      simp only [hiff, h1, true_and, toAdd_ofAdd]
    · rw [ite_eq_right h1, map_zero, Matrix.zero_apply,
        ite_eq_right fun h => h1 (hiff.1 h).1]

theorem transfer_comm {n : ℕ} (l l' : Fin n → ℕ) (hl : ∀ i, l i ≠ 0) (hl' : ∀ i, l' i ≠ 0)
    (m : ℕ) (x : WallL (FreeAbelian n) m) :
    transfer l hl m (transfer l' hl' m x) = transfer l' hl' m (transfer l hl m x) := by
  rw [transfer_transfer, transfer_transfer, transfer_congr (mul_comm l l')]

theorem transfer_include {n : ℕ} (l : Fin (n + 1) → ℕ) (hl : ∀ i, l i ≠ 0) (m : ℕ)
    (a : WallL (FreeAbelian n) m) :
    transfer l hl m (inclusion m a) =
      l (Fin.last n) • inclusion m (transfer (Fin.init l) (fun i => hl i.castSucc) m a) := by
  change _ = l (Fin.last n) •
    inclusion m (transfer (fun i : Fin n => l i.castSucc) (fun i : Fin n => hl i.castSucc) m a)
  let R := transferRep (fun i : Fin n => l i.castSucc) fun i : Fin n => hl i.castSucc
  let ι₁ := scalarRep (freeIncl n) 1
  let δ := scalarRep (MonoidHom.id (FreeAbelian (n + 1))) (l (Fin.last n))
  have h1 : transfer l hl m (inclusion m a) =
      ((transferRep l hl).comp ι₁).lMap m 0 a := by
    refine (congrArg _ (wallMapAux_eq_lMap _ _ _ _)).trans ?_
    exact MatrixRep.lMap_comp _ _ _ _ _
  have h2 : l (Fin.last n) • inclusion m (transfer (fun i : Fin n => l i.castSucc) (fun i : Fin n => hl i.castSucc) m a) =
      (δ.comp (ι₁.comp R)).lMap m 0 a := by
    rw [← lMap_scalarRep_id]
    refine (congrArg _ ((wallMapAux_eq_lMap _ _ _ _).trans
      (MatrixRep.lMap_comp ι₁ R _ _ _))).trans ?_
    exact MatrixRep.lMap_comp _ _ _ _ _
  rw [h1, h2]
  let τ : Fin ((∏ i : Fin n, l i.castSucc) * 1 * l (Fin.last n)) ≃ Fin (1 * ∏ i, l i) :=
    finProdFinEquiv.symm.trans <|
      ((finProdFinEquiv.symm.trans ((Equiv.prodUnique _ _).trans finPiFinEquiv.symm)).prodCongr
        (Equiv.refl _)).trans <|
      (Equiv.prodComm _ _).trans <| (Fin.snocEquiv fun i => Fin (l i)).trans <|
        finPiFinEquiv.trans <| (Equiv.uniqueProd _ (Fin 1)).symm.trans finProdFinEquiv
  have hτ (p : ∀ i : Fin n, Fin (l i.castSucc)) (s : Fin (l (Fin.last n))) :
      τ (finProdFinEquiv (finProdFinEquiv (finPiFinEquiv p, 0), s)) =
        finProdFinEquiv (0, finPiFinEquiv (Fin.snoc (α := fun i => Fin (l i)) p s)) := by
    simp only [τ, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodCongr_apply, Prod.map,
      Equiv.prodUnique_apply]
    rfl
  refine MatrixRep.lMap_reindex _ _ τ (fun b i j => ?_) m 0 a
  obtain ⟨⟨i₁, s⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨j₁, t⟩, rfl⟩ := finProdFinEquiv.surjective j
  obtain ⟨⟨i₂, z⟩, rfl⟩ := finProdFinEquiv.surjective i₁
  obtain ⟨⟨j₂, z'⟩, rfl⟩ := finProdFinEquiv.surjective j₁
  obtain rfl : z = 0 := Subsingleton.elim _ _
  obtain rfl : z' = 0 := Subsingleton.elim _ _
  obtain ⟨p, rfl⟩ := finPiFinEquiv.surjective i₂
  obtain ⟨q, rfl⟩ := finPiFinEquiv.surjective j₂
  rw [hτ, hτ]
  have hX : ((transferRep l hl).comp ι₁).toRingHom b
      (finProdFinEquiv (0, finPiFinEquiv (Fin.snoc (α := fun i => Fin (l i)) p s)))
      (finProdFinEquiv (0, finPiFinEquiv (Fin.snoc (α := fun i => Fin (l i)) q t))) =
      transferRingHom l hl ((untwisted (freeIncl n)).ringHom b)
        (finPiFinEquiv (Fin.snoc (α := fun i => Fin (l i)) p s))
        (finPiFinEquiv (Fin.snoc (α := fun i => Fin (l i)) q t)) := by
    change transferRingHom l hl (ι₁.toRingHom b
      (finProdFinEquiv.symm (finProdFinEquiv (0, _))).1
      (finProdFinEquiv.symm (finProdFinEquiv (0, _))).1)
      (finProdFinEquiv.symm (finProdFinEquiv (0, _))).2
      (finProdFinEquiv.symm (finProdFinEquiv (0, _))).2 = _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rfl
  have hY : (δ.comp (ι₁.comp R)).toRingHom b
      (finProdFinEquiv (finProdFinEquiv (finPiFinEquiv p, 0), s))
      (finProdFinEquiv (finProdFinEquiv (finPiFinEquiv q, 0), t)) =
      if s = t then (untwisted (freeIncl n)).ringHom
        (transferRingHom (fun i : Fin n => l i.castSucc) (fun i : Fin n => hl i.castSucc) b
          (finPiFinEquiv p) (finPiFinEquiv q)) else 0 := by
    change δ.toRingHom ((ι₁.comp R).toRingHom b
      (finProdFinEquiv.symm (finProdFinEquiv (_, s))).1
      (finProdFinEquiv.symm (finProdFinEquiv (_, t))).1)
      (finProdFinEquiv.symm (finProdFinEquiv (_, s))).2
      (finProdFinEquiv.symm (finProdFinEquiv (_, t))).2 = _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    change (if s = t then (untwisted (MonoidHom.id (FreeAbelian (n + 1)))).ringHom
      (ι₁.toRingHom (R.toRingHom b
        (finProdFinEquiv.symm (finProdFinEquiv (finPiFinEquiv p, (0 : Fin 1)))).1
        (finProdFinEquiv.symm (finProdFinEquiv (finPiFinEquiv q, (0 : Fin 1)))).1)
        (finProdFinEquiv.symm (finProdFinEquiv (finPiFinEquiv p, (0 : Fin 1)))).2
        (finProdFinEquiv.symm (finProdFinEquiv (finPiFinEquiv q, (0 : Fin 1)))).2) else 0) = _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    refine if_congr Iff.rfl ?_ rfl
    exact RingHom.congr_fun MonoidAlgebra.mapDomainRingHom_id _
  rw [hX, hY]
  clear hX hY
  induction b using laurent_induction with
  | zero => simp only [map_zero, Matrix.zero_apply, ite_self]
  | add a b ha hb =>
    have e₁ : transferRingHom l hl ((untwisted (freeIncl n)).ringHom (a + b)) =
        transferRingHom l hl ((untwisted (freeIncl n)).ringHom a) +
          transferRingHom l hl ((untwisted (freeIncl n)).ringHom b) := by
      rw [map_add, map_add]
    have e₂ : transferRingHom (fun i : Fin n => l i.castSucc) (fun i : Fin n => hl i.castSucc)
          (a + b) (finPiFinEquiv p) (finPiFinEquiv q) =
        transferRingHom (fun i : Fin n => l i.castSucc) (fun i : Fin n => hl i.castSucc) a
            (finPiFinEquiv p) (finPiFinEquiv q) +
          transferRingHom (fun i : Fin n => l i.castSucc) (fun i : Fin n => hl i.castSucc) b
            (finPiFinEquiv p) (finPiFinEquiv q) := by
      rw [map_add]
      rfl
    refine (congrFun (congrFun e₁ _) _).trans ((congrArg₂ (· + ·) ha hb).trans ?_)
    rw [e₂, map_add]
    split_ifs <;> simp only [add_zero]
  | single g c =>
    have h := coset_unique l hl (freeIncl n g).toAdd (Fin.snoc (α := fun i => Fin (l i)) q t)
      (Fin.snoc (α := fun i => Fin (l i))
        (cosetRem (fun i : Fin n => l i.castSucc) (fun i : Fin n => hl i.castSucc) g.toAdd q) t)
      (Fin.snoc (α := fun _ => ℤ)
        (cosetQuot (fun i : Fin n => l i.castSucc) g.toAdd q) 0) fun i => by
        change _ = Fin.snoc (α := fun _ => ℤ) g.toAdd 0 i + _
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Fin.snoc_last, mul_zero, add_zero, zero_add]
        · simp only [Fin.snoc_castSucc]
          exact coset_spec (fun i : Fin n => l i.castSucc) (fun i : Fin n => hl i.castSucc) g.toAdd q j
    rw [ringHom_monomial, transferRingHom_monomial, transferRingHom_monomial, h.1, h.2]
    simp only [Fin.snoc_inj]
    by_cases hp : cosetRem (fun i : Fin n => l i.castSucc) (fun i : Fin n => hl i.castSucc) g.toAdd q = p
    · by_cases hs : s = t
      · rw [ite_eq_left ⟨hp, hs.symm⟩, ite_eq_left hs, ite_eq_left hp, ringHom_monomial]
        rfl
      · rw [ite_eq_right fun h => hs h.2.symm, ite_eq_right hs]
    · rw [ite_eq_right fun h => hp h.1, ite_eq_right hp, map_zero, ite_self]

end Novikov.WallSurgery.Tori

end
