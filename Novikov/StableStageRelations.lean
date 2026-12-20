module

public import Novikov.ProjectiveStableHurewicz

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents Opposite HomologicalComplex
open scoped Classical Simplicial

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
    (d : AdditiveAdjoint C)
    (z : ProjectiveChain (C:=C)) (hz : IsZero z)

private theorem zeroProjectiveAdAt_restrict (k : ℤ) {S T : SemiSimplexCategory} (f : T ⟶ S) :
    projectiveAdRestriction d f (zeroProjectiveAdAt d z hz k S) =
      zeroProjectiveAdAt d z hz k T :=
  Subtype.ext (zeroProjectiveAdDataAt_restrict d z k f)

private theorem rationalSubmodule_zsmul_mem {M : Type*} [AddCommGroup M] [Module ℚ M]
    (S : Submodule ℚ M) (a : ℤ) {x : M} (hx : x ∈ S) : a • x ∈ S := by
  rw [←Int.cast_smul_eq_zsmul ℚ]
  exact S.smul_mem _ hx

private theorem projectiveStableRawGenerator_mem_baseSpan (k : ℤ) (m : ℕ) (j : ℤ)
    (h : (m:ℤ)-k=j) :
    (projectiveStableSemiSimplicialDataAt d z hz).rawGenerator k m j h (zeroProjectiveAdAt d z hz k ⦋m⦌ₛ) ∈
      Submodule.span ℚ ((projectiveStableSemiSimplicialDataAt d z hz).relations j) :=
  Submodule.subset_span (Or.inl ⟨k,m,zeroProjectiveAdAt d z hz k ⦋m⦌ₛ,h,rfl,rfl⟩)

private theorem projectiveStableRawGenerator_sub_mem_suspensionSpan (k : ℤ) (m : ℕ) (j : ℤ)
    (h : (m:ℤ)-k=j) (A : ProjectiveAd d k ⦋m⦌ₛ) :
    (projectiveStableSemiSimplicialDataAt d z hz).rawGenerator (k+1) (m+1) j (by omega) (coneProjectiveAdAt d z hz A) -
      (projectiveStableSemiSimplicialDataAt d z hz).rawGenerator k m j h A ∈
        Submodule.span ℚ ((projectiveStableSemiSimplicialDataAt d z hz).relations j) :=
  Submodule.subset_span (Or.inr ⟨k,m,A,coneProjectiveAdAt d z hz A,h,rfl,rfl⟩)

theorem projectiveStableRelationSpan_baseBoundary (k : ℤ) (m : ℕ) (j l : ℤ) (hl : j=l+1)
    (h : (m:ℤ)-k=j) :
    (projectiveStableSemiSimplicialDataAt d z hz).rawChains.d j l
      ((projectiveStableSemiSimplicialDataAt d z hz).rawGenerator k m j h (zeroProjectiveAdAt d z hz k ⦋m⦌ₛ)) ∈
      Submodule.span ℚ ((projectiveStableSemiSimplicialDataAt d z hz).relations l) := by
  let P := projectiveStableSemiSimplicialDataAt d z hz
  cases m with
  | zero =>
    let b : (P.level k).obj (op ⦋0⦌ₛ) := zeroProjectiveAdAt d z hz k ⦋0⦌ₛ
    change P.rawChains.d j l (P.rawGenerator k 0 j h b) ∈ Submodule.span ℚ (P.relations l)
    rw [P.rawGenerator_boundary_vertex k j l h b]
    exact Submodule.zero_mem _
  | succ m =>
    let b : (P.level k).obj (op ⦋m+1⦌ₛ) := zeroProjectiveAdAt d z hz k ⦋m+1⦌ₛ
    change P.rawChains.d j l (P.rawGenerator k (m+1) j h b) ∈ Submodule.span ℚ (P.relations l)
    rw [P.rawGenerator_boundary_succ k m j l h (by omega) b]
    refine Submodule.sum_mem _ fun i _ => rationalSubmodule_zsmul_mem _ _ ?_
    change P.rawGenerator k m l _ (projectiveAdRestriction d (semiSimplexFace i)
      (zeroProjectiveAdAt d z hz k ⦋m+1⦌ₛ)) ∈ _
    rw [zeroProjectiveAdAt_restrict]
    exact projectiveStableRawGenerator_mem_baseSpan d z hz k m l (by omega)

theorem projectiveStableRelationSpan_suspensionBoundary (k : ℤ) (m : ℕ) (j l : ℤ) (hl : j=l+1)
    (h : (m:ℤ)-k=j) (A : ProjectiveAd d k ⦋m⦌ₛ) :
    let P := projectiveStableSemiSimplicialDataAt d z hz
    P.rawChains.d j l
      (P.rawGenerator (k+1) (m+1) j (by omega) (coneProjectiveAdAt d z hz A) -
        P.rawGenerator k m j h A) ∈ Submodule.span ℚ (P.relations l) := by
  intro P
  rw [map_sub]
  cases m with
  | zero =>
    let a : (P.level k).obj (op ⦋0⦌ₛ) := A
    let b : (P.level (k+1)).obj (op ⦋1⦌ₛ) := coneProjectiveAdAt d z hz A
    change P.rawChains.d j l (P.rawGenerator (k+1) 1 j (by omega) b) -
      P.rawChains.d j l (P.rawGenerator k 0 j h a) ∈ Submodule.span ℚ (P.relations l)
    rw [P.rawGenerator_boundary_vertex k j l h a,sub_zero]
    rw [P.rawGenerator_boundary_succ (k+1) 0 j l (by omega) (by omega) b,Fin.sum_univ_two]
    refine Submodule.add_mem _ (rationalSubmodule_zsmul_mem _ _ ?_)
      (rationalSubmodule_zsmul_mem _ _ ?_)
    · change P.rawGenerator (k+1) 0 l _ (projectiveAdRestriction d (semiSimplexFace (0 : Fin 2))
        (coneProjectiveAdAt d z hz A)) ∈ _
      rw [semiSimplexFace_coneApex,coneProjectiveAdAt_apex]
      exact projectiveStableRawGenerator_mem_baseSpan d z hz (k+1) 0 l (by omega)
    · change P.rawGenerator (k+1) 0 l _ (projectiveAdRestriction d (semiSimplexFace (1 : Fin 2))
        (coneProjectiveAdAt d z hz A)) ∈ _
      rw [show (1 : Fin 2) = Fin.last 1 by rfl,semiSimplexFace_coneBase,coneProjectiveAdAt_base]
      exact projectiveStableRawGenerator_mem_baseSpan d z hz (k+1) 0 l (by omega)
  | succ m =>
    let a : (P.level k).obj (op ⦋m+1⦌ₛ) := A
    let b : (P.level (k+1)).obj (op ⦋m+1+1⦌ₛ) := coneProjectiveAdAt d z hz A
    change P.rawChains.d j l (P.rawGenerator (k+1) (m+1+1) j (by omega) b) -
      P.rawChains.d j l (P.rawGenerator k (m+1) j h a) ∈ Submodule.span ℚ (P.relations l)
    rw [P.rawGenerator_boundary_succ (k+1) (m+1) j l (by omega) (by omega) b,
      P.rawGenerator_boundary_succ k m j l h (by omega) a,Fin.sum_univ_castSucc]
    rw [add_sub_right_comm,←Finset.sum_sub_distrib]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => ?_) (rationalSubmodule_zsmul_mem _ _ ?_)
    · simp only [Fin.val_castSucc,←smul_sub]
      apply rationalSubmodule_zsmul_mem
      change P.rawGenerator (k+1) (m+1) l _
          (projectiveAdRestriction d (semiSimplexFace i.castSucc) (coneProjectiveAdAt d z hz A)) -
        P.rawGenerator k m l _ (projectiveAdRestriction d (semiSimplexFace i) A) ∈ _
      rw [←semiSimplexFace_cone i,coneProjectiveAdAt_restrict_cone]
      exact projectiveStableRawGenerator_sub_mem_suspensionSpan d z hz k m l (by omega)
        (projectiveAdRestriction d (semiSimplexFace i) A)
    · change P.rawGenerator (k+1) (m+1) l _
        (projectiveAdRestriction d (semiSimplexFace (Fin.last (m+2))) (coneProjectiveAdAt d z hz A)) ∈ _
      rw [semiSimplexFace_coneBase,coneProjectiveAdAt_base]
      exact projectiveStableRawGenerator_mem_baseSpan d z hz (k+1) (m+1) l (by omega)

theorem projectiveStableRelationSubmodule_eq (j : ℤ) :
    let P := projectiveStableSemiSimplicialDataAt d z hz
    P.relationSubmodule j = Submodule.span ℚ (P.relations j) := by
  intro P
  apply le_antisymm
  · rw [RationalStableSemiSimplicialData.relationSubmodule,Submodule.span_le]
    rintro x (hx | ⟨y,hy,rfl⟩)
    · exact Submodule.subset_span hx
    · rcases hy with ⟨k,m,A,h,hA,rfl⟩ | ⟨k,m,A,B,h,hAB,rfl⟩
      · change A.val = zeroProjectiveAdDataAt d z k ⦋m⦌ₛ at hA
        have hA' : A = zeroProjectiveAdAt d z hz k ⦋m⦌ₛ := Subtype.ext hA
        subst A
        exact projectiveStableRelationSpan_baseBoundary d z hz k m (j+1) j rfl h
      · change B.val = coneAdDataAt d z hz A.val at hAB
        have hB : B = coneProjectiveAdAt d z hz A := Subtype.ext hAB
        subst B
        exact projectiveStableRelationSpan_suspensionBoundary d z hz k m (j+1) j rfl h A
  · exact Submodule.span_mono (by intro x hx; exact Or.inl hx)

end Novikov.AdditiveAdjoint
