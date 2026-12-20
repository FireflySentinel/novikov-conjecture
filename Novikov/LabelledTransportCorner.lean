module

public import Novikov.LabelledMatchingNaturality
public import Novikov.LabelledTransportAmbient
public import Novikov.MatchingCorner

@[expose] public section

noncomputable section

open CategoryTheory Bost Bost.CrossedProduct
open scoped Classical TensorProduct

namespace Novikov

open FiniteCategoryProjectives FiniteTransportProjectives ProjectiveLFunctor

variable {G S A : Type} [Group G] [MulAction G S] [CStarAlgebra A]
    (α : IsometricAction ℂ G A) [α.PreservesStar]
    {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ↪ κ) (y : κ → S)

abbrev labelledTransitionFunctor : labelledTransportCategory α (y ∘ e) ⥤ labelledTransportCategory α y where
  obj i := e i
  map a := InducedCategory.homMk a.hom
  map_id _ := rfl
  map_comp _ _ := rfl

instance labelledTransitionFunctor_additive : (labelledTransitionFunctor α e y).Additive where
  map_add := by intros; rfl

def labelledTransitionLMap (n : ℤ) :
    (labelledTransportAdjoint α (y ∘ e)).matrixAdjointData.ProjectiveSymmetricL n →+
      (labelledTransportAdjoint α y).matrixAdjointData.ProjectiveSymmetricL n :=
  Novikov.projectiveSymmetricLMap (labelledTransitionFunctor α e y) (labelledTransportAdjoint α (y ∘ e))
    (labelledTransportAdjoint α y) (fun _=>rfl) n

omit [Fintype ι] [Fintype κ] in
theorem labelledTransitionLMap_ambient (n : ℤ) :
    (labelledAmbientLMap α y n).comp (labelledTransitionLMap α e y n)=labelledAmbientLMap α (y ∘ e) n :=
  (projectiveSymmetricLMap_comp (labelledTransportAdjoint α (y ∘ e))
    (labelledTransitionFunctor α e y) (labelledAmbientFunctor α y)
    (labelledTransportAdjoint α y) (transportAdjointData α) (fun _=>rfl) (fun _=>rfl) n).symm

def labelledMatchingCorner : matchingUnitalAlgebra α (y ∘ e) →⋆ₙ+* matchingUnitalAlgebra α y :=
  NonUnitalStarRingHom.ofClass (matchingCornerMap α e (x:=y ∘ e) (y:=y) (fun _=>rfl))

def labelledGeneratorCorner : GeneratorRing (labelledTransportAdjoint α (y ∘ e)) →⋆ₙ+*
    GeneratorRing (labelledTransportAdjoint α y) :=
  (labelledGeneratorMatchingEquiv α y).symm.toNonUnitalStarRingHom.comp
    ((labelledMatchingCorner α e y).comp (labelledGeneratorMatchingEquiv α (y ∘ e)).toNonUnitalStarRingHom)

theorem labelledGeneratorCorner_entry (a : GeneratorRing (labelledTransportAdjoint α (y ∘ e)))
    (i j : labelledTransportCategory α (y ∘ e)) :
    generatorHom (labelledTransportAdjoint α y) (labelledGeneratorCorner α e y a) (e i) (e j)=
      (labelledTransitionFunctor α e y).map (generatorHom (labelledTransportAdjoint α (y ∘ e)) a i j) := by
  apply InducedCategory.hom_ext
  apply Subtype.ext
  exact extendMatrix_apply e (labelledGeneratorMatchingEquiv α (y ∘ e) a).val j i

theorem labelledGeneratorCorner_entry_zero (a : GeneratorRing (labelledTransportAdjoint α (y ∘ e)))
    (i j : labelledTransportCategory α y) (h : i∉Set.range e ∨ j∉Set.range e) :
    generatorHom (labelledTransportAdjoint α y) (labelledGeneratorCorner α e y a) i j=0 := by
  apply InducedCategory.hom_ext
  apply Subtype.ext
  rcases h with h|h
  · exact extendMatrix_right_zero e (labelledGeneratorMatchingEquiv α (y ∘ e) a).val j i h
  · exact extendMatrix_left_zero e (labelledGeneratorMatchingEquiv α (y ∘ e) a).val j i h

set_option backward.isDefEq.respectTransparency false in
theorem labelledGeneratorCorner_corner {i j : labelledTransportCategory α (y ∘ e)} (a : i ⟶ j) :
    labelledGeneratorCorner α e y (corner (labelledTransportAdjoint α (y ∘ e)) i j a)=
      corner (labelledTransportAdjoint α y) (e i) (e j) ((labelledTransitionFunctor α e y).map a) := by
  apply (Function.LeftInverse.injective (ofGeneratorHom_hom (labelledTransportAdjoint α y)))
  apply Mat_.hom_ext
  intro k l
  by_cases hk : k∈Set.range e
  · obtain ⟨u,rfl⟩ := hk
    by_cases hl : l∈Set.range e
    · obtain ⟨v,rfl⟩ := hl
      rw [labelledGeneratorCorner_entry]
      by_cases hui : u=i
      · subst u
        by_cases hvj : v=j
        · subst v
          rw [corner_entry,corner_entry]
        · have h₀ := corner_entry_zero (labelledTransportAdjoint α (y ∘ e)) i j i v a (.inr hvj)
          have h₁ := corner_entry_zero (labelledTransportAdjoint α y) (e i) (e j) (e i) (e v)
            ((labelledTransitionFunctor α e y).map a) (.inr (fun h=>hvj (e.injective h)))
          rw [h₀,h₁]
          exact (labelledTransitionFunctor α e y).map_zero _ _
      · have h₀ := corner_entry_zero (labelledTransportAdjoint α (y ∘ e)) i j u v a (.inl hui)
        have h₁ := corner_entry_zero (labelledTransportAdjoint α y) (e i) (e j) (e u) (e v)
          ((labelledTransitionFunctor α e y).map a) (.inl (fun h=>hui (e.injective h)))
        rw [h₀,h₁]
        exact (labelledTransitionFunctor α e y).map_zero _ _
    · rw [labelledGeneratorCorner_entry_zero _ _ _ _ _ _ (.inr hl)]
      symm
      exact corner_entry_zero _ _ _ _ _ _ (.inr (fun h=>hl ⟨j,h.symm⟩))
  · rw [labelledGeneratorCorner_entry_zero _ _ _ _ _ _ (.inl hk)]
    symm
    exact corner_entry_zero _ _ _ _ _ _ (.inl (fun h=>hk ⟨i,h.symm⟩))

set_option backward.isDefEq.respectTransparency false in
theorem labelledGeneratorCorner_natural (n : ℤ)
    (a : (labelledTransportAdjoint α (y ∘ e)).matrixAdjointData.ProjectiveSymmetricL n) :
    ringLMap (labelledGeneratorCorner α e y) n
      (finiteCategoryProjectiveLEquiv (labelledTransportAdjoint α (y ∘ e)) n a)=
    finiteCategoryProjectiveLEquiv (labelledTransportAdjoint α y) n (labelledTransitionLMap α e y n a) := by
  let d₀ := labelledTransportAdjoint α (y ∘ e)
  let d₁ := labelledTransportAdjoint α y
  let M := padAdjointMap d₀
  let N := entrywiseAdjointMap (labelledGeneratorCorner α e y)
  let M' := adjointMapFromFunctor (labelledTransitionFunctor α e y) d₀ d₁ (fun _=>rfl)
  let N' := padAdjointMap d₁
  have he : M.comp N=M'.comp N' := by
    apply adjointMap_eq_of_fields
    · rfl
    · intro X Y m
      apply heq_of_eq
      apply Mat_.hom_ext
      intro i j
      exact labelledGeneratorCorner_corner α e y (m i j)
  change ProjectiveLFunctor.projectiveSymmetricLMap N.duality n (ProjectiveLFunctor.projectiveSymmetricLMap M.duality n a)=
    ProjectiveLFunctor.projectiveSymmetricLMap N'.duality n (labelledTransitionLMap α e y n a)
  have hM' : ProjectiveLFunctor.projectiveSymmetricLMap M'.duality n=labelledTransitionLMap α e y n :=
    adjointMapFromFunctor_LMap (labelledTransitionFunctor α e y) d₀ d₁ (fun _=>rfl) n
  rw [← hM',← AddMonoidHom.comp_apply,← AddMonoidHom.comp_apply,
    ← AdjointMap.projectiveSymmetricLMap_comp,← AdjointMap.projectiveSymmetricLMap_comp,he]

theorem labelledGeneratorMatchingCorner_comp :
    (labelledMatchingCorner α e y).comp (labelledGeneratorMatchingEquiv α (y ∘ e)).toNonUnitalStarRingHom=
    (labelledGeneratorMatchingEquiv α y).toNonUnitalStarRingHom.comp (labelledGeneratorCorner α e y) := by
  apply NonUnitalStarRingHom.ext
  intro k
  change labelledMatchingCorner α e y (labelledGeneratorMatchingEquiv α (y ∘ e) k)=
    labelledGeneratorMatchingEquiv α y ((labelledGeneratorMatchingEquiv α y).symm
      (labelledMatchingCorner α e y (labelledGeneratorMatchingEquiv α (y ∘ e) k)))
  rw [StarRingEquiv.apply_symm_apply]

theorem labelledTransportLEquiv_corner (n : ℤ)
    (a : (labelledTransportAdjoint α (y ∘ e)).matrixAdjointData.ProjectiveSymmetricL n) :
    ringLMap (labelledMatchingCorner α e y) n (labelledTransportLEquiv α (y ∘ e) n a)=
      labelledTransportLEquiv α y n (labelledTransitionLMap α e y n a) := by
  let E := labelledGeneratorMatchingEquiv α (y ∘ e)
  let F := labelledGeneratorMatchingEquiv α y
  let m := labelledMatchingCorner α e y
  let b := finiteCategoryProjectiveLEquiv (labelledTransportAdjoint α (y ∘ e)) n a
  let h := labelledGeneratorCorner α e y
  have he := ringLMap_conjugation E F m h (labelledGeneratorMatchingCorner_comp α e y) n b
  exact he.trans (congrArg (projectiveRingLStarEquiv F n) (labelledGeneratorCorner_natural α e y n a))

def labelledTransitionRationalLMap (n : ℤ) :
    (ℚ ⊗[ℤ] (labelledTransportAdjoint α (y ∘ e)).matrixAdjointData.ProjectiveSymmetricL n) →ₗ[ℤ]
      (ℚ ⊗[ℤ] (labelledTransportAdjoint α y).matrixAdjointData.ProjectiveSymmetricL n) :=
  (labelledTransitionLMap α e y n).toIntLinearMap.lTensor ℚ

omit [Fintype ι] [Fintype κ] in
theorem labelledTransitionRationalLMap_ambient (n : ℤ) :
    (labelledAmbientRationalLMap α y n).comp (labelledTransitionRationalLMap α e y n)=
      labelledAmbientRationalLMap α (y ∘ e) n := by
  apply TensorProduct.ext'
  intro q a
  exact congrArg (q ⊗ₜ[ℤ] ·) (DFunLike.congr_fun (labelledTransitionLMap_ambient α e y n) a)

theorem labelledTransportRationalLEquiv_corner (n : ℤ)
    (a : ℚ ⊗[ℤ] (labelledTransportAdjoint α (y ∘ e)).matrixAdjointData.ProjectiveSymmetricL n) :
    rationalRingLMap (labelledMatchingCorner α e y) n (labelledTransportRationalLEquiv α (y ∘ e) n a)=
      labelledTransportRationalLEquiv α y n (labelledTransitionRationalLMap α e y n a) := by
  have h : (rationalRingLMap (labelledMatchingCorner α e y) n).comp
      (labelledTransportRationalLEquiv α (y ∘ e) n).toLinearMap=
      (labelledTransportRationalLEquiv α y n).toLinearMap.comp (labelledTransitionRationalLMap α e y n) := by
    apply TensorProduct.ext'
    intro q b
    exact congrArg (q ⊗ₜ[ℤ] ·) (labelledTransportLEquiv_corner α e y n b)
  exact DFunLike.congr_fun h a

end Novikov
