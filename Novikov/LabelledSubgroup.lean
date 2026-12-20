module

public import Novikov.LabelledMatchingNaturality
public import Novikov.FiniteGeneratorNaturality
public import Novikov.TransportSubgroupFunctor
public import Novikov.LabelledTransportAmbient

@[expose] public section

noncomputable section

open CategoryTheory Bost Bost.CrossedProduct
open scoped Classical TensorProduct

namespace Novikov

open FiniteCategoryProjectives FiniteTransportProjectives ProjectiveLFunctor

variable {G S A : Type} [Group G] [MulAction G S] [CStarAlgebra A]
    (α : IsometricAction ℂ G A) [α.PreservesStar] (H : Subgroup G)
    {ι : Type} [Fintype ι] (x : ι → S)

def matchingSubgroupHom : matchingUnitalAlgebra (α.restrict H.subtype) x →⋆ₐ[ℂ] matchingUnitalAlgebra α x where
  toFun a := ⟨a.val.map (subgroupInclusion α H),fun i j g hg =>
    ((transportSubgroupFunctor (S:=S) α H).map (show (⟨x j⟩ : TransportCategory.Obj (α.restrict H.subtype) S) ⟶ ⟨x i⟩ from
      ⟨a.val i j,a.property i j⟩)).property g hg⟩
  map_zero' := Subtype.ext (Matrix.ext (fun _ _ => map_zero (subgroupInclusion α H)))
  map_add' a b := Subtype.ext (Matrix.ext fun i j => map_add (subgroupInclusion α H) (a.val i j) (b.val i j))
  map_mul' _ _ := Subtype.ext (Matrix.map_mul (f := subgroupInclusion α H))
  map_one' := Subtype.ext (Matrix.map_one _ (map_zero (subgroupInclusion α H)) (map_one (subgroupInclusion α H)))
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    change subgroupInclusion α H (r • (1 : Matrix ι ι (CrossedProduct (α.restrict H.subtype))) i j)=
      r • (1 : Matrix ι ι (CrossedProduct α)) i j
    rw [map_smul]
    congr 1
    by_cases h : i=j
    · subst j
      rw [Matrix.one_apply_eq,Matrix.one_apply_eq,map_one]
    · rw [Matrix.one_apply_ne h,Matrix.one_apply_ne h,map_zero]
  map_star' a := Subtype.ext (Matrix.ext fun i j => extend_star α H.subtype Subtype.val_injective (a.val j i))

def labelledSubgroupFunctor : labelledTransportCategory (α.restrict H.subtype) x ⥤ labelledTransportCategory α x where
  obj i := i
  map a := InducedCategory.homMk ((transportSubgroupFunctor (S:=S) α H).map a.hom)
  map_id _ := InducedCategory.hom_ext ((transportSubgroupFunctor (S:=S) α H).map_id _)
  map_comp a b := InducedCategory.hom_ext ((transportSubgroupFunctor (S:=S) α H).map_comp a.hom b.hom)

instance labelledSubgroupFunctor_additive : (labelledSubgroupFunctor α H x).Additive where
  map_add := by intros; exact InducedCategory.hom_ext ((transportSubgroupFunctor (S:=S) α H).map_add)

omit [Fintype ι] in
theorem labelledSubgroupFunctor_adjoint {i j : labelledTransportCategory (α.restrict H.subtype) x} (a : i ⟶ j) :
    (labelledSubgroupFunctor α H x).map ((labelledTransportAdjoint (α.restrict H.subtype) x).adj i j a)=
      (labelledTransportAdjoint α x).adj _ _ ((labelledSubgroupFunctor α H x).map a) :=
  InducedCategory.hom_ext (transportSubgroupFunctor_adjoint α H a.hom)

def labelledGeneratorSubgroupMap : GeneratorRing (labelledTransportAdjoint (α.restrict H.subtype) x) →⋆ₙ+*
    GeneratorRing (labelledTransportAdjoint α x) :=
  (labelledGeneratorMatchingEquiv α x).symm.toNonUnitalStarRingHom.comp
    ((NonUnitalStarRingHom.ofClass (matchingSubgroupHom α H x)).comp
      (labelledGeneratorMatchingEquiv (α.restrict H.subtype) x).toNonUnitalStarRingHom)

theorem labelledGeneratorSubgroupMap_entry (a : GeneratorRing (labelledTransportAdjoint (α.restrict H.subtype) x))
    (i j : labelledTransportCategory (α.restrict H.subtype) x) :
    generatorHom (labelledTransportAdjoint α x) (labelledGeneratorSubgroupMap α H x a) i j=
      (labelledSubgroupFunctor α H x).map (generatorHom (labelledTransportAdjoint (α.restrict H.subtype) x) a i j) := rfl

set_option backward.isDefEq.respectTransparency false in
theorem labelledGeneratorSubgroupMap_corner {i j : labelledTransportCategory (α.restrict H.subtype) x} (a : i ⟶ j) :
    labelledGeneratorSubgroupMap α H x (corner (labelledTransportAdjoint (α.restrict H.subtype) x) i j a)=
      corner (labelledTransportAdjoint α x) i j ((labelledSubgroupFunctor α H x).map a) := by
  apply (Function.LeftInverse.injective (ofGeneratorHom_hom (labelledTransportAdjoint α x)))
  apply Mat_.hom_ext
  intro k l
  rw [labelledGeneratorSubgroupMap_entry]
  by_cases hki : k=i
  · subst k
    by_cases hlj : l=j
    · subst l
      rw [corner_entry,corner_entry]
    · have h₀ := corner_entry_zero (labelledTransportAdjoint (α.restrict H.subtype) x) i j i l a (.inr hlj)
      have h₁ := corner_entry_zero (labelledTransportAdjoint α x) i j i l
        ((labelledSubgroupFunctor α H x).map a) (.inr hlj)
      rw [h₀,h₁]
      exact (labelledSubgroupFunctor α H x).map_zero _ _
  · have h₀ := corner_entry_zero (labelledTransportAdjoint (α.restrict H.subtype) x) i j k l a (.inl hki)
    have h₁ := corner_entry_zero (labelledTransportAdjoint α x) i j k l
      ((labelledSubgroupFunctor α H x).map a) (.inl hki)
    rw [h₀,h₁]
    exact (labelledSubgroupFunctor α H x).map_zero _ _

def labelledSubgroupLMap (n : ℤ) :
    (labelledTransportAdjoint (α.restrict H.subtype) x).matrixAdjointData.ProjectiveSymmetricL n →+
      (labelledTransportAdjoint α x).matrixAdjointData.ProjectiveSymmetricL n :=
  Novikov.projectiveSymmetricLMap (labelledSubgroupFunctor α H x)
    (labelledTransportAdjoint (α.restrict H.subtype) x) (labelledTransportAdjoint α x)
    (labelledSubgroupFunctor_adjoint α H x) n

def labelledSubgroupRationalLMap (n : ℤ) :
    (ℚ ⊗[ℤ] (labelledTransportAdjoint (α.restrict H.subtype) x).matrixAdjointData.ProjectiveSymmetricL n) →ₗ[ℤ]
      (ℚ ⊗[ℤ] (labelledTransportAdjoint α x).matrixAdjointData.ProjectiveSymmetricL n) :=
  (labelledSubgroupLMap α H x n).toIntLinearMap.lTensor ℚ

theorem labelledGeneratorMatchingSubgroup_comp :
    (NonUnitalStarRingHom.ofClass (matchingSubgroupHom α H x)).comp
      (labelledGeneratorMatchingEquiv (α.restrict H.subtype) x).toNonUnitalStarRingHom=
    (labelledGeneratorMatchingEquiv α x).toNonUnitalStarRingHom.comp (labelledGeneratorSubgroupMap α H x) := by
  apply NonUnitalStarRingHom.ext
  intro k
  change matchingSubgroupHom α H x (labelledGeneratorMatchingEquiv (α.restrict H.subtype) x k)=
    labelledGeneratorMatchingEquiv α x ((labelledGeneratorMatchingEquiv α x).symm
      (matchingSubgroupHom α H x (labelledGeneratorMatchingEquiv (α.restrict H.subtype) x k)))
  rw [StarRingEquiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
theorem labelledTransportLEquiv_subgroup (n : ℤ)
    (a : (labelledTransportAdjoint (α.restrict H.subtype) x).matrixAdjointData.ProjectiveSymmetricL n) :
    projectiveRingLMap (matchingSubgroupHom α H x).toRingHom (map_star (matchingSubgroupHom α H x)) n
      (labelledTransportLEquiv (α.restrict H.subtype) x n a)=
        labelledTransportLEquiv α x n (labelledSubgroupLMap α H x n a) := by
  let E := labelledGeneratorMatchingEquiv (α.restrict H.subtype) x
  let F := labelledGeneratorMatchingEquiv α x
  let m := matchingSubgroupHom α H x
  let b := finiteCategoryProjectiveLEquiv (labelledTransportAdjoint (α.restrict H.subtype) x) n a
  let h := labelledGeneratorSubgroupMap α H x
  have h₀ := finiteCategoryProjectiveLEquiv_natural_of_corner
    (labelledTransportAdjoint (α.restrict H.subtype) x) (labelledTransportAdjoint α x)
      (labelledSubgroupFunctor α H x) (labelledSubgroupFunctor_adjoint α H x) h
      (labelledGeneratorSubgroupMap_corner α H x) n a
  change projectiveRingLMap m.toRingHom (map_star m) n (projectiveRingLStarEquiv E n b)=
    projectiveRingLStarEquiv F n (finiteCategoryProjectiveLEquiv (labelledTransportAdjoint α x) n
      (labelledSubgroupLMap α H x n a))
  rw [← ringLMap_of_unital m.toRingHom (map_star m)]
  exact (ringLMap_conjugation E F (NonUnitalStarRingHom.ofClass m) h
    (labelledGeneratorMatchingSubgroup_comp α H x) n b).trans (congrArg (projectiveRingLStarEquiv F n) h₀)

theorem labelledTransportRationalLEquiv_subgroup (n : ℤ)
    (a : ℚ ⊗[ℤ] (labelledTransportAdjoint (α.restrict H.subtype) x).matrixAdjointData.ProjectiveSymmetricL n) :
    rationalProjectiveRingLMap (matchingSubgroupHom α H x).toRingHom (map_star (matchingSubgroupHom α H x)) n
      (labelledTransportRationalLEquiv (α.restrict H.subtype) x n a)=
        labelledTransportRationalLEquiv α x n (labelledSubgroupRationalLMap α H x n a) := by
  have he : (rationalProjectiveRingLMap (matchingSubgroupHom α H x).toRingHom
      (map_star (matchingSubgroupHom α H x)) n).comp
        (labelledTransportRationalLEquiv (α.restrict H.subtype) x n).toLinearMap=
    (labelledTransportRationalLEquiv α x n).toLinearMap.comp (labelledSubgroupRationalLMap α H x n) := by
    apply TensorProduct.ext'
    intro q b
    exact congrArg (q ⊗ₜ[ℤ] ·) (labelledTransportLEquiv_subgroup α H x n b)
  exact DFunLike.congr_fun he a

omit [Fintype ι] in
theorem labelledSubgroupLMap_ambient (n : ℤ) :
    (labelledAmbientLMap α x n).comp (labelledSubgroupLMap α H x n)=
      (transportSubgroupLMap (S:=S) α H n).comp (labelledAmbientLMap (α.restrict H.subtype) x n) := by
  let d := labelledTransportAdjoint (α.restrict H.subtype) x
  let d₁ := labelledTransportAdjoint α x
  let d₂ := transportAdjointData (S:=S) (α.restrict H.subtype)
  let d' := transportAdjointData (S:=S) α
  have h₁ := projectiveSymmetricLMap_comp d (labelledSubgroupFunctor α H x)
    (labelledAmbientFunctor α x) d₁ d' (labelledSubgroupFunctor_adjoint α H x) (fun _=>rfl) n
  have h₂ := projectiveSymmetricLMap_comp d (labelledAmbientFunctor (α.restrict H.subtype) x)
    (transportSubgroupFunctor (S:=S) α H) d₂ d' (fun _=>rfl) (transportSubgroupFunctor_adjoint α H) n
  exact h₁.symm.trans h₂

omit [Fintype ι] in
theorem labelledSubgroupRationalLMap_ambient (n : ℤ) :
    (labelledAmbientRationalLMap α x n).comp (labelledSubgroupRationalLMap α H x n)=
      (rationalTransportSubgroupLMap (S:=S) α H n).comp (labelledAmbientRationalLMap (α.restrict H.subtype) x n) := by
  apply TensorProduct.ext'
  intro q b
  exact congrArg (q ⊗ₜ[ℤ] ·) (DFunLike.congr_fun (labelledSubgroupLMap_ambient α H x n) b)

end Novikov
