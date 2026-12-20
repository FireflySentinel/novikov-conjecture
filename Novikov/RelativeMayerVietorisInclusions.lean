module

public import Novikov.CompactMayerVietorisMiddle

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex
open scoped Classical

namespace Novikov

universe u

variable {X : TopCat.{u}}

set_option backward.isDefEq.respectTransparency false in
lemma relativeUnionChainComparison_inl (A B : Set X) :
    chainProductInl (singularChainSubmodule A).quotientComplex (singularChainSubmodule B).quotientComplex ≫
      (singularChainSubmodule A).quotientUnionChainMap (singularChainSubmodule B) ≫ relativeUnionChainComparison A B =
    (singularChainSubmoduleRelativeIso A).hom ≫ relativePairComplexMap (𝟙 X) A (A∪B) Set.subset_union_left := by
  rw [←singularRelativeIso_natural Set.subset_union_left]
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨c,rfl⟩ := Submodule.Quotient.mk_surjective (insideChainDegree A n) x
  let P := insideChainDegree A n
  let Q := insideChainDegree B n
  let T := insideChainDegree (A∪B) n
  let f := submoduleQuotientInclusion (P⊔Q) T (singularChainSubmodule_sup_le A B n)
  change basisQuotientEquiv (singularInside (A∪B) n) (f
    (Submodule.Quotient.mk c + (-(submoduleQuotientInclusion Q (P⊔Q) le_sup_right)) 0 :
      (freeSimplicialComplex (TopCat.toSSet.obj X)).X n ⧸ (P⊔Q))) =
    basisQuotientEquiv (singularInside (A∪B) n) (Submodule.Quotient.mk c)
  rw [map_zero,add_zero]
  rfl

set_option backward.isDefEq.respectTransparency false in
lemma relativeUnionChainComparison_inr (A B : Set X) :
    chainProductInr (singularChainSubmodule A).quotientComplex (singularChainSubmodule B).quotientComplex ≫
      (singularChainSubmodule A).quotientUnionChainMap (singularChainSubmodule B) ≫ relativeUnionChainComparison A B =
    -((singularChainSubmoduleRelativeIso B).hom ≫ relativePairComplexMap (𝟙 X) B (A∪B) Set.subset_union_right) := by
  rw [←singularRelativeIso_natural Set.subset_union_right]
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨c,rfl⟩ := Submodule.Quotient.mk_surjective (insideChainDegree B n) x
  let P := insideChainDegree A n
  let Q := insideChainDegree B n
  let T := insideChainDegree (A∪B) n
  let f := submoduleQuotientInclusion (P⊔Q) T (singularChainSubmodule_sup_le A B n)
  change basisQuotientEquiv (singularInside (A∪B) n) (f
    (submoduleQuotientInclusion P (P⊔Q) le_sup_left 0 +
      -(Submodule.Quotient.mk c : (freeSimplicialComplex (TopCat.toSSet.obj X)).X n ⧸ (P⊔Q)))) =
    -basisQuotientEquiv (singularInside (A∪B) n) (Submodule.Quotient.mk c)
  rw [map_zero,zero_add,map_neg,map_neg]
  rfl

set_option backward.isDefEq.respectTransparency false in
lemma relativeInterChainComparison_fst (A B : Set X) :
    (singularChainSubmodule A).quotientInterChainMap (singularChainSubmodule B) ≫
      chainProductFst (singularChainSubmodule A).quotientComplex (singularChainSubmodule B).quotientComplex ≫
      (singularChainSubmoduleRelativeIso A).hom =
    relativeInterChainComparison A B ≫ relativePairComplexMap (𝟙 X) (A∩B) A Set.inter_subset_left := by
  unfold relativeInterChainComparison
  rw [Category.assoc,←singularRelativeIso_natural Set.inter_subset_left]
  rw [←Category.assoc (((singularChainSubmodule A).inf (singularChainSubmodule B)).quotientMap _ _),ChainSubmodule.quotientMap_trans]
  ext n : 1
  rfl

set_option backward.isDefEq.respectTransparency false in
lemma relativeInterChainComparison_snd (A B : Set X) :
    (singularChainSubmodule A).quotientInterChainMap (singularChainSubmodule B) ≫
      chainProductSnd (singularChainSubmodule A).quotientComplex (singularChainSubmodule B).quotientComplex ≫
      (singularChainSubmoduleRelativeIso B).hom =
    relativeInterChainComparison A B ≫ relativePairComplexMap (𝟙 X) (A∩B) B Set.inter_subset_right := by
  unfold relativeInterChainComparison
  rw [Category.assoc,←singularRelativeIso_natural Set.inter_subset_right]
  rw [←Category.assoc (((singularChainSubmodule A).inf (singularChainSubmodule B)).quotientMap _ _),ChainSubmodule.quotientMap_trans]
  ext n : 1
  rfl

set_option backward.isDefEq.respectTransparency false in
lemma dualRationalChainMap_neg {C D : ChainComplex (ModuleCat.{u} ℚ) ℕ} (f : C ⟶ D) :
    dualRationalChainMap (-f) = -(dualRationalChainMap f) := by
  rw [←add_eq_zero_iff_eq_neg,←dualRationalChainMap_add,neg_add_cancel,dualRationalChainMap_zero]

set_option backward.isDefEq.respectTransparency false in
theorem relativeMayerVietorisFirst_inclusions (A B : Set X) (n : ℕ) (a : relativeCohomology (A∪B) n) :
    relativeMayerVietorisMiddleEquiv A B n
      (HomologicalComplex.homologyMap (relativeCohomologyMayerVietorisShortComplex A B).f n
        (HomologicalComplex.homologyMap (relativeOpenUnionCochainMap A B) n a)) =
    (HomologicalComplex.homologyMap (relativeSetRestriction (X := X) (show A ⊆ A∪B from Set.subset_union_left)) n a,
      -(HomologicalComplex.homologyMap (relativeSetRestriction (X := X) (show B ⊆ A∪B from Set.subset_union_right)) n a)) := by
  let P := singularChainSubmodule A
  let Q := singularChainSubmodule B
  let eA := singularChainSubmoduleRelativeIso A
  let eB := singularChainSubmoduleRelativeIso B
  apply Prod.ext
  · change (HomologicalComplex.homologyMap (dualRationalChainMap (relativeUnionChainComparison A B)) n ≫
      HomologicalComplex.homologyMap (dualRationalChainMap (P.quotientUnionChainMap Q)) n ≫
      HomologicalComplex.homologyMap (dualRationalChainMap (chainProductInl P.quotientComplex Q.quotientComplex)) n ≫
      HomologicalComplex.homologyMap (dualRationalChainMap eA.inv) n) a = _
    simp only [←HomologicalComplex.homologyMap_comp,←dualRationalChainMap_comp]
    simp only [Category.assoc]
    rw [relativeUnionChainComparison_inl,
      Iso.inv_hom_id_assoc]
  · change (HomologicalComplex.homologyMap (dualRationalChainMap (relativeUnionChainComparison A B)) n ≫
      HomologicalComplex.homologyMap (dualRationalChainMap (P.quotientUnionChainMap Q)) n ≫
      HomologicalComplex.homologyMap (dualRationalChainMap (chainProductInr P.quotientComplex Q.quotientComplex)) n ≫
      HomologicalComplex.homologyMap (dualRationalChainMap eB.inv) n) a = _
    simp only [←HomologicalComplex.homologyMap_comp,←dualRationalChainMap_comp]
    simp only [Category.assoc]
    rw [relativeUnionChainComparison_inr,
      Preadditive.comp_neg,Iso.inv_hom_id_assoc,dualRationalChainMap_neg,HomologicalComplex.homologyMap_neg]
    rfl

set_option backward.isDefEq.respectTransparency false in
theorem relativeMayerVietorisSecond_inclusions (A B : Set X) (n : ℕ) (a : relativeCohomology A n) (b : relativeCohomology B n) :
    HomologicalComplex.homologyMap (relativeCohomologyMayerVietorisShortComplex A B).g n
      ((relativeMayerVietorisMiddleEquiv A B n).symm (a,b)) =
    HomologicalComplex.homologyMap (relativeInterCochainComparison A B) n
      (HomologicalComplex.homologyMap (relativeSetRestriction (X := X) (show A∩B ⊆ A from Set.inter_subset_left)) n a +
        HomologicalComplex.homologyMap (relativeSetRestriction (X := X) (show A∩B ⊆ B from Set.inter_subset_right)) n b) := by
  let P := singularChainSubmodule A
  let Q := singularChainSubmodule B
  let eA := singularChainSubmoduleRelativeIso A
  let eB := singularChainSubmoduleRelativeIso B
  let f := HomologicalComplex.homologyMap (dualRationalChainMap (P.quotientInterChainMap Q)) n
  change f ((HomologicalComplex.homologyMap (dualRationalChainMap eA.hom) n ≫
    HomologicalComplex.homologyMap (dualRationalChainMap (chainProductFst P.quotientComplex Q.quotientComplex)) n) a +
    (HomologicalComplex.homologyMap (dualRationalChainMap eB.hom) n ≫
    HomologicalComplex.homologyMap (dualRationalChainMap (chainProductSnd P.quotientComplex Q.quotientComplex)) n) b) = _
  rw [map_add,map_add]
  apply congrArg₂ (· + ·)
  · change (HomologicalComplex.homologyMap (dualRationalChainMap eA.hom) n ≫
      HomologicalComplex.homologyMap (dualRationalChainMap (chainProductFst P.quotientComplex Q.quotientComplex)) n ≫ f) a = _
    have h : HomologicalComplex.homologyMap (dualRationalChainMap eA.hom) n ≫
      HomologicalComplex.homologyMap (dualRationalChainMap (chainProductFst P.quotientComplex Q.quotientComplex)) n ≫ f =
      HomologicalComplex.homologyMap (relativeSetRestriction (X := X) (show A∩B ⊆ A from Set.inter_subset_left)) n ≫
      HomologicalComplex.homologyMap (relativeInterCochainComparison A B) n := by
        dsimp only [f,relativeSetRestriction,relativeInterCochainComparison]
        simp only [←HomologicalComplex.homologyMap_comp,←dualRationalChainMap_comp,Category.assoc]
        rw [relativeInterChainComparison_fst]
    exact ConcreteCategory.congr_hom h a
  · change (HomologicalComplex.homologyMap (dualRationalChainMap eB.hom) n ≫
      HomologicalComplex.homologyMap (dualRationalChainMap (chainProductSnd P.quotientComplex Q.quotientComplex)) n ≫ f) b = _
    have h : HomologicalComplex.homologyMap (dualRationalChainMap eB.hom) n ≫
      HomologicalComplex.homologyMap (dualRationalChainMap (chainProductSnd P.quotientComplex Q.quotientComplex)) n ≫ f =
      HomologicalComplex.homologyMap (relativeSetRestriction (X := X) (show A∩B ⊆ B from Set.inter_subset_right)) n ≫
      HomologicalComplex.homologyMap (relativeInterCochainComparison A B) n := by
        dsimp only [f,relativeSetRestriction,relativeInterCochainComparison]
        simp only [←HomologicalComplex.homologyMap_comp,←dualRationalChainMap_comp,Category.assoc]
        rw [relativeInterChainComparison_snd]
    exact ConcreteCategory.congr_hom h b

end Novikov
