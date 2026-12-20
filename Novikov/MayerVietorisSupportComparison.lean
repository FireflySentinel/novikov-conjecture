module

public import Novikov.MayerVietorisTransition
public import Novikov.CompactSupportOpenNaturality

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex
open scoped Classical Simplicial Topology

namespace Novikov

universe u

variable {X : TopCat.{u}}

set_option backward.isDefEq.respectTransparency false in
lemma singularRelativeIso_natural {A B : Set X} (h : A ⊆ B) :
    (singularChainSubmodule A).quotientMap (singularChainSubmodule B) (singularChainSubmodule_mono h) ≫ (singularChainSubmoduleRelativeIso B).hom =
      (singularChainSubmoduleRelativeIso A).hom ≫ relativePairComplexMap (𝟙 X) A B h := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  obtain ⟨c,rfl⟩ := Submodule.Quotient.mk_surjective ((singularChainSubmodule A).degree n) z
  change basisQuotientEquiv (singularInside B n) (Submodule.Quotient.mk c) =
    relativePairDegreeMap (𝟙 X) A B n (basisQuotientEquiv (singularInside A n) (Submodule.Quotient.mk c))
  rw [basisQuotientEquiv_mk,basisQuotientEquiv_mk,relativePairDegreeMap_id_project A B h]

def relativeUnionChainComparison (A B : Set X) : ((singularChainSubmodule A).sup (singularChainSubmodule B)).quotientComplex ⟶ relativeSingularComplex (A∪B) :=
  ChainSubmodule.quotientMap _ _ (singularChainSubmodule_sup_le A B) ≫ (singularChainSubmoduleRelativeIso (A∪B)).hom

set_option backward.isDefEq.respectTransparency false in
lemma relativeUnionChainComparison_natural {A B A' B' : Set X} (hA : A ⊆ A') (hB : B ⊆ B') :
    ChainSubmodule.quotientMap ((singularChainSubmodule A).sup (singularChainSubmodule B)) ((singularChainSubmodule A').sup (singularChainSubmodule B'))
        (fun n => sup_le_sup (singularChainSubmodule_mono hA n) (singularChainSubmodule_mono hB n)) ≫ relativeUnionChainComparison A' B' =
      relativeUnionChainComparison A B ≫ relativePairComplexMap (𝟙 X) (A∪B) (A'∪B') (Set.union_subset_union hA hB) := by
  unfold relativeUnionChainComparison
  rw [Category.assoc,←singularRelativeIso_natural (Set.union_subset_union hA hB),←Category.assoc,←Category.assoc,
    ChainSubmodule.quotientMap_trans,ChainSubmodule.quotientMap_trans]

set_option backward.isDefEq.respectTransparency false in
theorem relativeOpenUnionCochainMap_natural {A B A' B' : Set X} (hA : A ⊆ A') (hB : B ⊆ B') :
    dualRationalChainMap (relativePairComplexMap (𝟙 X) (A∪B) (A'∪B') (Set.union_subset_union hA hB)) ≫ relativeOpenUnionCochainMap A B =
      relativeOpenUnionCochainMap A' B' ≫ (relativeMayerVietorisTransition hA hB).τ₁ := by
  change dualRationalChainMap _ ≫ dualRationalChainMap (relativeUnionChainComparison A B) =
    dualRationalChainMap (relativeUnionChainComparison A' B') ≫ dualRationalChainMap _
  rw [←dualRationalChainMap_comp,←dualRationalChainMap_comp]
  exact congrArg (fun f => dualRationalChainMap f) (relativeUnionChainComparison_natural hA hB).symm

def relativeInterChainComparison (A B : Set X) : ((singularChainSubmodule A).inf (singularChainSubmodule B)).quotientComplex ⟶ relativeSingularComplex (A∩B) :=
  ChainSubmodule.quotientMap _ _ (fun n => le_of_eq (congrArg (fun P => P.degree n) (singularChainSubmodule_inf A B))) ≫
     (singularChainSubmoduleRelativeIso (A∩B)).hom

instance relativeInterChainComparison_isIso (A B : Set X) : IsIso (relativeInterChainComparison A B) := by
  have helper {C : ChainComplex (ModuleCat.{u} ℚ) ℕ} (P Q : ChainSubmodule C) (h : P = Q) (hle : ∀ n, P.degree n ≤ Q.degree n) :
      IsIso (P.quotientMap Q hle) := by
    subst Q
    rw [ChainSubmodule.quotientMap_identity]
    infer_instance
  have := helper _ _ (singularChainSubmodule_inf A B) (fun n => le_of_eq (congrArg (fun P => P.degree n) (singularChainSubmodule_inf A B)))
  unfold relativeInterChainComparison
  infer_instance

set_option backward.isDefEq.respectTransparency false in
theorem relativeInterChainComparison_natural {A B A' B' : Set X} (hA : A ⊆ A') (hB : B ⊆ B') :
    ChainSubmodule.quotientMap ((singularChainSubmodule A).inf (singularChainSubmodule B)) ((singularChainSubmodule A').inf (singularChainSubmodule B'))
        (fun n => inf_le_inf (singularChainSubmodule_mono hA n) (singularChainSubmodule_mono hB n)) ≫ relativeInterChainComparison A' B' =
      relativeInterChainComparison A B ≫ relativePairComplexMap (𝟙 X) (A∩B) (A'∩B') (Set.inter_subset_inter hA hB) := by
  unfold relativeInterChainComparison
  rw [Category.assoc,←singularRelativeIso_natural (Set.inter_subset_inter hA hB),←Category.assoc,←Category.assoc,
    ChainSubmodule.quotientMap_trans,ChainSubmodule.quotientMap_trans]

def relativeInterCochainComparison (A B : Set X) : relativeCochainComplex (A∩B) ⟶ (relativeCohomologyMayerVietorisShortComplex A B).X₃ :=
  dualRationalChainMap (relativeInterChainComparison A B)

theorem relativeInterCochainComparison_quasiIso (A B : Set X) : QuasiIso (relativeInterCochainComparison A B) :=
  dualRationalChainMap_quasiIso (relativeInterChainComparison A B) inferInstance

set_option backward.isDefEq.respectTransparency false in
theorem relativeInterCochainComparison_natural {A B A' B' : Set X} (hA : A ⊆ A') (hB : B ⊆ B') :
    dualRationalChainMap (relativePairComplexMap (𝟙 X) (A∩B) (A'∩B') (Set.inter_subset_inter hA hB)) ≫ relativeInterCochainComparison A B =
      relativeInterCochainComparison A' B' ≫ (relativeMayerVietorisTransition hA hB).τ₃ := by
  change dualRationalChainMap _ ≫ dualRationalChainMap (relativeInterChainComparison A B) =
    dualRationalChainMap (relativeInterChainComparison A' B') ≫ dualRationalChainMap _
  rw [←dualRationalChainMap_comp,←dualRationalChainMap_comp]
  exact congrArg (fun f => dualRationalChainMap f) (relativeInterChainComparison_natural hA hB).symm

end Novikov
