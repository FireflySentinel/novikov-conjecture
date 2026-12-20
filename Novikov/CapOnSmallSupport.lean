module

public import Novikov.MayerVietorisCochainClass
public import Novikov.ChainClassNaturality
public import Novikov.MayerVietorisSupportComparison

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex
open scoped Classical Simplicial BigOperators Topology

namespace Novikov

universe u

variable {X : TopCat.{u}}

def singularQuotientCochainInclusion (P : ChainSubmodule (singularFreeChains X)) :
    dualRationalChainComplex P.quotientComplex ⟶ rationalCochainComplex X :=
  dualRationalChainMap ((simpChainFreeComplexIso (TopCat.toSSet.obj X)).hom ≫ P.quotientProjection)

set_option backward.isDefEq.respectTransparency false in
lemma singularQuotientCochainInclusion_quotientCochain (P : ChainSubmodule (singularFreeChains X)) (n : ℕ) (φ : (rationalCochainComplex X).X n)
    (hφ : P.degree n ≤ LinearMap.ker (freeCochain X n φ)) : (singularQuotientCochainInclusion P).f n (quotientCochain P n φ hφ) = φ := by
  apply LinearMap.ext
  intro c
  change φ (freeToSimpChain (TopCat.toSSet.obj X) n (simpChainToFree (TopCat.toSSet.obj X) n c)) = φ c
  exact congrArg φ (ConcreteCategory.congr_hom (simpChainFreeIso (TopCat.toSSet.obj X) n).hom_inv_id c)

set_option backward.isDefEq.respectTransparency false in
lemma relativeOpenUnionCochainMap_inclusion (A B : Set X) :
    relativeOpenUnionCochainMap A B ≫ singularQuotientCochainInclusion ((singularChainSubmodule A).sup (singularChainSubmodule B)) =
      relativeCochainInclusion (A∪B) := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  apply LinearMap.ext
  intro c
  change φ (basisQuotientEquiv (singularInside (A∪B) n) (Submodule.Quotient.mk (simpChainToFree (TopCat.toSSet.obj X) n c))) =
    φ (relativeSingularProject (A∪B) n (simpChainToFree (TopCat.toSSet.obj X) n c))
  rw [basisQuotientEquiv_mk]

set_option backward.isDefEq.respectTransparency false in
lemma relativeInterCochainComparison_inclusion (A B : Set X) :
    relativeInterCochainComparison A B ≫ singularQuotientCochainInclusion ((singularChainSubmodule A).inf (singularChainSubmodule B)) =
      relativeCochainInclusion (A∩B) := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  apply LinearMap.ext
  intro c
  change φ (basisQuotientEquiv (singularInside (A∩B) n) (Submodule.Quotient.mk (simpChainToFree (TopCat.toSSet.obj X) n c))) =
    φ (relativeSingularProject (A∩B) n (simpChainToFree (TopCat.toSSet.obj X) n c))
  rw [basisQuotientEquiv_mk]

set_option backward.isDefEq.respectTransparency false in
lemma singularQuotientCochainInclusion_relative (P : ChainSubmodule (singularFreeChains X)) (A : Set X) (q : ℕ)
    (h : (singularChainSubmodule A).degree q ≤ P.degree q) (a : (dualRationalChainComplex P.quotientComplex).X q) :
    IsRelativeCochain A q ((singularQuotientCochainInclusion P).f q a) := by
  intro s hs
  change a (Submodule.Quotient.mk (simpChainToFree (TopCat.toSSet.obj X) q ((TopCat.toSSet.obj X).ιChainComplex s (R := rationalCoefficient.{u}) (ULift.up 1)))) = 0
  rw [simpChainToFree_ι_apply,show (Submodule.Quotient.mk (Finsupp.single s 1) : (singularFreeChains X).X q ⧸ P.degree q) = 0 from
    (Submodule.Quotient.mk_eq_zero (P.degree q)).mpr (h (Finsupp.single_mem_supported ℚ 1 hs)),map_zero]

set_option backward.isDefEq.respectTransparency false in
lemma smallCap_coboundary_boundary (U V K L : Set X) (p q : ℕ) (φ : (rationalCochainComplex X).X q)
    (hK : IsRelativeCochain Kᶜ q φ) (hL : IsRelativeCochain Lᶜ q φ)
    (z : smallSingularSubmodule (excisiveSupportCover U V K L) (p+q+1))
    (hz : freeSimplicialBoundary (TopCat.toSSet.obj X) (p+q) z.1 ∈ insideChainDegree (Kᶜ∩Lᶜ) (p+q)) :
    ∃ w : insideChainDegree (U∩V) (p+1), freeSimplicialBoundary (TopCat.toSSet.obj X) p w.1 =
      freeSingularCapAt X p (q+1) (p+q+1) (by omega) ((rationalCochainComplex X).d q (q+1) φ) z.1 := by
  let a := freeSingularCapAt X (p+1) q (p+q+1) (by omega) φ z.1
  have ha : a ∈ insideChainDegree (U∩V) (p+1) := freeSingularCapAt_inside_inter U V K L (p+1) q (p+q+1) (by omega) φ hK hL z
  let b := freeSingularCapAt X p (q+1) (p+q+1) (by omega) ((rationalCochainComplex X).d q (q+1) φ) z.1
  let s : ℚ := (-1)^p
  have hinv : s*s = 1 := by
    change (-1 : ℚ)^p * (-1 : ℚ)^p = 1
    rw [←mul_pow]
    norm_num
  have he := freeSingularCap_leibniz X p q φ z.1
  rw [insideChainDegree_inter] at hz
  have hz' := freeSingularCap_zero_on_inside Kᶜ p q φ hK _ hz.1
  change freeSingularCapAt X p q (p+q) rfl φ (freeSimplicialBoundary (TopCat.toSSet.obj X) (p+q) z.1) = 0 at hz'
  rw [hz'] at he
  have hboundary : freeSimplicialBoundary (TopCat.toSSet.obj X) p a = -(s • b) := eq_neg_of_add_eq_zero_left he.symm
  refine ⟨⟨(-s) • a,Submodule.smul_mem _ _ ha⟩,?_⟩
  change freeSimplicialBoundary (TopCat.toSSet.obj X) p ((-s) • a) = b
  rw [map_smul,hboundary,neg_smul,smul_neg,smul_smul,hinv,one_smul,neg_neg]

lemma freeSingularCapAt_sub_cochain (X : TopCat.{u}) (p q r : ℕ) (h : p+q=r)
    (φ η : (rationalCochainComplex X).X q) (z : freeSimplicialChain (TopCat.toSSet.obj X) r) :
    freeSingularCapAt X p q r h (φ-η) z = freeSingularCapAt X p q r h φ z - freeSingularCapAt X p q r h η z := by
  apply eq_sub_of_add_eq
  rw [←freeSingularCapAt_add_cochain,sub_add_cancel]

set_option backward.isDefEq.respectTransparency false in
theorem smallCap_same_cohomologyClass (U V A B : Set X) (p q : ℕ)
    (z : smallSingularSubmodule (excisiveSupportCover U V Aᶜ Bᶜ) (p+q+1))
    (hz : freeSimplicialBoundary (TopCat.toSSet.obj X) (p+q) z.1 ∈ insideChainDegree (Aᶜᶜ∩Bᶜᶜ) (p+q))
    (a b : LinearMap.ker (cochainDegreeShortComplex (dualRationalChainComplex ((singularChainSubmodule A).sup (singularChainSubmodule B)).quotientComplex) (q+1)).g.hom)
    (hab : cochainClass (dualRationalChainComplex ((singularChainSubmodule A).sup (singularChainSubmodule B)).quotientComplex) (q+1) a =
      cochainClass (dualRationalChainComplex ((singularChainSubmodule A).sup (singularChainSubmodule B)).quotientComplex) (q+1) b) :
    let I := singularQuotientCochainInclusion ((singularChainSubmodule A).sup (singularChainSubmodule B))
    ∃ w : insideChainDegree (U∩V) (p+1), freeSimplicialBoundary (TopCat.toSSet.obj X) p w.1 =
      freeSingularCapAt X p (q+1) (p+q+1) (by omega) (I.f (q+1) a.1) z.1 -
      freeSingularCapAt X p (q+1) (p+q+1) (by omega) (I.f (q+1) b.1) z.1 := by
  let P := (singularChainSubmodule A).sup (singularChainSubmodule B)
  let C := dualRationalChainComplex P.quotientComplex
  let I := singularQuotientCochainInclusion P
  have hzab : cochainClass C (q+1) (a-b) = 0 := by rw [map_sub,sub_eq_zero]; exact hab
  obtain ⟨u,hu⟩ := (cochainClass_zero_iff_boundary C (q+1) (a-b)).mp hzab
  change C.d q (q+1) u = a.1-b.1 at hu
  have hA : IsRelativeCochain Aᶜᶜ q (I.f q u) := by
    rw [compl_compl]
    exact singularQuotientCochainInclusion_relative P A q le_sup_left u
  have hB : IsRelativeCochain Bᶜᶜ q (I.f q u) := by
    rw [compl_compl]
    exact singularQuotientCochainInclusion_relative P B q le_sup_right u
  obtain ⟨w,hw⟩ := smallCap_coboundary_boundary U V Aᶜ Bᶜ p q (I.f q u) hA hB z hz
  have he := ConcreteCategory.congr_hom (I.comm q (q+1)) u
  change (rationalCochainComplex X).d q (q+1) (I.f q u) = I.f (q+1) (C.d q (q+1) u) at he
  rw [hu,map_sub] at he
  rw [he,freeSingularCapAt_sub_cochain] at hw
  exact ⟨w,hw⟩

end Novikov
