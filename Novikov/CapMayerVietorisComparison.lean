module

public import Novikov.CapMayerVietorisConnecting
public import Novikov.CapClosedOnSmall

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex
open scoped Classical Simplicial BigOperators Topology

namespace Novikov

universe u

variable {X : TopCat.{u}}

set_option backward.isDefEq.respectTransparency false in
lemma relativeInterCochainComparison_quotientCochain (A B : Set X) (q : ℕ) (φ : (relativeCochainComplex (A∩B)).X q)
    (hφ : ((singularChainSubmodule A).inf (singularChainSubmodule B)).degree q ≤ LinearMap.ker (freeCochain X q (relativeCochainInclusionDegree (A∩B) q φ))) :
    (relativeInterCochainComparison A B).f q φ = quotientCochain ((singularChainSubmodule A).inf (singularChainSubmodule B)) q
      (relativeCochainInclusionDegree (A∩B) q φ) hφ := by
  apply LinearMap.ext
  intro z
  obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective (((singularChainSubmodule A).inf (singularChainSubmodule B)).degree q) z
  change φ (basisQuotientEquiv (singularInside (A∩B) q) (Submodule.Quotient.mk w)) =
    relativeCochainInclusionDegree (A∩B) q φ (freeToSimpChain (TopCat.toSSet.obj X) q w)
  rw [basisQuotientEquiv_mk,relativeCochainInclusionDegree_apply]
  exact congrArg (fun c => φ (relativeSingularProject (A∩B) q c)) (ConcreteCategory.congr_hom (simpChainFreeIso (TopCat.toSSet.obj X) q).inv_hom_id w).symm

set_option backward.isDefEq.respectTransparency false in
lemma relativeOpenUnionCochainMap_inclusion_degree (A B : Set X) (q : ℕ) (φ : (relativeCochainComplex (A∪B)).X q) :
    (singularQuotientCochainInclusion ((singularChainSubmodule A).sup (singularChainSubmodule B))).f q ((relativeOpenUnionCochainMap A B).f q φ) =
      relativeCochainInclusionDegree (A∪B) q φ :=
  ConcreteCategory.congr_hom (congrArg (fun f : relativeCochainComplex (A∪B) ⟶ rationalCochainComplex X => f.f q)
    (relativeOpenUnionCochainMap_inclusion A B)) φ

set_option backward.isDefEq.respectTransparency false in
theorem relativeMayerVietoris_cap_comparison (U V A B : Set X) (hA : IsOpen A) (hB : IsOpen B) (p q : ℕ)
    (φ : relativeCocycle (A∩B) q) (z : smallSingularSubmodule (excisiveSupportCover U V Aᶜ Bᶜ) (p+q+1))
    (hz : freeSimplicialBoundary (TopCat.toSSet.obj X) (p+q) z.1 ∈ insideChainDegree (A∩B) (p+q)) :
    ∃ (ψ : relativeCocycle (A∪B) (q+1)) (a : LinearMap.ker (chainDegreeShortComplex (mayerVietorisShortComplex U V).X₃ (p+1)).g.hom)
      (c : LinearMap.ker (chainDegreeShortComplex (insideChainComplex (U∩V)) p).g.hom),
      (relativeCohomologyMayerVietorisShortExact A B).δ q (q+1) (by simp)
        (HomologicalComplex.homologyMap (relativeInterCochainComparison A B) q (cochainClass (relativeCochainComplex (A∩B)) q φ)) =
        HomologicalComplex.homologyMap (relativeOpenUnionCochainMap A B) (q+1) (cochainClass (relativeCochainComplex (A∪B)) (q+1) ψ) ∧
      a.1.1 = freeSingularCapAt X (p+1) q (p+q+1) (by omega) (relativeCocycleInclusion (A∩B) q φ).1 z.1 ∧
      c.1.1 = freeSingularCapAt X p (q+1) (p+q+1) (by omega) (relativeCocycleInclusion (A∪B) (q+1) ψ).1 z.1 ∧
      mayerVietorisConnectingSmall U V p (chainClass (mayerVietorisShortComplex U V).X₃ (p+1) a) =
        -((-1 : ℚ)^p • chainClass (insideChainComplex (U∩V)) p c) := by
  let φ' := relativeCocycleInclusion (A∩B) q φ
  have hφ : IsRelativeCochain (Aᶜ∪Bᶜ)ᶜ q φ'.1 := by
    rw [Set.compl_union,compl_compl,compl_compl]
    exact relativeCochainInclusionDegree_relative (A∩B) q φ.1
  have hcoh := relativeMayerVietorisConnecting_rep A B q φ' (relativeCochainInclusionDegree_relative (A∩B) q φ.1)
  obtain ⟨hf,hη,aC,cC,haC,hcC,hδ⟩ := hcoh
  let C := (relativeCohomologyMayerVietorisShortComplex A B).X₁
  let f := relativeOpenUnionCochainMap A B
  have : QuasiIso f := relativeOpenUnionCochainMap_quasiIso A B hA hB
  let e := asIso (HomologicalComplex.homologyMap f (q+1))
  obtain ⟨ψ,hψ⟩ := cochainClass_surjective (relativeCochainComplex (A∪B)) (q+1) (e.inv (cochainClass C (q+1) cC))
  have hψ' : HomologicalComplex.homologyMap f (q+1) (cochainClass (relativeCochainComplex (A∪B)) (q+1) ψ) = cochainClass C (q+1) cC := by
    change e.hom (cochainClass (relativeCochainComplex (A∪B)) (q+1) ψ) = _
    rw [hψ]
    exact ConcreteCategory.congr_hom e.inv_hom_id _
  let wC := shortComplexCycleMap ((shortComplexFunctor' _ _ ((q+1)-1) (q+1) (q+1+1)).map f) ψ
  have hclasses : cochainClass C (q+1) cC = cochainClass C (q+1) wC := by
    rw [cochainClass_natural] at hψ'
    exact hψ'.symm
  have h_aC : shortComplexCycleMap ((shortComplexFunctor' _ _ (q-1) q (q+1)).map (relativeInterCochainComparison A B)) φ = aC := by
    apply Subtype.ext
    change (relativeInterCochainComparison A B).f q φ.1 = aC.1
    rw [haC]
    exact relativeInterCochainComparison_quotientCochain A B q φ.1 hf
  let ψ' := relativeCocycleInclusion (A∪B) (q+1) ψ
  have hA' : IsRelativeCochain Aᶜᶜ (q+1) ψ'.1 := relativeCochain_mono ((compl_compl A).le.trans Set.subset_union_left) _ _
    (relativeCochainInclusionDegree_relative (A∪B) (q+1) ψ.1)
  have hB' : IsRelativeCochain Bᶜᶜ (q+1) ψ'.1 := relativeCochain_mono ((compl_compl B).le.trans Set.subset_union_right) _ _
    (relativeCochainInclusionDegree_relative (A∪B) (q+1) ψ.1)
  have hz' : freeSimplicialBoundary (TopCat.toSSet.obj X) (p+q) z.1 ∈ insideChainDegree (Aᶜᶜ∩Bᶜᶜ) (p+q) := by simpa only [compl_compl] using hz
  let c := capClosedOnSmallSupportCycle U V Aᶜ Bᶜ p q ψ' hA' hB' z hz'
  obtain ⟨a,c',ha,hc',hcon⟩ := capMayerVietorisConnecting_on_chain U V Aᶜ Bᶜ p q φ' hφ z hz'
  refine ⟨ψ,a,c,?_,ha,rfl,?_⟩
  · rw [cochainClass_natural,h_aC,hδ,hψ']
  · rw [hcon,←map_smul,←map_neg]
    apply (chainClass_eq_iff_boundary (insideChainComplex (U∩V)) p c' (-((-1 : ℚ)^p • c))).mpr
    obtain ⟨w,hw⟩ := smallCap_same_cohomologyClass U V A B p q z hz' cC wC hclasses
    have hw' : freeSimplicialBoundary (TopCat.toSSet.obj X) p w.1 =
        freeSingularCapAt X p (q+1) (p+q+1) (by omega) ((rationalCochainComplex X).d q (q+1) (cochainSupportedPart Aᶜ q φ'.1)) z.1 -
        freeSingularCapAt X p (q+1) (p+q+1) (by omega) ψ'.1 z.1 := by
      change _ = freeSingularCapAt X p (q+1) (p+q+1) (by omega)
        ((singularQuotientCochainInclusion ((singularChainSubmodule A).sup (singularChainSubmodule B))).f (q+1) cC.1) z.1 -
        freeSingularCapAt X p (q+1) (p+q+1) (by omega)
          ((singularQuotientCochainInclusion ((singularChainSubmodule A).sup (singularChainSubmodule B))).f (q+1) (f.f (q+1) ψ.1)) z.1 at hw
      rw [hcC,singularQuotientCochainInclusion_quotientCochain,relativeOpenUnionCochainMap_inclusion_degree] at hw
      exact hw
    refine ⟨-((-1 : ℚ)^p • w),?_⟩
    apply Subtype.ext
    rw [insideChainComplex_d]
    change freeSimplicialBoundary (TopCat.toSSet.obj X) p (-((-1 : ℚ)^p • w.1)) = c'.1.1 - -((-1 : ℚ)^p • c.1.1)
    have hc : c.1.1 = freeSingularCapAt X p (q+1) (p+q+1) (by omega) ψ'.1 z.1 := rfl
    rw [map_neg,map_smul,hw',hc',hc,smul_sub,neg_sub,sub_neg_eq_add,sub_eq_add_neg,add_comm]

end Novikov
