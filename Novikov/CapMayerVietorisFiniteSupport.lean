module

public import Novikov.CapMayerVietorisComparison
public import Novikov.RelativeCapInside
public import Novikov.CompactSupportCap
public import Novikov.RelativeSupportTransport

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex TopologicalSpace
open scoped Classical Simplicial Topology

namespace Novikov

universe u

variable {X : TopCat.{u}} [T2Space X]

def relativeCapExcisionHomologyIso (W K : Set X) (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W) (d : ℕ) :
    (relativeSingularComplex (X := TopCat.of W) ((Subtype.val : W → X) ⁻¹' Kᶜ)).homology d ≅
      (relativeSingularComplex Kᶜ).homology d := by
  have he : closure Wᶜ ⊆ interior Kᶜ := by
    rw [hW.isClosed_compl.closure_eq,hK.isClosed.isOpen_compl.interior_eq]
    exact Set.compl_subset_compl.mpr hKW
  have hq := relativeSingularExcision Kᶜ Wᶜ he
  rw [compl_compl] at hq
  exact asIso (HomologicalComplex.homologyMap (relativeSubspaceComplexMap Kᶜ W) d)

set_option backward.isDefEq.respectTransparency false in
theorem capMayerVietoris_finite_support (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcov : U∪V = Set.univ)
    (K L : Compacts X) (hKU : (K : Set X) ⊆ U) (hLV : (L : Set X) ⊆ V) (p q : ℕ)
    (z : CompactHomologyClasses X (p+q+1)) (φ : relativeCocycle (((K⊔L : Compacts X) : Set X)ᶜ) q) :
    let A := (K : Set X)ᶜ
    let B := (L : Set X)ᶜ
    let W := U∩V
    let Q := (K : Set X) ∩ (L : Set X)
    let Q' := (Subtype.val : W → X) ⁻¹' Qᶜ
    let i := relativeSubspaceComplexMap Qᶜ W
    let hKW := Set.inter_subset_inter hKU hLV
    let φ' := relativeCocycleSetCongr (compactJoin_compl K L) q φ
    ∃ ψ : relativeCocycle (A∪B) (q+1),
      (relativeCohomologyMayerVietorisShortExact A B).δ q (q+1) (by simp)
        (HomologicalComplex.homologyMap (relativeInterCochainComparison A B) q (cochainClass (relativeCochainComplex (A∩B)) q φ')) =
        HomologicalComplex.homologyMap (relativeOpenUnionCochainMap A B) (q+1) (cochainClass (relativeCochainComplex (A∪B)) (q+1) ψ) ∧
      ∃ β : relativeCocycle Qᶜ (q+1),
        relativeCochainInclusionDegree Qᶜ (q+1) β.1 = relativeCochainInclusionDegree (A∪B) (q+1) ψ.1 ∧
        mayerVietorisConnecting U V hU hV hcov p
          (relativeCapProduct (((K⊔L : Compacts X) : Set X)ᶜ) (p+1) q (p+q+1) (by omega) (z.value (K⊔L)) (cochainClass _ q φ)) =
        -((-1 : ℚ)^p • relativeCapProduct (X := TopCat.of W) Q' p (q+1) (p+q+1) (by omega)
          ((relativeCapExcisionHomologyIso W Q (hU.inter hV) (K.isCompact.inter L.isCompact) hKW (p+q+1)).inv
            (z.value ⟨Q,K.isCompact.inter L.isCompact⟩))
          (HomologicalComplex.homologyMap (dualRationalChainMap i) (q+1) (cochainClass (relativeCochainComplex Qᶜ) (q+1) β))) := by
  let A := (K : Set X)ᶜ
  let B := (L : Set X)ᶜ
  let W := U∩V
  let Q := (K : Set X) ∩ (L : Set X)
  let d := p+q+1
  let R := (((K⊔L : Compacts X) : Set X)ᶜ)
  let φ' := relativeCocycleSetCongr (compactJoin_compl K L) q φ
  have hQA : Qᶜ = A∪B := Set.compl_inter _ _
  obtain ⟨s,hs,hsclosed,hsClass⟩ := relativeHomologyClass_has_excisive_small_cycle R U V (K : Set X) (L : Set X)
    hU hV K.isCompact.isClosed L.isCompact.isClosed hKU hLV (p+q) (z.value (K⊔L))
  have hsmall : (K : Set X) = Aᶜ := (compl_compl _).symm
  have hsmall' : (L : Set X) = Bᶜ := (compl_compl _).symm
  let s₀ : smallSingularSubmodule (excisiveSupportCover U V (K : Set X) (L : Set X)) d := ⟨s.1.1,hs⟩
  let s' : smallSingularSubmodule (excisiveSupportCover U V Aᶜ Bᶜ) d := ⟨s.1.1,by rw [←hsmall,←hsmall']; exact hs⟩
  have hR : R = A∩B := compactJoin_compl K L
  have hφ' := relativeCocycleSetCongr_inclusion hR q φ
  obtain ⟨ψ,a,c,hδ,ha,hc,hcon⟩ := relativeMayerVietoris_cap_comparison U V A B K.isCompact.isClosed.isOpen_compl L.isCompact.isClosed.isOpen_compl p q φ' s'
    (by change freeSimplicialBoundary (TopCat.toSSet.obj X) (p+q) s.1.1 ∈ _; rwa [←hR])
  refine ⟨ψ,hδ,?_⟩
  have hψ : IsRelativeCochain Qᶜ (q+1) (relativeCochainInclusionDegree (A∪B) (q+1) ψ.1) := by
    rw [hQA]
    exact relativeCochainInclusionDegree_relative (A∪B) (q+1) ψ.1
  let β : relativeCocycle Qᶜ (q+1) := ⟨relativeCochainRestrictionDegree Qᶜ (q+1) (relativeCochainInclusionDegree (A∪B) (q+1) ψ.1),
    LinearMap.mem_ker.mpr (relativeCochainRestriction_cocycle Qᶜ (q+1) (relativeCocycleInclusion (A∪B) (q+1) ψ) hψ)⟩
  have hβ := relativeCochainInclusionRestriction Qᶜ (q+1) (relativeCochainInclusionDegree (A∪B) (q+1) ψ.1) hψ
  refine ⟨β,hβ,?_⟩
  let f := smallSingularInclusion (twoOpenCover U V) ≫ (simpChainFreeComplexIso (TopCat.toSSet.obj X)).inv
  let af := shortComplexCycleMap ((shortComplexFunctor' _ _ (p+2) (p+1) p).map f) a
  let t := relativeCapToAbsoluteShortMap R (p+1) q d (by dsimp [d]; omega)
    (relativeCocycleInclusion R q φ) (relativeCochainInclusionDegree_relative R q φ.1)
  have haf : af = shortComplexCycleMap t s := by
    apply Subtype.ext
    change freeToSimpChain (TopCat.toSSet.obj X) (p+1) a.1.1 = freeToSimpChain (TopCat.toSSet.obj X) (p+1)
      (freeSingularCapAt X (p+1) q d (by dsimp [d]; omega) (relativeCocycleInclusion R q φ).1 s.1.1)
    rw [ha,hφ']
  have haH := chainClass_natural f (p+1) a
  change _ = chainClass _ (p+1) af at haH
  have hcap : (mayerVietorisCoverHomologyIso U V hU hV hcov (p+1)).hom (chainClass (mayerVietorisShortComplex U V).X₃ (p+1) a) =
      relativeCapProduct R (p+1) q d (by dsimp [d]; omega) (z.value (K⊔L)) (cochainClass _ q φ) := by
    change HomologicalComplex.homologyMap (simpChainFreeComplexIso (TopCat.toSSet.obj X)).inv (p+1)
      (HomologicalComplex.homologyMap (smallSingularInclusion (twoOpenCover U V)) (p+1) (chainClass _ (p+1) a)) = _
    rw [←CategoryTheory.comp_apply,←HomologicalComplex.homologyMap_comp]
    rw [haH,haf,←hsClass,relativeCapProduct_on_classes]
    rfl
  rw [←hcap]
  have hconn : (mayerVietorisCoverHomologyIso U V hU hV hcov (p+1)).hom ≫ mayerVietorisConnecting U V hU hV hcov p =
      mayerVietorisConnectingSmall U V p ≫ (mayerVietorisSubspaceHomologyIso W p).hom := by
    unfold mayerVietorisConnecting
    rw [Iso.hom_inv_id_assoc]
  have hn := ConcreteCategory.congr_hom hconn (chainClass (mayerVietorisShortComplex U V).X₃ (p+1) a)
  change mayerVietorisConnecting U V hU hV hcov p
    ((mayerVietorisCoverHomologyIso U V hU hV hcov (p+1)).hom (chainClass (mayerVietorisShortComplex U V).X₃ (p+1) a)) =
      (mayerVietorisSubspaceHomologyIso W p).hom (mayerVietorisConnectingSmall U V p (chainClass (mayerVietorisShortComplex U V).X₃ (p+1) a)) at hn
  rw [hn]
  rw [hcon,map_neg,map_smul]
  apply congrArg (-·)
  apply congrArg ((-1 : ℚ)^p • ·)
  let J : Compacts X := ⟨Q,K.isCompact.inter L.isCompact⟩
  have hJ : J ≤ K⊔L := Set.inter_subset_left.trans Set.subset_union_left
  have hr : Set.MapsTo (𝟙 X : X ⟶ X) R Qᶜ := Set.compl_subset_compl.mpr hJ
  let r := relativePairComplexMap (𝟙 X) R Qᶜ hr
  let cQ : relativeCycle Qᶜ d := shortComplexCycleMap ((shortComplexFunctor' _ _ (d+1) d (d-1)).map r) s
  have hrel : cQ.1 = relativeSingularProject Qᶜ d s.1.1 := by
    change relativePairDegreeMap (𝟙 X) R Qᶜ d s.1 = _
    calc
      _ = relativePairDegreeMap (𝟙 X) R Qᶜ d (relativeSingularProject R d s.1.1) :=
        congrArg _ (basisProjection_retract (singularInside R d) s.1).symm
      _ = _ := by rw [relativePairDegreeMap_project _ _ _ hr,TopCat.toSSet.map_id,freeSimplicialMap_id_apply]
  have hcQ : cQ.1.1 ∈ insideChainDegree W d := by
    have he := relativeProject_inside_excisiveCover U V (K : Set X) (L : Set X) d s₀
    rw [hrel]
    rw [hQA]
    exact he
  obtain ⟨b,t,hbt,ht,htcap⟩ := relativeCapProduct_inside_representative Qᶜ W p (q+1) d (by dsimp [d]; omega) cQ hcQ β
  have ht' : t.1.1 = c.1.1 := by
    rw [ht,hc]
    change relativeSingularCapAt Qᶜ p (q+1) d (by dsimp [d]; omega) (relativeCochainInclusionDegree Qᶜ (q+1) β.1) cQ.1 = _
    rw [hrel,relativeSingularCapAt_project _ _ _ _ _ _ (relativeCochainInclusionDegree_relative Qᶜ (q+1) β.1),hβ]
    rfl
  have htc : t = c := Subtype.ext (Subtype.ext ht')
  rw [←htc,htcap]
  congr 2
  let eQ := relativeCapExcisionHomologyIso W Q (hU.inter hV) (K.isCompact.inter L.isCompact) (Set.inter_subset_inter hKU hLV) d
  apply eQ.toLinearEquiv.injective
  change HomologicalComplex.homologyMap (relativeSubspaceComplexMap Qᶜ W) d (relativeHomologyClass (X := TopCat.of W) _ d b) = eQ.hom (eQ.inv (z.value J))
  rw [hbt,show eQ.hom (eQ.inv (z.value J)) = z.value J from ConcreteCategory.congr_hom eQ.inv_hom_id _]
  have hzQ := chainClass_natural r d s
  change supportedHomologyRestriction d (X := X) (K := (J : Set X)) (L := ((K⊔L : Compacts X) : Set X)) hJ
    (relativeHomologyClass R d s) = relativeHomologyClass Qᶜ d cQ at hzQ
  rw [←hzQ,hsClass,z.compatible J (K⊔L) hJ]

end Novikov
