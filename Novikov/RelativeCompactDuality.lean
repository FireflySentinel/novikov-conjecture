module

public import Novikov.ManifoldPoincareDuality

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex TopologicalSpace
open scoped Classical Simplicial Topology

namespace Novikov

universe u

variable {X : TopCat.{u}} (A : Set X) (hA : IsClosed A)

lemma boundary_avoids_compact (K : Compacts (↥(Aᶜ))) : A ⊆ ((ambientCompact Aᶜ K : Set X)ᶜ) := by
  intro x hx hxK
  exact (ambientCompact_subset Aᶜ K hxK) hx

def boundaryCompactChainMap (K : Compacts (↥(Aᶜ))) : relativeSingularComplex A ⟶ relativeSingularComplex ((ambientCompact Aᶜ K : Set X)ᶜ) :=
  relativePairComplexMap (𝟙 X) _ _ (boundary_avoids_compact A K)

set_option backward.isDefEq.respectTransparency false in
lemma boundaryCompactChainMap_natural' {K L : Compacts (↥(Aᶜ))} (h : K ≤ L) :
    boundaryCompactChainMap A L ≫ relativePairComplexMap (𝟙 X) ((ambientCompact Aᶜ L : Set X)ᶜ) ((ambientCompact Aᶜ K : Set X)ᶜ)
      (Set.compl_subset_compl.mpr (ambientCompact_mono Aᶜ h)) = boundaryCompactChainMap A K := by
  unfold boundaryCompactChainMap
  rw [←relativePairComplexMap_comp]
  rfl

variable [T2Space X]

set_option backward.isDefEq.respectTransparency false in
def relativeOrientationOnInterior {d : ℕ} (z : (relativeSingularComplex A).homology d) : CompactHomologyClasses (TopCat.of (Aᶜ : Set X)) d where
  value K := (openCompactHomologyIso Aᶜ hA.isOpen_compl K d).inv (homologyMap (boundaryCompactChainMap A K) d z)
  compatible K L h := by
    let eK := openCompactHomologyIso Aᶜ hA.isOpen_compl K d
    let eL := openCompactHomologyIso Aᶜ hA.isOpen_compl L d
    let zK := HomologicalComplex.homologyMap (boundaryCompactChainMap A K) d z
    let zL := HomologicalComplex.homologyMap (boundaryCompactChainMap A L) d z
    apply eK.toLinearEquiv.injective
    change eK.hom (supportedHomologyRestriction (X := TopCat.of (Aᶜ : Set X)) d h (eL.inv zL)) = eK.hom (eK.inv zK)
    have hn := ConcreteCategory.congr_hom (openCompactHomologyIso_natural Aᶜ hA.isOpen_compl h d) (eL.inv zL)
    change supportedHomologyRestriction d (X := X) (ambientCompact_mono Aᶜ h) (eL.hom (eL.inv zL)) =
      eK.hom (supportedHomologyRestriction (X := TopCat.of (Aᶜ : Set X)) d h (eL.inv zL)) at hn
    rw [Iso.inv_hom_id_apply] at hn
    rw [Iso.inv_hom_id_apply,←hn]
    unfold zL zK supportedHomologyRestriction
    rw [←CategoryTheory.comp_apply,←HomologicalComplex.homologyMap_comp,boundaryCompactChainMap_natural' A h]

def compactRelativeIntoBoundary (K : Compacts (↥(Aᶜ))) (q : ℕ) : relativeCohomology (X := TopCat.of (Aᶜ : Set X)) ((K : Set (↥(Aᶜ)))ᶜ) q ⟶ relativeCohomology A q :=
  (openCompactCohomologyIso Aᶜ hA.isOpen_compl K q).inv ≫ homologyMap (dualRationalChainMap (boundaryCompactChainMap A K)) q

set_option backward.isDefEq.respectTransparency false in
lemma compactRelativeIntoBoundary_natural {K L : Compacts (↥(Aᶜ))} (h : K ≤ L) (q : ℕ) :
    homologyMap (relativeSupportCochainMap (X := TopCat.of (Aᶜ : Set X)) K L h) q ≫ compactRelativeIntoBoundary A hA L q = compactRelativeIntoBoundary A hA K q := by
  unfold compactRelativeIntoBoundary
  rw [←Category.assoc,openCompactCohomologyIso_inv_natural Aᶜ hA.isOpen_compl h q,Category.assoc,←HomologicalComplex.homologyMap_comp]
  congr 2
  change dualRationalChainMap (relativePairComplexMap (𝟙 X) ((ambientCompact Aᶜ L : Set X)ᶜ) ((ambientCompact Aᶜ K : Set X)ᶜ)
      (Set.compl_subset_compl.mpr (ambientCompact_mono Aᶜ h))) ≫ dualRationalChainMap (boundaryCompactChainMap A L) = _
  rw [←dualRationalChainMap_comp,boundaryCompactChainMap_natural' A h]

set_option backward.isDefEq.respectTransparency false in
def compactToBoundaryCohomology (q : ℕ) : compactlySupportedCohomology (TopCat.of (Aᶜ : Set X)) q →ₗ[ℚ] relativeCohomology A q :=
  (Module.DirectLimit.lift ℚ (Compacts (↥(Aᶜ))) _ (compactSupportCohomologySystem (TopCat.of (Aᶜ : Set X)) q)
    (fun K => (compactRelativeIntoBoundary A hA K q).hom) (by
      intro K L h a
      exact ConcreteCategory.congr_hom (compactRelativeIntoBoundary_natural A hA h q) a)).comp
    (compactSupportColimitEquiv (TopCat.of (Aᶜ : Set X)) q).symm.toLinearMap

set_option backward.isDefEq.respectTransparency false in
theorem compactToBoundaryCohomology_on_relative (K : Compacts (↥(Aᶜ))) (q : ℕ) (a : relativeCohomology (X := TopCat.of (Aᶜ : Set X)) ((K : Set (↥(Aᶜ)))ᶜ) q) :
    compactToBoundaryCohomology A hA q (compactRelativeCohomologyMap (X := TopCat.of (Aᶜ : Set X)) (K : Set (↥(Aᶜ))) K.isCompact q a) = compactRelativeIntoBoundary A hA K q a := by
  let i := Module.DirectLimit.of ℚ (Compacts (↥(Aᶜ))) _ (compactSupportCohomologySystem (TopCat.of (Aᶜ : Set X)) q) K a
  have hi : compactSupportColimitEquiv (TopCat.of (Aᶜ : Set X)) q i = compactRelativeCohomologyMap (X := TopCat.of (Aᶜ : Set X)) _ K.isCompact q a := by
    simp only [compactSupportColimitEquiv,LinearEquiv.ofBijective_apply,i,compactSupportColimitMap,Module.DirectLimit.lift_of]
  rw [←hi]
  simp only [compactToBoundaryCohomology,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,i,Module.DirectLimit.lift_of]

set_option backward.isDefEq.respectTransparency false in
theorem compactToBoundaryCohomology_surjective_of_iso (K : Compacts (↥(Aᶜ))) (hK : QuasiIso (boundaryCompactChainMap A K)) (q : ℕ) :
    Function.Surjective (compactToBoundaryCohomology A hA q) := by
  have : QuasiIso (dualRationalChainMap (boundaryCompactChainMap A K)) := dualRationalChainMap_quasiIso _ hK
  have : IsIso (compactRelativeIntoBoundary A hA K q) := by unfold compactRelativeIntoBoundary; infer_instance
  intro a
  obtain ⟨b,hb⟩ := (ConcreteCategory.isIso_iff_bijective (compactRelativeIntoBoundary A hA K q)).mp inferInstance |>.surjective a
  exact ⟨compactRelativeCohomologyMap _ K.isCompact q b,(compactToBoundaryCohomology_on_relative A hA K q b).trans hb⟩

set_option backward.isDefEq.respectTransparency false in
lemma compactRelativeIntoBoundary_cap {d : ℕ} (z : (relativeSingularComplex A).homology d) (p q : ℕ) (h : p+q=d)
    (J : Compacts (↥(Aᶜ))) (b : relativeCohomology (X := TopCat.of (Aᶜ : Set X)) ((J : Set (↥(Aᶜ)))ᶜ) q) :
    relativeCapProduct (X := X) A p q d h z (compactRelativeIntoBoundary A hA J q b) =
      rationalHomologyMap (X := TopCat.of (Aᶜ : Set X)) (Y := X) (singularSubspaceIncl Aᶜ) p (relativeCapProduct (X := TopCat.of (Aᶜ : Set X)) ((J : Set (↥(Aᶜ)))ᶜ) p q d h ((relativeOrientationOnInterior (X := X) A hA z).value J) b) := by
  let E := ambientCompact Aᶜ J
  let e := openCompactCohomologyIso Aᶜ hA.isOpen_compl J q
  let f := openCompactHomologyIso Aᶜ hA.isOpen_compl J d
  let z' := HomologicalComplex.homologyMap (boundaryCompactChainMap A J) d z
  let a' := e.inv b
  have hn := relativeCapProduct_natural (singularSubspaceIncl Aᶜ) ((J : Set (↥(Aᶜ)))ᶜ) ((E : Set X)ᶜ) (ambientCompact_mapsTo_compl Aᶜ J) p q d h (f.inv z') a'
  change rationalHomologyMap (X := TopCat.of (Aᶜ : Set X)) (Y := X) (singularSubspaceIncl Aᶜ) p (relativeCapProduct (X := TopCat.of (Aᶜ : Set X)) ((J : Set (↥(Aᶜ)))ᶜ) p q d h (f.inv z') (e.hom a')) =
    relativeCapProduct (X := X) ((E : Set X)ᶜ) p q d h (f.hom (f.inv z')) a' at hn
  unfold a' at hn
  rw [Iso.inv_hom_id_apply,Iso.inv_hom_id_apply] at hn
  change relativeCapProduct (X := X) A p q d h z (HomologicalComplex.homologyMap (dualRationalChainMap (boundaryCompactChainMap A J)) q (e.inv b)) =
    rationalHomologyMap (X := TopCat.of (Aᶜ : Set X)) (Y := X) (singularSubspaceIncl Aᶜ) p (relativeCapProduct (X := TopCat.of (Aᶜ : Set X)) ((J : Set (↥(Aᶜ)))ᶜ) p q d h (f.inv z') b)
  rw [hn]
  have hm := relativeCapProduct_natural (𝟙 X) A ((E : Set X)ᶜ) (boundary_avoids_compact A J) p q d h z a'
  rw [rationalHomologyMap_id,LinearMap.id_apply] at hm
  exact hm

set_option backward.isDefEq.respectTransparency false in
lemma compactToBoundaryCohomology_cap_on_relative {d : ℕ} (z : (relativeSingularComplex A).homology d) (p q : ℕ) (h : p+q=d)
    (J : Compacts (↥(Aᶜ))) (b : relativeCohomology (X := TopCat.of (Aᶜ : Set X)) ((J : Set (↥(Aᶜ)))ᶜ) q) :
    let a := compactRelativeCohomologyMap (X := TopCat.of (Aᶜ : Set X)) (J : Set (↥(Aᶜ))) J.isCompact q b
    relativeCapProduct (X := X) A p q d h z (compactToBoundaryCohomology A hA q a) =
      rationalHomologyMap (X := TopCat.of (Aᶜ : Set X)) (Y := X) (singularSubspaceIncl Aᶜ) p
        (compactSupportCap (X := TopCat.of (Aᶜ : Set X)) (relativeOrientationOnInterior (X := X) A hA z) p q h a) := by
  dsimp only
  rw [compactToBoundaryCohomology_on_relative A hA J q b,compactSupportCap_on_relative (relativeOrientationOnInterior (X := X) A hA z) p q h J b]
  exact compactRelativeIntoBoundary_cap A hA z p q h J b

set_option backward.isDefEq.respectTransparency false in
theorem compactToBoundaryCohomology_cap {d : ℕ} (z : (relativeSingularComplex A).homology d) (p q : ℕ) (h : p+q=d)
    (a : compactlySupportedCohomology (TopCat.of (Aᶜ : Set X)) q) :
    relativeCapProduct (X := X) A p q d h z (compactToBoundaryCohomology A hA q a) =
      rationalHomologyMap (X := TopCat.of (Aᶜ : Set X)) (Y := X) (singularSubspaceIncl Aᶜ) p
        (compactSupportCap (X := TopCat.of (Aᶜ : Set X)) (relativeOrientationOnInterior (X := X) A hA z) p q h a) := by
  obtain ⟨K,hK,b,rfl⟩ := compactlySupportedCohomology_relative_surjective (TopCat.of (Aᶜ : Set X)) q a
  exact compactToBoundaryCohomology_cap_on_relative A hA z p q h ⟨K,hK⟩ b

end Novikov
