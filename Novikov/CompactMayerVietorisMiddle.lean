module

public import Novikov.CompactMayerVietorisEndpoints
public import Novikov.ChainProductDual
public import Novikov.DirectedModuleProduct

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex TopologicalSpace
open scoped Classical Simplicial Topology

namespace Novikov

universe u v

def dualRationalChainIso {A B : ChainComplex (ModuleCat.{u} ℚ) ℕ} (e : A ≅ B) : dualRationalChainComplex B ≅ dualRationalChainComplex A where
  hom := dualRationalChainMap e.hom
  inv := dualRationalChainMap e.inv
  hom_inv_id := by rw [←dualRationalChainMap_comp,e.inv_hom_id,dualRationalChainMap_id]
  inv_hom_id := by rw [←dualRationalChainMap_comp,e.hom_inv_id,dualRationalChainMap_id]

variable {X : TopCat.{u}}

def relativeCohomologyQuotientIso (A : Set X) (n : ℕ) :
    (dualRationalChainComplex (singularChainSubmodule A).quotientComplex).homology n ≅ relativeCohomology A n :=
  (homologyFunctor _ _ n).mapIso (dualRationalChainIso (singularChainSubmoduleRelativeIso A)).symm

set_option backward.isDefEq.respectTransparency false in
lemma relativeCohomologyQuotientIso_natural {A B : Set X} (h : A ⊆ B) (n : ℕ) :
    HomologicalComplex.homologyMap (dualRationalChainMap ((singularChainSubmodule A).quotientMap (singularChainSubmodule B) (singularChainSubmodule_mono h))) n ≫
        (relativeCohomologyQuotientIso A n).hom = (relativeCohomologyQuotientIso B n).hom ≫ HomologicalComplex.homologyMap (relativeSetRestriction h) n := by
  have he : (singularChainSubmoduleRelativeIso A).inv ≫ (singularChainSubmodule A).quotientMap (singularChainSubmodule B) (singularChainSubmodule_mono h) =
    relativePairComplexMap (𝟙 X) A B h ≫ (singularChainSubmoduleRelativeIso B).inv := by
    rw [←cancel_mono (singularChainSubmoduleRelativeIso B).hom,Category.assoc,singularRelativeIso_natural h,←Category.assoc,Iso.inv_hom_id,
      Category.id_comp,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  change _ ≫ HomologicalComplex.homologyMap (dualRationalChainMap (singularChainSubmoduleRelativeIso A).inv) n =
    HomologicalComplex.homologyMap (dualRationalChainMap (singularChainSubmoduleRelativeIso B).inv) n ≫ _
  rw [←HomologicalComplex.homologyMap_comp,←HomologicalComplex.homologyMap_comp,←dualRationalChainMap_comp,←dualRationalChainMap_comp,he]

def relativeMayerVietorisMiddleEquiv (A B : Set X) (n : ℕ) :
    ((relativeCohomologyMayerVietorisShortComplex A B).X₂).homology n ≃ₗ[ℚ] relativeCohomology A n × relativeCohomology B n :=
  (dualChainProductHomologyEquiv (singularChainSubmodule A).quotientComplex (singularChainSubmodule B).quotientComplex n).trans
    ((relativeCohomologyQuotientIso A n).toLinearEquiv.prodCongr (relativeCohomologyQuotientIso B n).toLinearEquiv)

set_option backward.isDefEq.respectTransparency false in
lemma relativeMayerVietorisMiddleEquiv_natural {A B A' B' : Set X} (hA : A ⊆ A') (hB : B ⊆ B') (n : ℕ)
    (x : ((relativeCohomologyMayerVietorisShortComplex A' B').X₂).homology n) :
    relativeMayerVietorisMiddleEquiv A B n (HomologicalComplex.homologyMap (relativeMayerVietorisTransition hA hB).τ₂ n x) =
      (HomologicalComplex.homologyMap (relativeSetRestriction hA) n ((relativeMayerVietorisMiddleEquiv A' B' n x).1),
        HomologicalComplex.homologyMap (relativeSetRestriction hB) n ((relativeMayerVietorisMiddleEquiv A' B' n x).2)) := by
  let f := (singularChainSubmodule A).quotientMap (singularChainSubmodule A') (singularChainSubmodule_mono hA)
  let g := (singularChainSubmodule B).quotientMap (singularChainSubmodule B') (singularChainSubmodule_mono hB)
  change ((relativeCohomologyQuotientIso A n).toLinearEquiv.prodCongr (relativeCohomologyQuotientIso B n).toLinearEquiv)
    (dualChainProductHomologyEquiv _ _ n (HomologicalComplex.homologyMap (dualRationalChainMap (chainProductMap f g)) n x)) = _
  rw [dualChainProductHomologyEquiv_natural]
  exact Prod.ext (ConcreteCategory.congr_hom (relativeCohomologyQuotientIso_natural hA n) _)
    (ConcreteCategory.congr_hom (relativeCohomologyQuotientIso_natural hB n) _)

variable {ι : Type v} [Preorder ι]

set_option backward.isDefEq.respectTransparency false in
def compactMV₂Iso (K L : ι → Compacts X) (hK : Monotone K) (hL : Monotone L) (n : ℕ) : compactMV₂ K L hK hL n ≅
    moduleFunctorProduct (compactSupportCohomologyFunctor (X := X) K hK n) (compactSupportCohomologyFunctor (X := X) L hL n) :=
  NatIso.ofComponents (fun i => (relativeMayerVietorisMiddleEquiv ((K i : Set X)ᶜ) ((L i : Set X)ᶜ) n).toModuleIso) (fun {_ _} f => by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact relativeMayerVietorisMiddleEquiv_natural (Set.compl_subset_compl.mpr (hK (leOfHom f))) (Set.compl_subset_compl.mpr (hL (leOfHom f))) n x)

end Novikov
