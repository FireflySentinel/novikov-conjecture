module

public import Novikov.CompactCoverSupports
public import Novikov.CompactMayerVietorisEndpoints

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex TopologicalSpace
open scoped Classical Simplicial Topology

namespace Novikov

universe u v

variable {X : TopCat.{u}} [T2Space X]

set_option backward.isDefEq.respectTransparency false in
def openCompactCohomologyFunctorIso {ι : Type v} [Preorder ι] (U : Set X) (hU : IsOpen U) (K : ι → Compacts U) (hK : Monotone K) (n : ℕ) :
    compactSupportCohomologyFunctor (X := X) (ambientCompact U ∘ K) (fun _ _ h => ambientCompact_mono U (hK h)) n ≅
      compactSupportCohomologyFunctor (X := TopCat.of U) K hK n :=
  NatIso.ofComponents (fun i => openCompactCohomologyIso U hU (K i) n) (fun {_ _} f => openCompactCohomologyIso_natural U hU (hK (leOfHom f)) n)

def compactSupportCohomologyFunctorLimitCongr {ι : Type v} [Preorder ι] {K L : ι → Compacts X} (e : K = L) (hK : Monotone K) (hL : Monotone L) (n : ℕ) :
    moduleFunctorDirectLimit (compactSupportCohomologyFunctor (X := X) K hK n) ≃ₗ[ℚ]
      moduleFunctorDirectLimit (compactSupportCohomologyFunctor (X := X) L hL n) := by
  subst L
  exact LinearEquiv.refl _ _

set_option backward.isDefEq.respectTransparency false in
omit [T2Space X] in
lemma compactSupportCohomologyFunctorLimitCongr_of {ι : Type v} [Preorder ι] {K L : ι → Compacts X} (e : K = L)
    (hK : Monotone K) (hL : Monotone L) (n : ℕ) (i : ι) (a : relativeCohomology ((K i : Set X)ᶜ) n) :
    compactSupportCohomologyFunctorLimitCongr e hK hL n (moduleFunctorDirectLimitOf (compactSupportCohomologyFunctor K hK n) i a) =
      moduleFunctorDirectLimitOf (compactSupportCohomologyFunctor L hL n) i
        ((eqToIso (congrArg (fun J : Compacts X => relativeCohomology ((J : Set X)ᶜ) n) (congrFun e i))).hom a) := by
  subst L
  simp [compactSupportCohomologyFunctorLimitCongr]

abbrev coverCompacts (U V : Set X) := Compacts U × Compacts V

def coverAmbientLeft (U V : Set X) (i : coverCompacts U V) : Compacts X := ambientCompact U i.1

def coverAmbientRight (U V : Set X) (i : coverCompacts U V) : Compacts X := ambientCompact V i.2

omit [T2Space X] in
theorem coverAmbientLeft_mono (U V : Set X) : Monotone (coverAmbientLeft U V) := fun _ _ h => ambientCompact_mono U h.1

omit [T2Space X] in
theorem coverAmbientRight_mono (U V : Set X) : Monotone (coverAmbientRight U V) := fun _ _ h => ambientCompact_mono V h.2

lemma coverAmbientMeet_eq (U V : Set X) :
    (fun i : coverCompacts U V => coverAmbientLeft U V i ⊓ coverAmbientRight U V i) =
      ambientCompact (U∩V : Set X) ∘ (fun i => intersectCompactSupports U V i.1 i.2) := by
  funext i
  exact (ambientCompact_subspaceCompact _ _ _).symm

set_option backward.isDefEq.respectTransparency false in
def compactCoverMV₁Equiv (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (n : ℕ) :
    moduleFunctorDirectLimit (compactMV₁ (coverAmbientLeft U V) (coverAmbientRight U V) (coverAmbientLeft_mono U V) (coverAmbientRight_mono U V) n) ≃ₗ[ℚ]
      compactlySupportedCohomology (TopCat.of (U∩V : Set X)) n := by
  let K : coverCompacts U V → Compacts (U∩V : Set X) := fun i => intersectCompactSupports U V i.1 i.2
  have hK : Monotone K := intersectCompactSupports_mono U V
  have he : ambientCompact (U∩V : Set X) ∘ K = fun i => coverAmbientLeft U V i ⊓ coverAmbientRight U V i := (coverAmbientMeet_eq U V).symm
  let e₀ := moduleFunctorDirectLimitEquiv (compactMV₁Iso (coverAmbientLeft U V) (coverAmbientRight U V) (coverAmbientLeft_mono U V) (coverAmbientRight_mono U V) n)
  let e₁ := moduleFunctorDirectLimitEquiv (openCompactCohomologyFunctorIso (U∩V : Set X) (hU.inter hV) K hK n)
  let e₂ := compactSupportCofinalEquiv (X := TopCat.of (U∩V : Set X)) K hK (intersectCompactSupports_cofinal U V) n
  refine e₀.symm.trans (?_ ≪≫ₗ e₂)
  exact (compactSupportCohomologyFunctorLimitCongr he.symm
    (fun _ _ h => inf_le_inf (coverAmbientLeft_mono U V h) (coverAmbientRight_mono U V h)) (fun _ _ h => ambientCompact_mono _ (hK h)) n).trans e₁

set_option backward.isDefEq.respectTransparency false in
theorem compactCoverMV₁Equiv_of (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (n : ℕ) (i : coverCompacts U V)
    (a : relativeCohomology (((coverAmbientLeft U V i ⊓ coverAmbientRight U V i : Compacts X) : Set X)ᶜ) n) :
    let W := U∩V
    let K := intersectCompactSupports U V i.1 i.2
    let e := eqToIso (congrArg (fun J : Compacts X => relativeCohomology ((J : Set X)ᶜ) n) (congrFun (coverAmbientMeet_eq U V) i))
    compactCoverMV₁Equiv U V hU hV n (moduleFunctorDirectLimitOf
      (compactMV₁ (coverAmbientLeft U V) (coverAmbientRight U V) (coverAmbientLeft_mono U V) (coverAmbientRight_mono U V) n) i
      (HomologicalComplex.homologyMap (compactMV₁Comparison (coverAmbientLeft U V) (coverAmbientRight U V) i) n a)) =
      compactRelativeCohomologyMap (X := TopCat.of W) (K : Set W) K.isCompact n ((openCompactCohomologyIso W (hU.inter hV) K n).hom (e.hom a)) := by
  let W := U∩V
  let K := coverAmbientLeft U V
  let L := coverAmbientRight U V
  let T : coverCompacts U V → Compacts W := fun i => intersectCompactSupports U V i.1 i.2
  have hT : Monotone T := intersectCompactSupports_mono U V
  let e₀ := compactMV₁Iso K L (coverAmbientLeft_mono U V) (coverAmbientRight_mono U V) n
  let M : coverCompacts U V → Compacts X := fun i => K i ⊓ L i
  have hM : Monotone M := fun _ _ h => inf_le_inf (coverAmbientLeft_mono U V h) (coverAmbientRight_mono U V h)
  let N : coverCompacts U V → Compacts X := ambientCompact W ∘ T
  have hN : Monotone N := fun _ _ h => ambientCompact_mono W (hT h)
  let j := moduleFunctorDirectLimitOf (compactSupportCohomologyFunctor (X := X) M hM n) i a
  have hj := moduleFunctorDirectLimitEquiv_of e₀ i a
  change moduleFunctorDirectLimitEquiv e₀ j = moduleFunctorDirectLimitOf (compactMV₁ K L (coverAmbientLeft_mono U V) (coverAmbientRight_mono U V) n) i
    (HomologicalComplex.homologyMap (compactMV₁Comparison K L i) n a) at hj
  rw [←hj]
  let E := compactSupportCohomologyFunctorLimitCongr (coverAmbientMeet_eq U V) hM hN n
  let E' := moduleFunctorDirectLimitEquiv (openCompactCohomologyFunctorIso W (hU.inter hV) T hT n)
  let E'' := compactSupportCofinalEquiv (X := TopCat.of W) T hT (intersectCompactSupports_cofinal U V) n
  change E'' (E' (E ((moduleFunctorDirectLimitEquiv e₀).symm (moduleFunctorDirectLimitEquiv e₀ j)))) = _
  rw [LinearEquiv.symm_apply_apply]
  have he := compactSupportCohomologyFunctorLimitCongr_of (coverAmbientMeet_eq U V) hM hN n i a
  change E j = _ at he
  rw [he]
  have he' := moduleFunctorDirectLimitEquiv_of (openCompactCohomologyFunctorIso W (hU.inter hV) T hT n) i
    ((eqToIso (congrArg (fun J : Compacts X => relativeCohomology ((J : Set X)ᶜ) n) (congrFun (coverAmbientMeet_eq U V) i))).hom a)
  change E' _ = _ at he'
  rw [he']
  apply compactSupportCofinalMap_of

set_option backward.isDefEq.respectTransparency false in
def compactCoverMV₃Equiv (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcov : U∪V = Set.univ) (n : ℕ) :
    moduleFunctorDirectLimit (compactMV₃ (coverAmbientLeft U V) (coverAmbientRight U V) (coverAmbientLeft_mono U V) (coverAmbientRight_mono U V) n) ≃ₗ[ℚ]
      compactlySupportedCohomology X n :=
  (moduleFunctorDirectLimitEquiv (compactMV₃Iso (coverAmbientLeft U V) (coverAmbientRight U V) (coverAmbientLeft_mono U V) (coverAmbientRight_mono U V) n)).symm.trans
    (compactSupportCofinalEquiv (fun i : coverCompacts U V => coverAmbientLeft U V i ⊔ coverAmbientRight U V i)
      (fun _ _ h => sup_le_sup (coverAmbientLeft_mono U V h) (coverAmbientRight_mono U V h)) (unionCompactSupports_cofinal U V hU hV hcov) n)

set_option backward.isDefEq.respectTransparency false in
theorem compactCoverMV₃Equiv_of (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcov : U∪V = Set.univ) (n : ℕ)
    (i : coverCompacts U V) (a : relativeCohomology (((coverAmbientLeft U V i ⊔ coverAmbientRight U V i : Compacts X) : Set X)ᶜ) n) :
    compactCoverMV₃Equiv U V hU hV hcov n (moduleFunctorDirectLimitOf
      (compactMV₃ (coverAmbientLeft U V) (coverAmbientRight U V) (coverAmbientLeft_mono U V) (coverAmbientRight_mono U V) n) i
      (HomologicalComplex.homologyMap (compactMV₃Comparison (coverAmbientLeft U V) (coverAmbientRight U V) i) n a)) =
      compactRelativeCohomologyMap (X := X) ((coverAmbientLeft U V i ⊔ coverAmbientRight U V i : Compacts X) : Set X)
        (coverAmbientLeft U V i ⊔ coverAmbientRight U V i).isCompact n a := by
  let K := coverAmbientLeft U V
  let L := coverAmbientRight U V
  let e := compactMV₃Iso K L (coverAmbientLeft_mono U V) (coverAmbientRight_mono U V) n
  let T : coverCompacts U V → Compacts X := fun i => K i ⊔ L i
  have hT : Monotone T := fun _ _ h => sup_le_sup (coverAmbientLeft_mono U V h) (coverAmbientRight_mono U V h)
  let j := moduleFunctorDirectLimitOf (compactSupportCohomologyFunctor (X := X) T hT n) i a
  have hj := moduleFunctorDirectLimitEquiv_of e i a
  change moduleFunctorDirectLimitEquiv e j = moduleFunctorDirectLimitOf (compactMV₃ K L (coverAmbientLeft_mono U V) (coverAmbientRight_mono U V) n) i
    (HomologicalComplex.homologyMap (compactMV₃Comparison K L i) n a) at hj
  rw [←hj]
  change compactSupportCofinalEquiv T hT (unionCompactSupports_cofinal U V hU hV hcov) n ((moduleFunctorDirectLimitEquiv e).symm (moduleFunctorDirectLimitEquiv e j)) = _
  rw [LinearEquiv.symm_apply_apply]
  exact compactSupportCofinalMap_of T hT n i a

end Novikov
