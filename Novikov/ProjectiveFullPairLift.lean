module

public import Novikov.ProjectiveFullLift
public import Novikov.SurgeryRelative

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open Novikov.AdditiveAdjoint

namespace Novikov.ProjectiveLFunctor

universe u v w

variable {C : Type u} {D : Type w} [Category.{v} C] [Category.{v} D] [Preadditive C] [Preadditive D]
variable [HasFiniteBiproducts C] [HasFiniteBiproducts D]
variable {F : Karoubi C ⥤ Karoubi D} [F.Additive] [F.Full] [F.Faithful]
variable {d : AdditiveAdjoint C} {d' : AdditiveAdjoint D} (H : DualityCompatibility F d d')

set_option backward.isDefEq.respectTransparency false in
def pullRelativeSymmetricStructure {n : ℤ} {X Y : ProjectiveChain (C:=C)} {f : X ⟶ Y}
    (p : RelativeSymmetricStructure d' ((projectiveChainMapFunctor F).map f) n) : RelativeSymmetricStructure d f n where
  boundaryStructure := pullSymmetricStructure H p.boundaryStructure
  leading := pullGradedPairing H Y n p.leading
  higher k := pullGradedPairing H Y (n+(k+1:ℕ)) (p.higher k)
  leadingBoundary := by
    apply (mapGradedPairingEquiv H Y (n-1)).injective
    change mapGradedPairing H Y (n-1) (pairingBoundary d Y n (pullGradedPairing H Y n p.leading)) =
      mapGradedPairing H Y (n-1) (pushPairing d f (n-1) (pullGradedPairing H X (n-1) p.boundaryStructure.leading))
    rw [mapGradedPairing_boundary,mapGradedPairing_push,map_pullGradedPairing,map_pullGradedPairing]
    exact p.leadingBoundary
  firstBoundary t := by
    let M := mapProjectivePairingEquiv H (Y.X t.val.1) (Y.X t.val.2)
    apply M.injective
    let l := pullGradedPairing H Y n p.leading
    let q := pullGradedPairing H Y (n+1) (p.higher 0)
    let b := pullGradedPairing H X (n-1+1) (p.boundaryStructure.higher 0)
    change (mapProjectivePairingHom H _ _) (pairingBoundary d Y (n+1) q ⟨t.val,by have ht:=t.property; omega⟩) =
      (mapProjectivePairingHom H _ _) (pushPairing d f (n-1+1) b ⟨t.val,by have ht:=t.property; omega⟩ +
        -(l t-gradedTranspose d Y n l t))
    rw [map_add,map_neg,map_sub]
    change mapGradedPairing H Y (n+1-1) (pairingBoundary d Y (n+1) q) ⟨t.val,by have ht:=t.property; omega⟩ =
      mapGradedPairing H Y (n-1+1) (pushPairing d f (n-1+1) b) ⟨t.val,by have ht:=t.property; omega⟩ +
      -(mapGradedPairing H Y n l t-mapGradedPairing H Y n (gradedTranspose d Y n l) t)
    rw [mapGradedPairing_boundary,mapGradedPairing_push,mapGradedPairing_transpose]
    dsimp [q,l,b]
    rw [map_pullGradedPairing,map_pullGradedPairing,map_pullGradedPairing]
    exact p.firstBoundary t
  higherBoundary k t := by
    let M := mapProjectivePairingEquiv H (Y.X t.val.1) (Y.X t.val.2)
    apply M.injective
    let l := pullGradedPairing H Y (n+(k+1:ℕ)) (p.higher k)
    let q := pullGradedPairing H Y (n+(k+2:ℕ)) (p.higher (k+1))
    let b := pullGradedPairing H X (n-1+(k+2:ℕ)) (p.boundaryStructure.higher (k+1))
    change (mapProjectivePairingHom H _ _) (pairingBoundary d Y (n+(k+2:ℕ)) q ⟨t.val,by have ht:=t.property; omega⟩) =
      (mapProjectivePairingHom H _ _) (pushPairing d f (n-1+(k+2:ℕ)) b ⟨t.val,by have ht:=t.property; omega⟩ +
        -(l t+orientationSign ((k+2:ℕ):ℤ) • gradedTranspose d Y (n+(k+1:ℕ)) l t))
    rw [map_add,map_neg,map_add,map_zsmul]
    change mapGradedPairing H Y (n+(k+2:ℕ)-1) (pairingBoundary d Y (n+(k+2:ℕ)) q) ⟨t.val,by have ht:=t.property; omega⟩ =
      mapGradedPairing H Y (n-1+(k+2:ℕ)) (pushPairing d f (n-1+(k+2:ℕ)) b) ⟨t.val,by have ht:=t.property; omega⟩ +
      -(mapGradedPairing H Y (n+(k+1:ℕ)) l t+orientationSign ((k+2:ℕ):ℤ) •
        mapGradedPairing H Y (n+(k+1:ℕ)) (gradedTranspose d Y (n+(k+1:ℕ)) l) t)
    rw [mapGradedPairing_boundary,mapGradedPairing_push,mapGradedPairing_transpose]
    dsimp [q,l,b]
    rw [map_pullGradedPairing,map_pullGradedPairing,map_pullGradedPairing]
    exact p.higherBoundary k t

omit [HasFiniteBiproducts C] in
theorem relativeSymmetricStructure_eq {X Y : ProjectiveChain (C:=C)} {f : X ⟶ Y} {n : ℤ}
    {p q : RelativeSymmetricStructure d f n} (hb : p.boundaryStructure=q.boundaryStructure)
    (hl : p.leading=q.leading) (hh : p.higher=q.higher) : p=q := by
  cases p
  cases q
  dsimp at hb hl hh
  subst_vars
  rfl

omit [HasFiniteBiproducts C] [HasFiniteBiproducts D] in
theorem map_pullRelativeSymmetricStructure {n : ℤ} {X Y : ProjectiveChain (C:=C)} {f : X ⟶ Y}
    (p : RelativeSymmetricStructure d' ((projectiveChainMapFunctor F).map f) n) :
    mapRelativeSymmetricStructure H (pullRelativeSymmetricStructure H p)=p := by
  apply relativeSymmetricStructure_eq
  · exact map_pullSymmetricStructure H p.boundaryStructure
  · exact map_pullGradedPairing H Y n p.leading
  · funext j
    exact map_pullGradedPairing H Y _ (p.higher j)

set_option backward.isDefEq.respectTransparency false in
theorem mappedPullRelativeChainMap {n : ℤ} {X Y : ProjectiveChain (C:=C)} {f : X ⟶ Y}
    (p : RelativeSymmetricStructure d' ((projectiveChainMapFunctor F).map f) n) :
    (projectiveChainMapFunctor F).map (relativeStructureChainMap d (pullRelativeSymmetricStructure H p)) =
      (projectiveDualChainIso H n Y).hom≫relativeStructureChainMap d' p≫(projectiveConeMapIso F f).inv := by
  apply (cancel_mono (projectiveConeMapIso F f).hom).mp
  rw [Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  apply (cancel_epi (projectiveDualChainIso H n Y).inv).mp
  simp only [Iso.inv_hom_id_assoc]
  apply HomologicalComplex.Hom.ext
  funext i
  change (H.dualIso (Y.X (n-i))).inv≫F.map ((pullRelativeSymmetricStructure H p).relativeComponent d i)≫
    (projectiveConeMapIso F f).hom.f i=p.relativeComponent d' i
  rw [mapRelativeComponent,map_pullRelativeSymmetricStructure]

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

set_option backward.isDefEq.respectTransparency false in
def liftPoincarePair {n : ℤ} {X Y : ProjectiveChain (C:=C)} {f : X ⟶ Y}
    (p : RelativeSymmetricStructure d' ((projectiveChainMapFunctor F).map f) n)
    (B : HomotopyEquiv (projectiveDualChain d' (n-1) ((projectiveChainMapFunctor F).obj X)) ((projectiveChainMapFunctor F).obj X))
    (hB : B.hom=p.boundaryStructure.chainMap d')
    (E : HomotopyEquiv (projectiveDualChain d' n ((projectiveChainMapFunctor F).obj Y))
      (HomologicalComplex.homotopyCofiber ((projectiveChainMapFunctor F).map f)))
    (hE : E.hom=relativeStructureChainMap d' p)
    (hX : boundedProjectiveChain ((projectiveChainMapFunctor F).obj X))
    (hY : boundedProjectiveChain ((projectiveChainMapFunctor F).obj Y)) : SymmetricPoincarePair d n := by
  let M := projectiveChainMapFunctor F
  letI : M.Full := inferInstanceAs ((F.mapHomologicalComplex (ComplexShape.down ℤ)).Full)
  let q := liftPoincareComplex H p.boundaryStructure B hB hX
  let s := pullRelativeSymmetricStructure H p
  let e := ((HomotopyEquiv.ofIso (projectiveDualChainIso H n Y)).trans E).trans
    (HomotopyEquiv.ofIso (projectiveConeMapIso F f).symm)
  have he : e.hom=M.map (relativeStructureChainMap d s) := by
    change ((projectiveDualChainIso H n Y).hom≫E.hom)≫(projectiveConeMapIso F f).inv=M.map (relativeStructureChainMap d s)
    rw [hE,Category.assoc,mappedPullRelativeChainMap]
  let u := M.preimage e.inv
  exact {
    boundaryChain := X
    chain := Y
    boundaryBounded := q.bounded
    bounded := bounded_of_mapped_bounded hY
    inclusion := f
    relativeStructure := s
    boundaryInverse := q.homotopyInverse
    boundaryFormInv := q.formInv
    boundaryInvForm := q.invForm
    relativeForm := relativeStructureChainMap d s
    relativeFormula _ := rfl
    relativeInverse := u
    relativeFormInv := by
      apply F.preimageHomotopy
      change Homotopy (M.map (relativeStructureChainMap d s≫u)) (M.map (𝟙 _))
      rw [M.map_comp,M.map_id,← he,M.map_preimage]
      exact e.homotopyHomInvId
    relativeInvForm := by
      apply F.preimageHomotopy
      change Homotopy (M.map (u≫relativeStructureChainMap d s)) (M.map (𝟙 _))
      rw [M.map_comp,M.map_id,← he,M.map_preimage]
      exact e.homotopyInvHomId }

end Novikov.ProjectiveLFunctor
