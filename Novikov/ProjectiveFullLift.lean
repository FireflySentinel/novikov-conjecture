module

public import Novikov.ProjectiveLFunctor
public import Mathlib.Algebra.Homology.HomotopyCategory

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open Novikov.AdditiveAdjoint

namespace Novikov.ProjectiveLFunctor

universe u v w

variable {C : Type u} {D : Type w} [Category.{v} C] [Category.{v} D] [Preadditive C] [Preadditive D]
variable {F : Karoubi C ⥤ Karoubi D} [F.Additive] [F.Full] [F.Faithful]
variable {d : AdditiveAdjoint C} {d' : AdditiveAdjoint D} (H : DualityCompatibility F d d')

def mapProjectivePairingEquiv (X Y : Karoubi C) :
    (d.projectiveDualObj X ⟶ Y) ≃+ (d'.projectiveDualObj (F.obj X) ⟶ F.obj Y) :=
  AddEquiv.ofBijective (mapProjectivePairingHom H X Y) (by
    constructor
    · intro f g h
      apply F.map_injective
      exact (cancel_epi (H.dualIso X).inv).mp h
    · intro b
      refine ⟨F.preimage ((H.dualIso X).hom≫b),?_⟩
      change (H.dualIso X).inv≫F.map (F.preimage ((H.dualIso X).hom≫b))=b
      rw [F.map_preimage,Iso.inv_hom_id_assoc])

def mapGradedPairingEquiv (X : ProjectiveChain (C:=C)) (n : ℤ) :
    GradedPairing d X n ≃+ GradedPairing d' ((projectiveChainMapFunctor F).obj X) n :=
  AddEquiv.ofBijective (mapGradedPairing H X n) (by
    constructor
    · intro p q h
      funext t
      exact (mapProjectivePairingEquiv H (X.X t.val.1) (X.X t.val.2)).injective (congrFun h t)
    · intro p
      refine ⟨fun t => (mapProjectivePairingEquiv H (X.X t.val.1) (X.X t.val.2)).symm (p t),?_⟩
      funext t
      exact (mapProjectivePairingEquiv H (X.X t.val.1) (X.X t.val.2)).apply_symm_apply (p t))

def pullGradedPairing (X : ProjectiveChain (C:=C)) (n : ℤ)
    (p : GradedPairing d' ((projectiveChainMapFunctor F).obj X) n) : GradedPairing d X n :=
  (mapGradedPairingEquiv H X n).symm p

theorem map_pullGradedPairing (X : ProjectiveChain (C:=C)) (n : ℤ)
    (p : GradedPairing d' ((projectiveChainMapFunctor F).obj X) n) :
    mapGradedPairing H X n (pullGradedPairing H X n p)=p :=
  (mapGradedPairingEquiv H X n).apply_symm_apply p

set_option backward.isDefEq.respectTransparency false in
def pullSymmetricStructure {n : ℤ} {X : ProjectiveChain (C:=C)}
    (p : SymmetricStructure d' ((projectiveChainMapFunctor F).obj X) n) : SymmetricStructure d X n where
  leading := pullGradedPairing H X n p.leading
  higher k := pullGradedPairing H X (n+(k+1:ℕ)) (p.higher k)
  leadingCycle := by
    apply (mapGradedPairingEquiv H X (n-1)).injective
    change mapGradedPairing H X (n-1) (pairingBoundary d X n (pullGradedPairing H X n p.leading)) =
      mapGradedPairing H X (n-1) 0
    rw [mapGradedPairing_boundary,map_pullGradedPairing,p.leadingCycle,map_zero]
  firstBoundary t := by
    let M := mapProjectivePairingEquiv H (X.X t.val.1) (X.X t.val.2)
    apply M.injective
    let l := pullGradedPairing H X n p.leading
    let q := pullGradedPairing H X (n+1) (p.higher 0)
    change (mapProjectivePairingHom H _ _) (pairingBoundary d X (n+1) q ⟨t.val,by have ht := t.property; omega⟩) =
      (mapProjectivePairingHom H _ _) (l t-gradedTranspose d X n l t)
    rw [map_sub]
    change mapGradedPairing H X (n+1-1) (pairingBoundary d X (n+1) q) ⟨t.val,by have ht := t.property; omega⟩ =
      mapGradedPairing H X n l t-mapGradedPairing H X n (gradedTranspose d X n l) t
    rw [mapGradedPairing_boundary,mapGradedPairing_transpose]
    dsimp [q,l]
    rw [map_pullGradedPairing,map_pullGradedPairing]
    exact p.firstBoundary t
  higherBoundary k t := by
    let M := mapProjectivePairingEquiv H (X.X t.val.1) (X.X t.val.2)
    apply M.injective
    let l := pullGradedPairing H X (n+(k+1:ℕ)) (p.higher k)
    let q := pullGradedPairing H X (n+(k+2:ℕ)) (p.higher (k+1))
    change (mapProjectivePairingHom H _ _) (pairingBoundary d X (n+(k+2:ℕ)) q ⟨t.val,by have ht := t.property; omega⟩) =
      (mapProjectivePairingHom H _ _) (l t+orientationSign ((k+2:ℕ):ℤ) • gradedTranspose d X (n+(k+1:ℕ)) l t)
    rw [map_add,map_zsmul]
    change mapGradedPairing H X (n+(k+2:ℕ)-1) (pairingBoundary d X (n+(k+2:ℕ)) q) ⟨t.val,by have ht := t.property; omega⟩ =
      mapGradedPairing H X (n+(k+1:ℕ)) l t+orientationSign ((k+2:ℕ):ℤ) •
        mapGradedPairing H X (n+(k+1:ℕ)) (gradedTranspose d X (n+(k+1:ℕ)) l) t
    rw [mapGradedPairing_boundary,mapGradedPairing_transpose]
    dsimp [q,l]
    rw [map_pullGradedPairing,map_pullGradedPairing]
    exact p.higherBoundary k t

theorem map_pullSymmetricStructure {n : ℤ} {X : ProjectiveChain (C:=C)}
    (p : SymmetricStructure d' ((projectiveChainMapFunctor F).obj X) n) :
    mapSymmetricStructure H (pullSymmetricStructure H p)=p := by
  apply symmetricStructure_eq
  · exact map_pullGradedPairing H X n p.leading
  · funext j
    exact map_pullGradedPairing H X _ (p.higher j)

set_option backward.isDefEq.respectTransparency false in
theorem mappedPullChainMap {n : ℤ} {X : ProjectiveChain (C:=C)}
    (p : SymmetricStructure d' ((projectiveChainMapFunctor F).obj X) n) :
    (projectiveChainMapFunctor F).map ((pullSymmetricStructure H p).chainMap d) =
      (projectiveDualChainIso H n X).hom≫p.chainMap d' := by
  apply HomologicalComplex.Hom.ext
  funext i
  let t : GradingIndex n := ⟨(n-i,i),by omega⟩
  have h := congrFun (map_pullGradedPairing H X n p.leading) t
  change (H.dualIso (X.X (n-i))).inv≫F.map (pullGradedPairing H X n p.leading t)=p.leading t at h
  change F.map (pullGradedPairing H X n p.leading t)=(H.dualIso (X.X (n-i))).hom≫p.leading t
  rw [← h,Iso.hom_inv_id_assoc]

omit [F.Full] in
theorem bounded_of_mapped_bounded {X : ProjectiveChain (C:=C)}
    (h : boundedProjectiveChain ((projectiveChainMapFunctor F).obj X)) : boundedProjectiveChain X := by
  obtain ⟨a,b,h⟩ := h
  refine ⟨a,b,fun i hi => ?_⟩
  apply (IsZero.iff_id_eq_zero _).mpr
  apply F.map_injective
  rw [F.map_id,F.map_zero]
  exact (IsZero.iff_id_eq_zero _).mp (h i hi)

set_option backward.isDefEq.respectTransparency false in
def liftPoincareComplex {n : ℤ} {X : ProjectiveChain (C:=C)}
    (p : SymmetricStructure d' ((projectiveChainMapFunctor F).obj X) n)
    (e : HomotopyEquiv (projectiveDualChain d' n ((projectiveChainMapFunctor F).obj X))
      ((projectiveChainMapFunctor F).obj X))
    (he : e.hom=p.chainMap d') (h : boundedProjectiveChain ((projectiveChainMapFunctor F).obj X)) :
    SymmetricPoincareComplex d n := by
  let M := projectiveChainMapFunctor F
  letI : M.Full := inferInstanceAs ((F.mapHomologicalComplex (ComplexShape.down ℤ)).Full)
  let s := pullSymmetricStructure H p
  let E := (HomotopyEquiv.ofIso (projectiveDualChainIso H n X)).trans e
  have hE : E.hom=M.map (s.chainMap d) := by
    change (projectiveDualChainIso H n X).hom≫e.hom=M.map (s.chainMap d)
    rw [he]
    exact (mappedPullChainMap H p).symm
  let u := M.preimage E.inv
  exact {
    chain := X
    bounded := bounded_of_mapped_bounded h
    structureData := s
    homotopyInverse := u
    formInv := by
      apply F.preimageHomotopy
      change Homotopy (M.map (s.chainMap d≫u)) (M.map (𝟙 _))
      rw [M.map_comp,M.map_id,← hE,M.map_preimage]
      exact E.homotopyHomInvId
    invForm := by
      apply F.preimageHomotopy
      change Homotopy (M.map (u≫s.chainMap d)) (M.map (𝟙 _))
      rw [M.map_comp,M.map_id,← hE,M.map_preimage]
      exact E.homotopyInvHomId }

theorem mappedLiftPoincareComplex_structure {n : ℤ} {X : ProjectiveChain (C:=C)}
    (p : SymmetricStructure d' ((projectiveChainMapFunctor F).obj X) n)
    (e : HomotopyEquiv (projectiveDualChain d' n ((projectiveChainMapFunctor F).obj X))
      ((projectiveChainMapFunctor F).obj X))
    (he : e.hom=p.chainMap d') (h : boundedProjectiveChain ((projectiveChainMapFunctor F).obj X)) :
    (mapSymmetricPoincareComplex H (liftPoincareComplex H p e he h)).structureData=p :=
  map_pullSymmetricStructure H p

end Novikov.ProjectiveLFunctor
