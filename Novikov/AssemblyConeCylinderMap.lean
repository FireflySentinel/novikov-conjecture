module

public import Novikov.AssemblyConeCylinderUnion
public import Novikov.InducedSpectrum
import all Novikov.ProjectiveEdgeFromPair

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open Opposite HomologicalComplex
open scoped Classical Simplicial ZeroObject

namespace Novikov.ConeLag

open AdditiveAdjoint ConePair

universe u v

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

section Along

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  [HasZeroObject (Karoubi C)] (e : AdditiveAdjoint C)
  (H : ProjectiveHomUniqueHalf (C:=C)) {P Q : Karoubi C}
  (B : BinaryBicone P Q) (hB : B.fst ≫ B.inl+B.snd ≫ B.inr=𝟙 B.pt)
  (J : projectiveDualObj e P ≅ P) (J' : projectiveDualObj e Q ≅ Q)
  (hJ : pairingTranspose e J.hom=J.hom) (hJ' : pairingTranspose e J'.hom=J'.hom)
  (Z : SymmetricPoincareComplex e 0) (hZ : ∀ i, IsZero (Z.chain.X i))
  (U : P ≅ Q) (hU : projectiveAdjoint e U.hom ≫ J.hom ≫ U.hom=J'.hom)
  (W : SymmetricPoincareComplex e 0) (κ : W.chain ≅ zeroDegreeChain B.pt)
  (hκ : pushSymmetricStructure e κ.hom W.structureData=(lagVertex e H B hB J J' hJ hJ').structureData)

def alongStructure : RelativeSymmetricStructure e (κ.hom ≫ lagInclusion B U) 1 := by
  let s := lagStructure e H B hB J J' U hJ hJ' hU
  have hpush (m : ℤ) (a : GradedPairing e W.chain m) :
      pushPairing e (κ.hom ≫ lagInclusion B U) m a=
        pushPairing e (lagInclusion B U) m (pushPairing e κ.hom m a) := pushPairing_comp e _ _ _ _
  have lead : pushPairing e κ.hom 0 W.structureData.leading=s.boundaryStructure.leading :=
    congrArg SymmetricStructure.leading hκ
  have high (j : ℕ) : pushPairing e κ.hom _ (W.structureData.higher j)=s.boundaryStructure.higher j :=
    congrFun (congrArg SymmetricStructure.higher hκ) j
  exact {
    boundaryStructure := W.structureData
    leading := s.leading
    higher := s.higher
    leadingBoundary := s.leadingBoundary.trans ((congrArg (pushPairing e (lagInclusion B U) 0) lead).symm.trans
      (hpush _ _).symm)
    firstBoundary := fun q => (s.firstBoundary q).trans
      (congrArg (· + -(s.leading q - gradedTranspose e (formationChain (lagI B U)) 1 s.leading q))
        (by
          rw [← high 0]
          exact (congrFun (hpush _ (W.structureData.higher 0)) _).symm))
    higherBoundary := fun j q => (s.higherBoundary j q).trans
      (congrArg (· + -(s.higher j q + orientationSign ((j+2 : ℕ) : ℤ) •
        gradedTranspose e (formationChain (lagI B U)) (1+(j+1 : ℕ)) (s.higher j) q))
        (by
          rw [← high (j+1)]
          exact (congrFun (hpush _ (W.structureData.higher (j+1))) _).symm)) }

def cylinderDataAlong : EdgePairData e (k:=0) W Z := by
  let inc := κ.hom ≫ lagInclusion B U
  let α : Arrow.mk (lagInclusion B U) ≅ Arrow.mk inc :=
    Arrow.isoMk κ.symm (Iso.refl _) (by
      change κ.inv ≫ κ.hom ≫ lagInclusion B U=lagInclusion B U ≫ 𝟙 _
      rw [κ.inv_hom_id_assoc,Category.comp_id])
  have hc : ∀ j : ℤ, ∃ i, (ComplexShape.down ℤ).Rel i j := fun j => ⟨j+1,rfl⟩
  let E := lagEquivalence e H B hB J J' U hJ hJ' hU
  let E' := E.trans (HomotopyEquiv.ofIso (homotopyCofiber.mapArrowIso (lagInclusion B U) inc hc α))
  refine EdgePairData.ofNullPair e (k:=0) W Z hZ (formationChain (lagI B U))
    ⟨0,1,fun i hi => formationChain_isZero _ (by omega) (by omega)⟩ inc (fun i => ?_)
    (alongStructure e H B hB J J' hJ hJ' U hU W κ hκ) rfl E' (fun i => ?_)
  · obtain ⟨⟨r,hr⟩⟩ := lagInclusion_split B U i
    refine IsSplitMono.mk' ⟨r ≫ κ.inv.f i,?_⟩
    change (κ.hom.f i ≫ (lagInclusion B U).f i) ≫ r ≫ κ.inv.f i=𝟙 _
    rw [Category.assoc,← Category.assoc ((lagInclusion B U).f i),hr,Category.id_comp]
    exact congrArg (fun t => t.f i) κ.hom_inv_id
  · have hn : (ComplexShape.down ℤ).Rel i (i-1) := by change i-1+1=i; omega
    have h₁ : homotopyCofiber.inlX (lagInclusion B U) (i-1) i hn ≫
        (homotopyCofiber.mapArrowHom (lagInclusion B U) inc hc α.hom).f i=
        κ.inv.f (i-1) ≫ homotopyCofiber.inlX inc (i-1) i hn := by
      rw [homotopyCofiber.mapArrowHom,homotopyCofiber.inlX_desc_f]
      simp [α,Homotopy.trans,Homotopy.compLeft,Homotopy.ofEq,
        homotopyCofiber.inrCompHomotopy_hom _ _ _ _ hn]
    have h₂ : homotopyCofiber.inrX (lagInclusion B U) i ≫
        (homotopyCofiber.mapArrowHom (lagInclusion B U) inc hc α.hom).f i=homotopyCofiber.inrX inc i := by
      rw [homotopyCofiber.mapArrowHom,homotopyCofiber.inrX_desc_f]
      change 𝟙 ((formationChain (lagI B U)).X i) ≫ homotopyCofiber.inrX inc i=_
      rw [Category.id_comp]
    change E.hom.f i ≫ (homotopyCofiber.mapArrowHom (lagInclusion B U) inc hc α.hom).f i=
      (alongStructure e H B hB J J' hJ hJ' U hU W κ hκ).relativeComponent e i
    change (lagStructure e H B hB J J' U hJ hJ' hU).relativeComponent e i ≫ _=_
    have key (m : ℤ) (h : m+(i-1)=1-0-1) :
        (projectiveAdjoint e ((lagInclusion B U).f m) ≫
          (lagStructure e H B hB J J' U hJ hJ' hU).boundaryStructure.leading ⟨(m,i-1),h⟩) ≫ κ.inv.f (i-1)=
        projectiveAdjoint e (inc.f m) ≫ W.structureData.leading ⟨(m,i-1),h⟩ := by
      have l := congrFun (congrArg SymmetricStructure.leading hκ) ⟨(m,i-1),h⟩
      change projectiveAdjoint e (κ.hom.f m) ≫ W.structureData.leading ⟨(m,i-1),h⟩ ≫ κ.hom.f (i-1)=
        (lagStructure e H B hB J J' U hJ hJ' hU).boundaryStructure.leading ⟨(m,i-1),h⟩ at l
      have c : κ.hom.f (i-1) ≫ κ.inv.f (i-1)=𝟙 _ := congrArg (fun t => t.f (i-1)) κ.hom_inv_id
      have a : projectiveAdjoint e (inc.f m)=
          projectiveAdjoint e ((lagInclusion B U).f m) ≫ projectiveAdjoint e (κ.hom.f m) :=
        projectiveAdjoint_comp e _ _
      rw [← l,a]
      simp only [Category.assoc,c,Category.comp_id]
    unfold RelativeSymmetricStructure.relativeComponent
    exact (componentComp _ _ _ _ _ _ _ _ _ _ h₁ h₂).trans (congrArg
      (fun t : e.projectiveDualObj ((formationChain (lagI B U)).X (1-i)) ⟶ W.chain.X (i-1) =>
        (orientationSign (1-i+1) • t) ≫ homotopyCofiber.inlX inc (i-1) i hn+
          (lagStructure e H B hB J J' U hJ hJ' hU).leading ⟨(1-i,i),by dsimp; omega⟩ ≫
            homotopyCofiber.inrX inc i) (key (1-i) (by omega)))

def cylinderEdgeAlong : e.ProjectiveAd 0 (⟨1⟩ : SemiSimplexCategory) :=
  projectiveAdOfEdgePair e _ _ (cylinderDataAlong e H B hB J J' hJ hJ' Z hZ U hU W κ hκ)

theorem cylinderEdgeAlong_top :
    (cylinderEdgeAlong e H B hB J J' hJ hJ' Z hZ U hU W κ hκ).val.chain.obj
      (projectiveAdTop (⟨1⟩ : SemiSimplexCategory))=formationChain (lagI B U) :=
  edgeObjectChain_top e _ _ _

theorem cylinderEdgeAlong_apex :
    (cylinderEdgeAlong e H B hB J J' hJ hJ' Z hZ U hU W κ hκ).val.chain.obj (edgeFacet 0).obj=W.chain :=
  (edgeObjectChain_facet e _ _ (cylinderDataAlong e H B hB J J' hJ hJ' Z hZ U hU W κ hκ) 0).trans
    (congrArg SymmetricPoincareComplex.chain (edgeEndpoint_zero e _ _))

theorem cylinderEdgeAlong_end :
    (cylinderEdgeAlong e H B hB J J' hJ hJ' Z hZ U hU W κ hκ).val.chain.obj (edgeFacet 1).obj=Z.chain :=
  (edgeObjectChain_facet e _ _ (cylinderDataAlong e H B hB J J' hJ hJ' Z hZ U hU W κ hκ) 1).trans
    (congrArg SymmetricPoincareComplex.chain (edgeEndpoint_one e _ _))

theorem cylinderEdgeAlong_inclusion :
    (cylinderEdgeAlong e H B hB J J' hJ hJ' Z hZ U hU W κ hκ).val.chain.map
        (projectiveAdTopInclusion (edgeFacet 0).obj) ≫
        eqToHom (cylinderEdgeAlong_top e H B hB J J' hJ hJ' Z hZ U hU W κ hκ)=
      eqToHom (cylinderEdgeAlong_apex e H B hB J J' hJ hJ' Z hZ U hU W κ hκ) ≫ κ.hom ≫ lagInclusion B U := by
  have shape {X0 X1 B Y0 Y1 : ProjectiveChain (C:=C)} (p : X0=B) (b : B ⟶ Y0) (j : Y0 ⟶ Y1) (q : Y1=X1)
      (l : B ⟶ Y1) (hl : b ≫ j=l) : (eqToHom p ≫ b) ≫ j ≫ eqToHom q=eqToHom p ≫ l ≫ eqToHom q := by
    rw [Category.assoc,← Category.assoc b,hl]
  have cancel {X0 X1 B Y : ProjectiveChain (C:=C)} (m : X0 ⟶ X1) (p : X0=B) (q : X1=Y) (l : B ⟶ Y)
      (hm : m=eqToHom p ≫ l ≫ eqToHom q.symm) : m ≫ eqToHom q=eqToHom p ≫ l := by
    rw [hm,Category.assoc,Category.assoc,eqToHom_trans,eqToHom_refl,Category.comp_id]
  refine cancel _ _ _ _ ?_
  refine (edgeTopInclusion_map e _ _ (cylinderDataAlong e H B hB J J' hJ hJ' Z hZ U hU W κ hκ)
    (edgeFacet 0)).trans ?_
  rw [edgeBoundaryLeg_zero]
  exact shape _ _ _ _ _ (binaryChainInl_desc _ _)

theorem cylinderEdgeAlong_pairing :
    quasiSymmetricPush e (eqToHom (cylinderEdgeAlong_top e H B hB J J' hJ hJ' Z hZ U hU W κ hκ)) 1
        ((cylinderEdgeAlong e H B hB J J' hJ hJ' Z hZ U hU W κ hκ).val.pairing
          (projectiveAdTop (⟨1⟩ : SemiSimplexCategory)))=
      ((formationPairing e (lagI B U) (lagBottom e B J U),fun _ => 0) :
        QuasiSymmetricStructure e (formationChain (lagI B U)) 1) := by
  have p : HEq ((cylinderEdgeAlong e H B hB J J' hJ hJ' Z hZ U hU W κ hκ).val.pairing
        (projectiveAdTop (⟨1⟩ : SemiSimplexCategory)))
      ((formationPairing e (lagI B U) (lagBottom e B J U),fun _ => 0) :
        QuasiSymmetricStructure e (formationChain (lagI B U)) 1) :=
    (edgeDataPairing_top e _ _ (cylinderDataAlong e H B hB J J' hJ hJ' Z hZ U hU W κ hκ)).trans
      (heq_of_eq (Prod.ext rfl (funext fun s => by
        change orientationSign ((s+1 : ℕ) : ℤ) •
          (0 : GradedPairing e (formationChain (lagI B U)) ((1:ℤ)-0+(s+1 : ℕ)))=0
        exact smul_zero _)))
  have q := push_eqToHom e (cylinderEdgeAlong_top e H B hB J J' hJ hJ' Z hZ U hU W κ hκ) _ _ _ p (𝟙 _)
  rw [Category.comp_id,quasiSymmetricPush_id] at q
  exact q

def cylinderEdgeAlong_face :
    CylinderFace e B J U (cylinderEdgeAlong e H B hB J J' hJ hJ' Z hZ U hU W κ hκ).val where
  top := eqToIso (cylinderEdgeAlong_top e H B hB J J' hJ hJ' Z hZ U hU W κ hκ)
  apex := eqToIso (cylinderEdgeAlong_apex e H B hB J J' hJ hJ' Z hZ U hU W κ hκ) ≪≫ κ
  zero := (cylinderEdgeAlong_end e H B hB J J' hJ hJ' Z hZ U hU W κ hκ).symm ▸ chain_isZero Z.chain hZ
  inclusion := (cylinderEdgeAlong_inclusion e H B hB J J' hJ hJ' Z hZ U hU W κ hκ).trans
    (Category.assoc _ _ _).symm
  pairing := cylinderEdgeAlong_pairing e H B hB J J' hJ hJ' Z hZ U hU W κ hκ

theorem cylinderEdgeAlong_vertex_zero :
    projectiveAdRestriction e (semiSimplexFace (0 : Fin 2))
        (cylinderEdgeAlong e H B hB J J' hJ hJ' Z hZ U hU W κ hκ)=
      projectiveAdOfVertexComplex e 0 (cast (congrArg (SymmetricPoincareComplex e)
        (by omega : (1:ℤ)-0-1= -0)) W) :=
  projectiveAdOfEdgePair_vertex_zero e _ _ (cylinderDataAlong e H B hB J J' hJ hJ' Z hZ U hU W κ hκ)

theorem cylinderEdgeAlong_vertex_one :
    projectiveAdRestriction e (semiSimplexFace (1 : Fin 2))
        (cylinderEdgeAlong e H B hB J J' hJ hJ' Z hZ U hU W κ hκ)=
      projectiveAdOfVertexComplex e 0 (cast (congrArg (SymmetricPoincareComplex e)
        (by omega : (1:ℤ)-0-1= -0)) Z) :=
  projectiveAdOfEdgePair_vertex_one e _ _ (cylinderDataAlong e H B hB J J' hJ hJ' Z hZ U hU W κ hκ)

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem vertex_data_ext {k : ℤ} (A A' : e.ProjectiveAdData k (⟨0⟩ : SemiSimplexCategory))
    (X : ProjectiveChain (C:=C))
    (hA : A.chain.obj (projectiveAdTop (⟨0⟩ : SemiSimplexCategory))=X)
    (hA' : A'.chain.obj (projectiveAdTop (⟨0⟩ : SemiSimplexCategory))=X)
    (p : quasiSymmetricPush e (eqToHom hA) _ (A.pairing (projectiveAdTop (⟨0⟩ : SemiSimplexCategory)))=
      quasiSymmetricPush e (eqToHom hA') _ (A'.pairing (projectiveAdTop (⟨0⟩ : SemiSimplexCategory)))) :
    A=A' := by
  have hchain : A.chain=A'.chain := by
    fapply CategoryTheory.Functor.ext
    · intro E
      obtain rfl := vertexOver_eq_top E
      exact hA.trans hA'.symm
    · intro E F a
      obtain rfl := vertexOver_eq_top E
      obtain rfl := vertexOver_eq_top F
      obtain rfl : a=𝟙 _ := semiOver_hom_eq _ _
      rw [A.chain.map_id,A'.chain.map_id,Category.id_comp,eqToHom_trans,eqToHom_refl]
  refine projectiveAdData_ext_heq e hchain (fun E => ?_)
  obtain rfl := vertexOver_eq_top E
  have key (X0 Y0 Z : ProjectiveChain (C:=C)) (a : X0=Z) (b : Y0=Z) (n : ℤ)
      (x : QuasiSymmetricStructure e X0 n) (y : QuasiSymmetricStructure e Y0 n)
      (q : quasiSymmetricPush e (eqToHom a) n x=quasiSymmetricPush e (eqToHom b) n y) : HEq x y := by
    subst X0 Y0
    rw [eqToHom_refl] at q
    exact heq_of_eq ((quasiSymmetricPush_id e Z n x).symm.trans (q.trans (quasiSymmetricPush_id e Z n y)))
  exact key _ _ X hA hA' _ _ _ p

end Along

section Map

variable {C D : Type u} [Category.{v} C] [Category.{v} D] [Preadditive C] [Preadditive D]
  (F : C ⥤ D) [F.Additive] (d : AdditiveAdjoint C) (d' : AdditiveAdjoint D)
  (h : ∀ {X Y : C} (f : X ⟶ Y), F.map (d.adj X Y f)=d'.adj (F.obj X) (F.obj Y) (F.map f))

def mapFormationIso {P Q : Karoubi (Mat_ C)} (g : P ⟶ Q) {P' Q' : Karoubi (Mat_ D)} (g' : P' ⟶ Q')
    (α : (completedProjectiveFunctor F).obj P ≅ P') (θ : (completedProjectiveFunctor F).obj Q ≅ Q')
    (hg : (completedProjectiveFunctor F).map g ≫ θ.hom=α.hom ≫ g') :
    (projectiveChainMapFunctor F).obj (formationChain g) ≅ formationChain g' := by
  have hX (i : ℤ) (h₀ : i≠0) (h₁ : i≠1) : IsZero (((projectiveChainMapFunctor F).obj (formationChain g)).X i) :=
    (completedProjectiveFunctor F).map_isZero (formationChain_isZero g h₀ h₁)
  have hd : ((projectiveChainMapFunctor F).obj (formationChain g)).d 1 0=(completedProjectiveFunctor F).map g :=
    congrArg (completedProjectiveFunctor F).map (formationChain_d g)
  have hi : α.inv ≫ (completedProjectiveFunctor F).map g=g' ≫ θ.inv := by
    rw [α.inv_comp_eq,← Category.assoc,← hg,Category.assoc,θ.hom_inv_id,Category.comp_id]
  let a : (projectiveChainMapFunctor F).obj (formationChain g) ⟶ formationChain g' :=
    twoTermChainMap hX (fun _ h₀ h₁ => formationChain_isZero g' h₀ h₁) θ.hom α.hom (by
      rw [formationChain_d g',hd]
      exact hg.symm)
  let b : formationChain g' ⟶ (projectiveChainMapFunctor F).obj (formationChain g) :=
    twoTermChainMap (fun _ h₀ h₁ => formationChain_isZero g' h₀ h₁) hX θ.inv α.inv (by
      rw [formationChain_d g',hd]
      exact hi)
  refine ⟨a,b,?_,?_⟩
  · refine twoTermChainMap_ext hX _ _ ?_ ?_
    · change a.f 0 ≫ b.f 0=𝟙 _
      rw [show a.f 0=θ.hom from twoTermComponentMap_zero (X:=(projectiveChainMapFunctor F).obj (formationChain g)) (Y:=formationChain g') θ.hom α.hom,
        show b.f 0=θ.inv from twoTermComponentMap_zero (X:=formationChain g') (Y:=(projectiveChainMapFunctor F).obj (formationChain g)) θ.inv α.inv]
      exact θ.hom_inv_id
    · change a.f 1 ≫ b.f 1=𝟙 _
      rw [show a.f 1=α.hom from twoTermComponentMap_one (X:=(projectiveChainMapFunctor F).obj (formationChain g)) (Y:=formationChain g') θ.hom α.hom,show b.f 1=α.inv from twoTermComponentMap_one (X:=formationChain g') (Y:=(projectiveChainMapFunctor F).obj (formationChain g)) θ.inv α.inv]
      exact α.hom_inv_id
  · refine twoTermChainMap_ext (fun _ h₀ h₁ => formationChain_isZero g' h₀ h₁) _ _ ?_ ?_
    · change b.f 0 ≫ a.f 0=𝟙 _
      rw [show a.f 0=θ.hom from twoTermComponentMap_zero (X:=(projectiveChainMapFunctor F).obj (formationChain g)) (Y:=formationChain g') θ.hom α.hom,
        show b.f 0=θ.inv from twoTermComponentMap_zero (X:=formationChain g') (Y:=(projectiveChainMapFunctor F).obj (formationChain g)) θ.inv α.inv]
      exact θ.inv_hom_id
    · change b.f 1 ≫ a.f 1=𝟙 _
      rw [show a.f 1=α.hom from twoTermComponentMap_one (X:=(projectiveChainMapFunctor F).obj (formationChain g)) (Y:=formationChain g') θ.hom α.hom,show b.f 1=α.inv from twoTermComponentMap_one (X:=formationChain g') (Y:=(projectiveChainMapFunctor F).obj (formationChain g)) θ.inv α.inv]
      exact α.inv_hom_id

theorem mapFormationIso_zero {P Q : Karoubi (Mat_ C)} (g : P ⟶ Q) {P' Q' : Karoubi (Mat_ D)} (g' : P' ⟶ Q')
    (α : (completedProjectiveFunctor F).obj P ≅ P') (θ : (completedProjectiveFunctor F).obj Q ≅ Q')
    (hg : (completedProjectiveFunctor F).map g ≫ θ.hom=α.hom ≫ g') :
    (mapFormationIso F g g' α θ hg).hom.f 0=θ.hom :=
  twoTermComponentMap_zero (X:=(projectiveChainMapFunctor F).obj (formationChain g)) (Y:=formationChain g') θ.hom α.hom

theorem mapFormationIso_one {P Q : Karoubi (Mat_ C)} (g : P ⟶ Q) {P' Q' : Karoubi (Mat_ D)} (g' : P' ⟶ Q')
    (α : (completedProjectiveFunctor F).obj P ≅ P') (θ : (completedProjectiveFunctor F).obj Q ≅ Q')
    (hg : (completedProjectiveFunctor F).map g ≫ θ.hom=α.hom ≫ g') :
    (mapFormationIso F g g' α θ hg).hom.f 1=α.hom :=
  twoTermComponentMap_one (X:=(projectiveChainMapFunctor F).obj (formationChain g)) (Y:=formationChain g') θ.hom α.hom

def mapZeroDegreeIso (X : Karoubi (Mat_ C)) {Y : Karoubi (Mat_ D)} (θ : (completedProjectiveFunctor F).obj X ≅ Y) :
    (projectiveChainMapFunctor F).obj (zeroDegreeChain X) ≅ zeroDegreeChain Y := by
  have hX (i : ℤ) (h₀ : i≠0) : IsZero (((projectiveChainMapFunctor F).obj (zeroDegreeChain X)).X i) :=
    (completedProjectiveFunctor F).map_isZero (zeroDegreeChain_isZero X h₀)
  have hd : ((projectiveChainMapFunctor F).obj (zeroDegreeChain X)).d 1 0=0 :=
    (hX 1 one_ne_zero).eq_of_src _ _
  have hd' : (zeroDegreeChain Y).d 1 0=0 := (zeroDegreeChain_isZero Y one_ne_zero).eq_of_src _ _
  let a : (projectiveChainMapFunctor F).obj (zeroDegreeChain X) ⟶ zeroDegreeChain Y :=
    twoTermChainMap (fun _ h₀ _ => hX _ h₀) (fun _ h₀ _ => zeroDegreeChain_isZero Y h₀) θ.hom 0
      (zero_comp.trans (((congrArg (· ≫ θ.hom) hd).trans zero_comp).symm))
  let b : zeroDegreeChain Y ⟶ (projectiveChainMapFunctor F).obj (zeroDegreeChain X) :=
    twoTermChainMap (fun _ h₀ _ => zeroDegreeChain_isZero Y h₀) (fun _ h₀ _ => hX _ h₀) θ.inv 0
      (zero_comp.trans (((congrArg (· ≫ θ.inv) hd').trans zero_comp).symm))
  refine ⟨a,b,?_,?_⟩
  · refine twoTermChainMap_ext (fun _ h₀ _ => hX _ h₀) _ _ ?_ ?_
    · change a.f 0 ≫ b.f 0=𝟙 _
      rw [show a.f 0=θ.hom from twoTermComponentMap_zero (X:=(projectiveChainMapFunctor F).obj (zeroDegreeChain X)) (Y:=zeroDegreeChain Y) θ.hom 0,
        show b.f 0=θ.inv from twoTermComponentMap_zero (X:=zeroDegreeChain Y) (Y:=(projectiveChainMapFunctor F).obj (zeroDegreeChain X)) θ.inv 0]
      exact θ.hom_inv_id
    · exact (hX 1 one_ne_zero).eq_of_src _ _
  · refine twoTermChainMap_ext (fun _ h₀ _ => zeroDegreeChain_isZero Y h₀) _ _ ?_ ?_
    · change b.f 0 ≫ a.f 0=𝟙 _
      rw [show a.f 0=θ.hom from twoTermComponentMap_zero (X:=(projectiveChainMapFunctor F).obj (zeroDegreeChain X)) (Y:=zeroDegreeChain Y) θ.hom 0,
        show b.f 0=θ.inv from twoTermComponentMap_zero (X:=zeroDegreeChain Y) (Y:=(projectiveChainMapFunctor F).obj (zeroDegreeChain X)) θ.inv 0]
      exact θ.inv_hom_id
    · exact (zeroDegreeChain_isZero Y one_ne_zero).eq_of_src _ _

theorem mapZeroDegreeIso_zero (X : Karoubi (Mat_ C)) {Y : Karoubi (Mat_ D)}
    (θ : (completedProjectiveFunctor F).obj X ≅ Y) : (mapZeroDegreeIso F X θ).hom.f 0=θ.hom :=
  twoTermComponentMap_zero (X:=(projectiveChainMapFunctor F).obj (zeroDegreeChain X)) (Y:=zeroDegreeChain Y) θ.hom 0

def mapCylinderFace {P Q : Karoubi (Mat_ C)} (B : BinaryBicone P Q)
    (J : d.matrixAdjointData.projectiveDualObj P ≅ P) (U : P ≅ Q)
    {P' : Karoubi (Mat_ D)} (B' : BinaryBicone P' P')
    (J' : d'.matrixAdjointData.projectiveDualObj P' ≅ P') (U' : P' ≅ P')
    (α : (completedProjectiveFunctor F).obj P ≅ P') (θ : (completedProjectiveFunctor F).obj B.pt ≅ B'.pt)
    (hI : (completedProjectiveFunctor F).map (lagI B U) ≫ θ.hom=α.hom ≫ lagI B' U')
    (hL : d'.matrixAdjointData.projectiveAdjoint α.hom ≫
      mapProjectivePairing F d d' h (lagBottom d.matrixAdjointData B J U) ≫ θ.hom=
        lagBottom d'.matrixAdjointData B' J' U')
    (E : d.matrixAdjointData.ProjectiveAdData 0 (⟨1⟩ : SemiSimplexCategory))
    (F₀ : CylinderFace d.matrixAdjointData B J U E) :
    CylinderFace d'.matrixAdjointData B' J' U' (mapProjectiveAdData F d d' h E) := by
  let top := (projectiveChainMapFunctor F).mapIso F₀.top ≪≫ mapFormationIso F (lagI B U) (lagI B' U') α θ hI
  let apex := (projectiveChainMapFunctor F).mapIso F₀.apex ≪≫ mapZeroDegreeIso F B.pt θ
  have inc : (projectiveChainMapFunctor F).map (lagInclusion B U) ≫
        (mapFormationIso F (lagI B U) (lagI B' U') α θ hI).hom=
      (mapZeroDegreeIso F B.pt θ).hom ≫ lagInclusion B' U' := by
    refine twoTermChainMap_ext (fun i h₀ _ =>
      (completedProjectiveFunctor F).map_isZero (zeroDegreeChain_isZero B.pt h₀)) _ _ ?_ ?_
    · change (completedProjectiveFunctor F).map ((lagInclusion B U).f 0) ≫
          (mapFormationIso F (lagI B U) (lagI B' U') α θ hI).hom.f 0=
        (mapZeroDegreeIso F B.pt θ).hom.f 0 ≫ (lagInclusion B' U').f 0
      rw [lagInclusion_zero,lagInclusion_zero,mapFormationIso_zero,mapZeroDegreeIso_zero]
      exact (congrArg (· ≫ θ.hom) ((completedProjectiveFunctor F).map_id B.pt)).trans
        ((Category.id_comp _).trans (Category.comp_id _).symm)
    · exact ((completedProjectiveFunctor F).map_isZero (zeroDegreeChain_isZero B.pt one_ne_zero)).eq_of_src _ _
  refine ⟨top,apex,(completedProjectiveFunctor F).mapHomologicalComplex (ComplexShape.down ℤ)
    |>.map_isZero F₀.zero,?_,?_⟩
  · change (projectiveChainMapFunctor F).map (E.chain.map (projectiveAdTopInclusion (edgeFacet 0).obj)) ≫
        (projectiveChainMapFunctor F).map F₀.top.hom ≫
          (mapFormationIso F (lagI B U) (lagI B' U') α θ hI).hom=
      ((projectiveChainMapFunctor F).map F₀.apex.hom ≫ (mapZeroDegreeIso F B.pt θ).hom) ≫ lagInclusion B' U'
    rw [← Category.assoc,← (projectiveChainMapFunctor F).map_comp,F₀.inclusion,
      (projectiveChainMapFunctor F).map_comp,Category.assoc,Category.assoc,inc]
  · let e' := d'.matrixAdjointData
    have s : quasiSymmetricPush e' ((projectiveChainMapFunctor F).map F₀.top.hom) 1
          (mapQuasiSymmetric F d d' h (E.chain.obj (projectiveAdTop (⟨1⟩ : SemiSimplexCategory))) 1
            (E.pairing (projectiveAdTop (⟨1⟩ : SemiSimplexCategory))))=
        mapQuasiSymmetric F d d' h (formationChain (lagI B U)) 1
          (formationPairing d.matrixAdjointData (lagI B U) (lagBottom d.matrixAdjointData B J U),
            fun _ => 0) :=
      (mapQuasiSymmetric_push F d d' h F₀.top.hom 1 _).symm.trans
        (congrArg (mapQuasiSymmetric F d d' h (formationChain (lagI B U)) 1) F₀.pairing)
    change quasiSymmetricPush e' ((projectiveChainMapFunctor F).map F₀.top.hom ≫
        (mapFormationIso F (lagI B U) (lagI B' U') α θ hI).hom) 1
          (mapQuasiSymmetric F d d' h (E.chain.obj (projectiveAdTop (⟨1⟩ : SemiSimplexCategory))) 1
            (E.pairing (projectiveAdTop (⟨1⟩ : SemiSimplexCategory))))=
      (formationPairing e' (lagI B' U') (lagBottom e' B' J' U'),fun _ => 0)
    refine (push_two _ _ _ _ s).trans (Prod.ext ?_ (funext fun t => ?_))
    · refine twoTermPairing_ext e' (fun _ h₀ h₁ => formationChain_isZero (lagI B' U') h₀ h₁) _ _ ?_ ?_
      · change e'.projectiveAdjoint ((mapFormationIso F (lagI B U) (lagI B' U') α θ hI).hom.f 0) ≫
            mapProjectivePairing F d d' h (formationPairing d.matrixAdjointData (lagI B U)
              (lagBottom d.matrixAdjointData B J U) ⟨(0,1),rfl⟩) ≫
              (mapFormationIso F (lagI B U) (lagI B' U') α θ hI).hom.f 1=
          formationPairing e' (lagI B' U') (lagBottom e' B' J' U') ⟨(0,1),rfl⟩
        rw [mapFormationIso_zero,mapFormationIso_one,formationPairing_zero_one,formationPairing_zero_one]
        have t : e'.projectiveAdjoint θ.hom ≫ mapProjectivePairing F d d' h
              (d.matrixAdjointData.pairingTranspose (lagBottom d.matrixAdjointData B J U)) ≫ α.hom=
            e'.pairingTranspose (lagBottom e' B' J' U') := by
          rw [mapProjectivePairing_transpose,← hL,pairingTranspose_adjoint_comp,pairingTranspose_comp,
            Category.assoc]
        exact t
      · change e'.projectiveAdjoint ((mapFormationIso F (lagI B U) (lagI B' U') α θ hI).hom.f 1) ≫
            mapProjectivePairing F d d' h (formationPairing d.matrixAdjointData (lagI B U)
              (lagBottom d.matrixAdjointData B J U) ⟨(1,0),rfl⟩) ≫
              (mapFormationIso F (lagI B U) (lagI B' U') α θ hI).hom.f 0=
          formationPairing e' (lagI B' U') (lagBottom e' B' J' U') ⟨(1,0),rfl⟩
        rw [mapFormationIso_zero,mapFormationIso_one,formationPairing_one_zero,formationPairing_one_zero]
        exact hL
    · change pushPairing e' (mapFormationIso F (lagI B U) (lagI B' U') α θ hI).hom _
        (mapGradedPairing F d d' h (formationChain (lagI B U)) _ 0)=0
      rw [map_zero,map_zero]

theorem push_eqToHom_heq {E : Type*} [Category E] [Preadditive E] (e : AdditiveAdjoint E)
    {X Y : ProjectiveChain (C:=E)} (h : X=Y) {n n' : ℤ} (hn : n=n') (x : QuasiSymmetricStructure e X n)
    (y : QuasiSymmetricStructure e Y n') (hxy : HEq x y) :
    HEq (quasiSymmetricPush e (eqToHom h) n x) y := by
  subst Y n'
  obtain rfl := eq_of_heq hxy
  rw [eqToHom_refl]
  exact heq_of_eq (quasiSymmetricPush_id _ _ _ _)

theorem mapQuasiSymmetric_heq {X Y : ProjectiveChain (C:=Mat_ C)} (e : X=Y) {n n' : ℤ} (hn : n=n')
    (x : d.matrixAdjointData.QuasiSymmetricStructure X n) (y : d.matrixAdjointData.QuasiSymmetricStructure Y n')
    (hxy : HEq x y) : HEq (mapQuasiSymmetric F d d' h X n x) (mapQuasiSymmetric F d d' h Y n' y) := by
  subst Y n'
  obtain rfl := eq_of_heq hxy
  rfl

theorem map_vertexAd (k : ℤ) (P : SymmetricPoincareComplex d.matrixAdjointData (-k)) :
    mapProjectiveAdData F d d' h (projectiveAdOfVertexComplex d.matrixAdjointData k P).val=
      (projectiveAdOfVertexComplex d'.matrixAdjointData k (mapSymmetricPoincareComplex F d d' h P)).val := by
  have o := projectiveAdOfVertexComplex_chain d.matrixAdjointData k P
    (projectiveAdTop (⟨0⟩ : SemiSimplexCategory))
  have o' := projectiveAdOfVertexComplex_chain d'.matrixAdjointData k
    (mapSymmetricPoincareComplex F d d' h P) (projectiveAdTop (⟨0⟩ : SemiSimplexCategory))
  have hn : ((⦋0⦌ₛ.len : ℤ)-k)= -k := by change (0:ℤ)-k= -k; omega
  refine vertex_data_ext d'.matrixAdjointData _ _ ((projectiveChainMapFunctor F).obj P.chain)
    (congrArg (projectiveChainMapFunctor F).obj o) o' (eq_of_heq ?_)
  have p := projectiveAdOfVertexComplex_pairing_heq d.matrixAdjointData k P
    (projectiveAdTop (⟨0⟩ : SemiSimplexCategory))
  have q := projectiveAdOfVertexComplex_pairing_heq d'.matrixAdjointData k
    (mapSymmetricPoincareComplex F d d' h P) (projectiveAdTop (⟨0⟩ : SemiSimplexCategory))
  have h₁ := push_eqToHom_heq d'.matrixAdjointData (congrArg (projectiveChainMapFunctor F).obj o) hn _ _
    (mapQuasiSymmetric_heq F d d' h o hn _ _ p)
  have h₂ := push_eqToHom_heq d'.matrixAdjointData o' hn _ _ q
  exact h₁.trans ((heq_of_eq (mapQuasiSymmetric_ofSymmetric F d d' h P.structureData)).trans h₂.symm)

end Map

end Novikov.ConeLag
