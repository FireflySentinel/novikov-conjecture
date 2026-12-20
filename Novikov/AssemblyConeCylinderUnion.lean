module

public import Novikov.AssemblyConeLagrangian
public import Novikov.AssemblyConeFacet
import all Novikov.ProjectiveEdgeFromPair
import all Novikov.ProjectiveStableHurewicz

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open Opposite HomologicalComplex
open scoped Classical Simplicial ZeroObject

namespace Novikov.ConeLag

open AdditiveAdjoint ConePair

universe u v

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  [HasZeroObject (Karoubi C)] (e : AdditiveAdjoint C)

section Faces

variable {k : ℤ} (σ : e.ProjectiveAdData k (⟨2⟩ : SemiSimplexCategory)) (i : Fin 3)
    (a : e.ProjectiveAdData k (⟨1⟩ : SemiSimplexCategory)) (h : σ.restrict e (semiSimplexFace i)=a)

include h in
omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem restrictFace_obj {V : CategoryTheory.Over (⟨1⟩ : SemiSimplexCategory)} {V' : CategoryTheory.Over (⟨2⟩ : SemiSimplexCategory)}
    (hV : (Over.map (semiSimplexFace i)).obj V=V') : σ.chain.obj V'=a.chain.obj V := by
  subst a V'
  rfl

include h in
omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem restrictFace_pairing {V : CategoryTheory.Over (⟨1⟩ : SemiSimplexCategory)} {V' : CategoryTheory.Over (⟨2⟩ : SemiSimplexCategory)}
    (hV : (Over.map (semiSimplexFace i)).obj V=V') : HEq (σ.pairing V') (a.pairing V) := by
  subst a V'
  exact (projectiveAdData_restrict_pairing_heq e σ (semiSimplexFace i) V).symm

include h in
omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem restrictFace_map {V F : CategoryTheory.Over (⟨1⟩ : SemiSimplexCategory)} (t : V ⟶ F)
    {V' F' : CategoryTheory.Over (⟨2⟩ : SemiSimplexCategory)} (hV : (Over.map (semiSimplexFace i)).obj V=V')
    (hF : (Over.map (semiSimplexFace i)).obj F=F') (b : V' ⟶ F') : HEq (σ.chain.map b) (a.chain.map t) := by
  subst a V' F'
  obtain rfl : b=(Over.map (semiSimplexFace i)).map t := semiOver_hom_eq _ _
  rfl

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem push_eqToHom {X Y Z : ProjectiveChain (C:=C)} (h : X=Y) (n : ℤ)
    (p : QuasiSymmetricStructure e X n) (q : QuasiSymmetricStructure e Y n) (hpq : HEq p q) (g : Y ⟶ Z) :
    quasiSymmetricPush e (eqToHom h ≫ g) n p=quasiSymmetricPush e g n q := by
  subst Y
  obtain rfl := eq_of_heq hpq
  rw [eqToHom_refl,Category.id_comp]

end Faces

section Chains

variable {P Q R : Karoubi C}

def formationMap {P' Q' : Karoubi C} (f : P ⟶ Q) (f' : P' ⟶ Q') (g₁ : P ⟶ P') (g₀ : Q ⟶ Q')
    (h : g₁ ≫ f'=f ≫ g₀) : formationChain f ⟶ formationChain f' :=
  twoTermChainMap (X:=formationChain f) (Y:=formationChain f')
    (fun _ h₀ h₁ => formationChain_isZero f h₀ h₁) (fun _ h₀ h₁ => formationChain_isZero f' h₀ h₁)
    g₀ g₁ ((congrArg (g₁ ≫ ·) (formationChain_d f')).trans
      (h.trans (congrArg (· ≫ g₀) (formationChain_d f)).symm))

omit [HasZeroObject (Karoubi C)] in
theorem formationMap_zero {P' Q' : Karoubi C} (f : P ⟶ Q) (f' : P' ⟶ Q') (g₁ : P ⟶ P') (g₀ : Q ⟶ Q')
    (h : g₁ ≫ f'=f ≫ g₀) : (formationMap f f' g₁ g₀ h).f 0=g₀ :=
  twoTermComponentMap_zero (X:=formationChain f) (Y:=formationChain f') g₀ g₁

omit [HasZeroObject (Karoubi C)] in
theorem formationMap_one {P' Q' : Karoubi C} (f : P ⟶ Q) (f' : P' ⟶ Q') (g₁ : P ⟶ P') (g₀ : Q ⟶ Q')
    (h : g₁ ≫ f'=f ≫ g₀) : (formationMap f f' g₁ g₀ h).f 1=g₁ :=
  twoTermComponentMap_one (X:=formationChain f) (Y:=formationChain f') g₀ g₁

def twoTermDesc {Y T : ProjectiveChain (C:=C)} (hY : ∀ i, i≠0 → i≠1 → IsZero (Y.X i))
    (g₀ : Y.X 0 ⟶ T.X 0) (g₁ : Y.X 1 ⟶ T.X 1) (h₁ : g₁ ≫ T.d 1 0=Y.d 1 0 ≫ g₀)
    (h₀ : g₀ ≫ T.d 0 (-1)=0) : Y ⟶ T where
  f := twoTermComponentMap g₀ g₁
  comm' i j hij := by
    have h : j+1=i := hij
    by_cases hi₁ : i=1
    · subst hi₁
      have hj : j=0 := by omega
      subst j
      change twoTermComponentMap g₀ g₁ 1 ≫ T.d 1 0=Y.d 1 0 ≫ twoTermComponentMap g₀ g₁ 0
      rw [twoTermComponentMap_one,twoTermComponentMap_zero,h₁]
    by_cases hi₀ : i=0
    · subst hi₀
      have hj : j=(-1) := by omega
      subst j
      rw [show Y.d 0 (-1)=0 from (hY (-1) (by decide) (by decide)).eq_of_tgt _ _,zero_comp]
      change twoTermComponentMap g₀ g₁ 0 ≫ T.d 0 (-1)=0
      rw [twoTermComponentMap_zero,h₀]
    exact (hY i hi₀ hi₁).eq_of_src _ _

def binaryEquivalence {U T : ProjectiveChain (C:=C)} (Φ : HomotopyEquiv U T) (F : ProjectiveChain (C:=C)) :
    HomotopyEquiv (binaryChain U F) (binaryChain T F) := by
  let f : binaryChain U F ⟶ binaryChain T F :=
    binaryChainDesc (Φ.hom ≫ binaryChainInl T F) (binaryChainInr T F)
  let g : binaryChain T F ⟶ binaryChain U F :=
    binaryChainDesc (Φ.inv ≫ binaryChainInl U F) (binaryChainInr U F)
  have expand {A B : ProjectiveChain (C:=C)} (a : A ⟶ B) (b : B ⟶ A) :
      binaryChainDesc (a ≫ binaryChainInl B F) (binaryChainInr B F) ≫
          binaryChainDesc (b ≫ binaryChainInl A F) (binaryChainInr A F)=
        binaryChainFst A F ≫ (a ≫ b) ≫ binaryChainInl A F+binaryChainSnd A F ≫ binaryChainInr A F := by
    change (binaryChainFst A F ≫ (a ≫ binaryChainInl B F)+binaryChainSnd A F ≫ binaryChainInr B F) ≫ _=_
    rw [add_comp,Category.assoc,Category.assoc,Category.assoc,binaryChainInl_desc,binaryChainInr_desc,
      Category.assoc]
  have total {A : ProjectiveChain (C:=C)} :
      binaryChainFst A F ≫ 𝟙 A ≫ binaryChainInl A F+binaryChainSnd A F ≫ binaryChainInr A F=𝟙 _ := by
    rw [Category.id_comp]
    exact binaryChain_total _ _
  exact {
    hom := f
    inv := g
    homotopyHomInvId := (Homotopy.ofEq (expand Φ.hom Φ.inv)).trans
      ((((Φ.homotopyHomInvId.compRight (binaryChainInl U F)).compLeft (binaryChainFst U F)).add
        (Homotopy.refl (binaryChainSnd U F ≫ binaryChainInr U F))).trans (Homotopy.ofEq total))
    homotopyInvHomId := (Homotopy.ofEq (expand Φ.inv Φ.hom)).trans
      ((((Φ.homotopyInvHomId.compRight (binaryChainInl T F)).compLeft (binaryChainFst T F)).add
        (Homotopy.refl (binaryChainSnd T F ≫ binaryChainInr T F))).trans (Homotopy.ofEq total)) }

end Chains

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem chain_isZero (X : ProjectiveChain (C:=C)) (h : ∀ i, IsZero (X.X i)) : IsZero X := by
  refine ⟨fun Y => ⟨⟨⟨0⟩,fun f => ?_⟩⟩,fun Y => ⟨⟨⟨0⟩,fun f => ?_⟩⟩⟩
  · apply HomologicalComplex.Hom.ext
    funext i
    exact (h i).eq_of_src _ _
  · apply HomologicalComplex.Hom.ext
    funext i
    exact (h i).eq_of_tgt _ _

section Edge

variable (H : ProjectiveHomUniqueHalf (C:=C)) {P Q : Karoubi C}
  (B : BinaryBicone P Q) (hB : B.fst ≫ B.inl+B.snd ≫ B.inr=𝟙 B.pt)
  (J : projectiveDualObj e P ≅ P) (J' : projectiveDualObj e Q ≅ Q)
  (hJ : pairingTranspose e J.hom=J.hom) (hJ' : pairingTranspose e J'.hom=J'.hom)

variable (Z : SymmetricPoincareComplex e 0) (hZ : ∀ i, IsZero (Z.chain.X i))
  (U : P ≅ Q) (hU : projectiveAdjoint e U.hom ≫ J.hom ≫ U.hom=J'.hom)

def cylinderData : EdgePairData e (k:=0) (lagVertex e H B hB J J' hJ hJ') Z :=
  EdgePairData.ofNullPair e (k:=0) _ Z hZ (formationChain (lagI B U))
    ⟨0,1,fun i hi => formationChain_isZero _ (by omega) (by omega)⟩
    (lagInclusion B U) (lagInclusion_split B U)
    (lagStructure e H B hB J J' U hJ hJ' hU) rfl
    (lagEquivalence e H B hB J J' U hJ hJ' hU) (fun _ => rfl)

def cylinderEdge : e.ProjectiveAd 0 (⟨1⟩ : SemiSimplexCategory) :=
  projectiveAdOfEdgePair e _ _ (cylinderData e H B hB J J' hJ hJ' Z hZ U hU)

structure CylinderFace (E : e.ProjectiveAdData 0 (⟨1⟩ : SemiSimplexCategory)) where
  top : E.chain.obj (projectiveAdTop (⟨1⟩ : SemiSimplexCategory)) ≅ formationChain (lagI B U)
  apex : E.chain.obj (edgeFacet 0).obj ≅ zeroDegreeChain B.pt
  zero : IsZero (E.chain.obj (edgeFacet 1).obj)
  inclusion : E.chain.map (projectiveAdTopInclusion (edgeFacet 0).obj) ≫ top.hom=
    apex.hom ≫ lagInclusion B U
  pairing : quasiSymmetricPush e top.hom 1 (E.pairing (projectiveAdTop (⟨1⟩ : SemiSimplexCategory)))=
    ((formationPairing e (lagI B U) (lagBottom e B J U),fun _ => 0) :
      QuasiSymmetricStructure e (formationChain (lagI B U)) 1)

theorem cylinderEdge_top :
    (cylinderEdge e H B hB J J' hJ hJ' Z hZ U hU).val.chain.obj (projectiveAdTop (⟨1⟩ : SemiSimplexCategory))=
      formationChain (lagI B U) :=
  edgeObjectChain_top e _ _ _

theorem cylinderEdge_apex :
    (cylinderEdge e H B hB J J' hJ hJ' Z hZ U hU).val.chain.obj (edgeFacet 0).obj=zeroDegreeChain B.pt :=
  (edgeObjectChain_facet e _ _ (cylinderData e H B hB J J' hJ hJ' Z hZ U hU) 0).trans
    (congrArg SymmetricPoincareComplex.chain (edgeEndpoint_zero e _ _))

theorem cylinderEdge_end :
    (cylinderEdge e H B hB J J' hJ hJ' Z hZ U hU).val.chain.obj (edgeFacet 1).obj=Z.chain :=
  (edgeObjectChain_facet e _ _ (cylinderData e H B hB J J' hJ hJ' Z hZ U hU) 1).trans
    (congrArg SymmetricPoincareComplex.chain (edgeEndpoint_one e _ _))

theorem cylinderEdge_inclusion :
    (cylinderEdge e H B hB J J' hJ hJ' Z hZ U hU).val.chain.map (projectiveAdTopInclusion (edgeFacet 0).obj) ≫
        eqToHom (cylinderEdge_top e H B hB J J' hJ hJ' Z hZ U hU)=
      eqToHom (cylinderEdge_apex e H B hB J J' hJ hJ' Z hZ U hU) ≫ lagInclusion B U := by
  have shape {X0 X1 B Y0 Y1 : ProjectiveChain (C:=C)} (p : X0=B) (b : B ⟶ Y0) (j : Y0 ⟶ Y1) (q : Y1=X1)
      (l : B ⟶ Y1) (hl : b ≫ j=l) : (eqToHom p ≫ b) ≫ j ≫ eqToHom q=eqToHom p ≫ l ≫ eqToHom q := by
    rw [Category.assoc,← Category.assoc b,hl]
  have cancel {X0 X1 B Y : ProjectiveChain (C:=C)} (m : X0 ⟶ X1) (p : X0=B) (q : X1=Y) (l : B ⟶ Y)
      (hm : m=eqToHom p ≫ l ≫ eqToHom q.symm) : m ≫ eqToHom q=eqToHom p ≫ l := by
    rw [hm,Category.assoc,Category.assoc,eqToHom_trans,eqToHom_refl,Category.comp_id]
  refine cancel _ _ _ _ ?_
  refine (edgeTopInclusion_map e _ _ (cylinderData e H B hB J J' hJ hJ' Z hZ U hU) (edgeFacet 0)).trans ?_
  rw [edgeBoundaryLeg_zero]
  exact shape _ _ _ _ _ (binaryChainInl_desc _ _)

theorem cylinderEdge_pairing :
    quasiSymmetricPush e (eqToHom (cylinderEdge_top e H B hB J J' hJ hJ' Z hZ U hU)) 1
        ((cylinderEdge e H B hB J J' hJ hJ' Z hZ U hU).val.pairing (projectiveAdTop (⟨1⟩ : SemiSimplexCategory)))=
      ((formationPairing e (lagI B U) (lagBottom e B J U),fun _ => 0) :
        QuasiSymmetricStructure e (formationChain (lagI B U)) 1) := by
  have p : HEq ((cylinderEdge e H B hB J J' hJ hJ' Z hZ U hU).val.pairing
        (projectiveAdTop (⟨1⟩ : SemiSimplexCategory)))
      ((formationPairing e (lagI B U) (lagBottom e B J U),fun _ => 0) :
        QuasiSymmetricStructure e (formationChain (lagI B U)) 1) :=
    (edgeDataPairing_top e _ _ (cylinderData e H B hB J J' hJ hJ' Z hZ U hU)).trans
      (heq_of_eq (Prod.ext rfl (funext fun s => by
        change orientationSign ((s+1 : ℕ) : ℤ) •
          (0 : GradedPairing e (formationChain (lagI B U)) ((1:ℤ)-0+(s+1 : ℕ)))=0
        exact smul_zero _)))
  have q := push_eqToHom e (cylinderEdge_top e H B hB J J' hJ hJ' Z hZ U hU) _ _ _ p (𝟙 _)
  rw [Category.comp_id,quasiSymmetricPush_id] at q
  exact q

def cylinderEdge_face : CylinderFace e B J U (cylinderEdge e H B hB J J' hJ hJ' Z hZ U hU).val where
  top := eqToIso (cylinderEdge_top e H B hB J J' hJ hJ' Z hZ U hU)
  apex := eqToIso (cylinderEdge_apex e H B hB J J' hJ hJ' Z hZ U hU)
  zero := (cylinderEdge_end e H B hB J J' hJ hJ' Z hZ U hU).symm ▸ chain_isZero Z.chain hZ
  inclusion := cylinderEdge_inclusion e H B hB J J' hJ hJ' Z hZ U hU
  pairing := cylinderEdge_pairing e H B hB J J' hJ hJ' Z hZ U hU

theorem cylinderEdge_vertex_zero :
    projectiveAdRestriction e (semiSimplexFace (0 : Fin 2)) (cylinderEdge e H B hB J J' hJ hJ' Z hZ U hU)=
      projectiveAdOfVertexComplex e 0 (cast (congrArg (SymmetricPoincareComplex e)
        (by omega : (1:ℤ)-0-1= -0)) (lagVertex e H B hB J J' hJ hJ')) :=
  projectiveAdOfEdgePair_vertex_zero e _ _ (cylinderData e H B hB J J' hJ hJ' Z hZ U hU)

theorem cylinderEdge_vertex_one :
    projectiveAdRestriction e (semiSimplexFace (1 : Fin 2)) (cylinderEdge e H B hB J J' hJ hJ' Z hZ U hU)=
      projectiveAdOfVertexComplex e 0 (cast (congrArg (SymmetricPoincareComplex e)
        (by omega : (1:ℤ)-0-1= -0)) Z) :=
  projectiveAdOfEdgePair_vertex_one e _ _ (cylinderData e H B hB J J' hJ hJ' Z hZ U hU)

end Edge

section Union

variable {P : Karoubi C} (U : P ≅ P) (B : BinaryBicone P P) (hB : B.fst ≫ B.inl+B.snd ≫ B.inr=𝟙 B.pt)

def diagonalChain : ProjectiveChain (C:=C) :=
  formationChain (biprod.desc (lagI B U) (lagI B (Iso.refl P)))

def diagonalLeft : formationChain (lagI B U) ⟶ diagonalChain U B :=
  formationMap _ _ biprod.inl (𝟙 B.pt) (by rw [biprod.inl_desc,Category.comp_id])

def diagonalRight : formationChain (lagI B (Iso.refl P)) ⟶ diagonalChain U B :=
  formationMap _ _ biprod.inr (𝟙 B.pt) (by rw [biprod.inr_desc,Category.comp_id])

def diagonalToTorus : diagonalChain U B ⟶ formationChain (torusF U) :=
  formationMap _ _ biprod.fst (B.snd-B.fst : B.pt ⟶ P) (by
    apply biprod.hom_ext'
    · rw [biprod.inl_fst_assoc,← Category.assoc,biprod.inl_desc]
      change U.hom-𝟙 P=(B.inl+U.hom ≫ B.inr) ≫ (B.snd-B.fst)
      simp only [add_comp,comp_sub,Category.assoc,B.inl_snd,B.inl_fst,B.inr_snd,
        B.inr_fst,comp_zero,Category.comp_id]
      abel
    · rw [biprod.inr_fst_assoc,zero_comp,← Category.assoc,biprod.inr_desc]
      change 0=(B.inl+𝟙 P ≫ B.inr) ≫ (B.snd-B.fst)
      simp only [Category.id_comp,add_comp,comp_sub,B.inl_snd,B.inl_fst,B.inr_snd,
        B.inr_fst]
      abel)

def torusToDiagonal : formationChain (torusF U) ⟶ diagonalChain U B :=
  formationMap _ _ (biprod.lift (𝟙 P) (-𝟙 P)) B.inr (by
    change biprod.lift (𝟙 P) (-𝟙 P) ≫ biprod.desc (lagI B U)
      (lagI B (Iso.refl P))=(U.hom-𝟙 P) ≫ B.inr
    rw [biprod.lift_desc]
    change 𝟙 P ≫ (B.inl+U.hom ≫ B.inr)+(-𝟙 P) ≫ (B.inl+𝟙 P ≫ B.inr)=_
    simp only [Category.id_comp,neg_comp,sub_comp]
    abel)

omit [HasZeroObject (Karoubi C)] in
theorem diagonalLeft_zero : (diagonalLeft U B).f 0=𝟙 B.pt := formationMap_zero _ _ _ _ _

omit [HasZeroObject (Karoubi C)] in
theorem diagonalLeft_one : (diagonalLeft U B).f 1=(biprod.inl : P ⟶ P ⊞ P) := formationMap_one _ _ _ _ _

omit [HasZeroObject (Karoubi C)] in
theorem diagonalRight_zero : (diagonalRight U B).f 0=𝟙 B.pt := formationMap_zero _ _ _ _ _

omit [HasZeroObject (Karoubi C)] in
theorem diagonalRight_one : (diagonalRight U B).f 1=(biprod.inr : P ⟶ P ⊞ P) := formationMap_one _ _ _ _ _

omit [HasZeroObject (Karoubi C)] in
theorem diagonalToTorus_zero : (diagonalToTorus U B).f 0=(B.snd-B.fst : B.pt ⟶ P) := formationMap_zero _ _ _ _ _

omit [HasZeroObject (Karoubi C)] in
theorem diagonalToTorus_one : (diagonalToTorus U B).f 1=(biprod.fst : P ⊞ P ⟶ P) := formationMap_one _ _ _ _ _

omit [HasZeroObject (Karoubi C)] in
theorem torusToDiagonal_zero : (torusToDiagonal U B).f 0=B.inr := formationMap_zero _ _ _ _ _

omit [HasZeroObject (Karoubi C)] in
theorem torusToDiagonal_one : (torusToDiagonal U B).f 1=biprod.lift (𝟙 P) (-𝟙 P) := formationMap_one _ _ _ _ _

omit [HasZeroObject (Karoubi C)] in
theorem torusToDiagonal_toTorus : torusToDiagonal U B ≫ diagonalToTorus U B=𝟙 (formationChain (torusF U)) := by
  apply twoTermChainMap_ext (fun _ h₀ h₁ => formationChain_isZero (torusF U) h₀ h₁)
  · change (torusToDiagonal U B).f 0 ≫ (diagonalToTorus U B).f 0=𝟙 P
    refine (congrArg₂ (· ≫ ·) (torusToDiagonal_zero U B) (diagonalToTorus_zero U B)).trans ?_
    change B.inr ≫ (B.snd-B.fst)=𝟙 P
    rw [comp_sub,B.inr_snd,B.inr_fst,sub_zero]
  · change (torusToDiagonal U B).f 1 ≫ (diagonalToTorus U B).f 1=𝟙 P
    refine (congrArg₂ (· ≫ ·) (torusToDiagonal_one U B) (diagonalToTorus_one U B)).trans ?_
    exact biprod.lift_fst _ _

def diagonalHomotopy : (diagonalChain U B).X 0 ⟶ (diagonalChain U B).X 1 :=
  -(B.fst ≫ (biprod.inr : P ⟶ P ⊞ P))

include hB in
omit [HasZeroObject (Karoubi C)] in
theorem diagonalHomotopy_zero :
    (B.snd-B.fst) ≫ B.inr=
      (-(B.fst ≫ (biprod.inr : P ⟶ P ⊞ P))) ≫
        biprod.desc (lagI B U) (lagI B (Iso.refl P))+𝟙 B.pt := by
  rw [neg_comp,Category.assoc,biprod.inr_desc,← hB]
  change _= -(B.fst ≫ (B.inl+𝟙 P ≫ B.inr))+_
  rw [Category.id_comp,comp_add,sub_comp]
  abel

omit [HasZeroObject (Karoubi C)] in
theorem diagonalHomotopy_one :
    (biprod.fst : P ⊞ P ⟶ P) ≫ biprod.lift (𝟙 P) (-𝟙 P)=
      biprod.desc (lagI B U) (lagI B (Iso.refl P)) ≫
        (-(B.fst ≫ (biprod.inr : P ⟶ P ⊞ P)))+𝟙 (P ⊞ P) := by
  apply biprod.hom_ext'
  · rw [biprod.inl_fst_assoc,comp_add,← Category.assoc,biprod.inl_desc,Category.comp_id]
    change _=(B.inl+U.hom ≫ B.inr) ≫ (-(B.fst ≫ (biprod.inr : P ⟶ P ⊞ P)))+biprod.inl
    have h : (B.inl+U.hom ≫ B.inr) ≫ B.fst=𝟙 P := by
      rw [add_comp,Category.assoc,B.inl_fst,B.inr_fst,comp_zero,add_zero]
    rw [comp_neg,← Category.assoc,h,Category.id_comp]
    apply biprod.hom_ext
    · simp only [biprod.lift_fst,add_comp,neg_comp,biprod.inr_fst,neg_zero,zero_add,biprod.inl_fst]
    · simp only [biprod.lift_snd,add_comp,neg_comp,biprod.inr_snd,biprod.inl_snd,add_zero]
  · rw [biprod.inr_fst_assoc,zero_comp,comp_add,← Category.assoc,biprod.inr_desc,Category.comp_id]
    change 0=(B.inl+𝟙 P ≫ B.inr) ≫ (-(B.fst ≫ (biprod.inr : P ⟶ P ⊞ P)))+biprod.inr
    have h : (B.inl+𝟙 P ≫ B.inr) ≫ B.fst=𝟙 P := by
      rw [add_comp,Category.assoc,B.inl_fst,B.inr_fst,comp_zero,add_zero]
    rw [comp_neg,← Category.assoc,h,Category.id_comp,neg_add_cancel]

def diagonalEquivalence (hB : B.fst ≫ B.inl+B.snd ≫ B.inr=𝟙 B.pt) : HomotopyEquiv (diagonalChain U B) (formationChain (torusF U)) where
  hom := diagonalToTorus U B
  inv := torusToDiagonal U B
  homotopyHomInvId := by
    have h : (diagonalChain U B).d 1 0=
        biprod.desc (lagI B U) (lagI B (Iso.refl P)) :=
      formationChain_d _
    refine twoTermHomotopy (fun _ h₀ h₁ => formationChain_isZero _ h₀ h₁) _ _ (diagonalHomotopy U B) ?_ ?_
    · refine (congrArg₂ (· ≫ ·) (diagonalToTorus_zero U B) (torusToDiagonal_zero U B)).trans
        ((diagonalHomotopy_zero U B hB).trans ?_)
      exact (congrArg (fun t : P ⊞ P ⟶ B.pt => (-(B.fst ≫
        (biprod.inr : P ⟶ P ⊞ P))) ≫ t+𝟙 B.pt) h).symm
    · refine (congrArg₂ (· ≫ ·) (diagonalToTorus_one U B) (torusToDiagonal_one U B)).trans
        ((diagonalHomotopy_one U B).trans ?_)
      exact (congrArg (fun t : P ⊞ P ⟶ B.pt => t ≫ (-(B.fst ≫
        (biprod.inr : P ⟶ P ⊞ P)))+𝟙 (P ⊞ P)) h).symm
  homotopyInvHomId := Homotopy.ofEq (torusToDiagonal_toTorus U B)

theorem diagonal_compatible :
    lagInclusion B U ≫ diagonalLeft U B=
      lagInclusion B (Iso.refl P) ≫ diagonalRight U B := by
  apply twoTermChainMap_ext (fun i h _ => zeroDegreeChain_isZero B.pt h)
  · change (lagInclusion B U).f 0 ≫ (diagonalLeft U B).f 0=
      (lagInclusion B (Iso.refl P)).f 0 ≫ (diagonalRight U B).f 0
    exact (congrArg₂ (· ≫ ·) (lagInclusion_zero B U) (diagonalLeft_zero U B)).trans
      (congrArg₂ (· ≫ ·) (lagInclusion_zero B (Iso.refl P)) (diagonalRight_zero U B)).symm
  · exact (zeroDegreeChain_isZero B.pt one_ne_zero).eq_of_src _ _

variable {T : ProjectiveChain (C:=C)}
  (t₀ : formationChain (lagI B U) ⟶ T)
  (t₁ : formationChain (lagI B (Iso.refl P)) ⟶ T)
  (ht : lagInclusion B U ≫ t₀=lagInclusion B (Iso.refl P) ≫ t₁)

include ht in
theorem diagonal_zero : t₀.f 0=t₁.f 0 := by
  have h := congrArg (fun t => t.f 0) ht
  change (lagInclusion B U).f 0 ≫ t₀.f 0=
    (lagInclusion B (Iso.refl P)).f 0 ≫ t₁.f 0 at h
  rw [lagInclusion_zero,lagInclusion_zero] at h
  exact (Category.id_comp _).symm.trans (h.trans (Category.id_comp _))

def diagonalDesc : diagonalChain U B ⟶ T :=
  twoTermDesc (fun _ h₀ h₁ => formationChain_isZero _ h₀ h₁) (t₀.f 0) (biprod.desc (t₀.f 1) (t₁.f 1)) (by
    have h₀ : t₀.f 1 ≫ T.d 1 0=lagI B U ≫ t₀.f 0 :=
      (t₀.comm 1 0).trans (congrArg (· ≫ t₀.f 0) (formationChain_d _))
    have h₁ : t₁.f 1 ≫ T.d 1 0=lagI B (Iso.refl P) ≫ t₁.f 0 :=
      (t₁.comm 1 0).trans (congrArg (· ≫ t₁.f 0) (formationChain_d _))
    rw [← diagonal_zero U B t₀ t₁ ht] at h₁
    change biprod.desc (t₀.f 1) (t₁.f 1) ≫ T.d 1 0=(diagonalChain U B).d 1 0 ≫ t₀.f 0
    refine Eq.trans ?_ (congrArg (· ≫ t₀.f 0) (formationChain_d
      (biprod.desc (lagI B U) (lagI B (Iso.refl P))))).symm
    change biprod.desc (t₀.f 1) (t₁.f 1) ≫ T.d 1 0=
      biprod.desc (lagI B U) (lagI B (Iso.refl P)) ≫ t₀.f 0
    apply biprod.hom_ext'
    · rw [biprod.inl_desc_assoc]
      exact h₀.trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (biprod.inl_desc _ _))).symm
    · rw [biprod.inr_desc_assoc]
      exact h₁.trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (biprod.inr_desc _ _))).symm) (by
    refine (t₀.comm 0 (-1)).trans ?_
    have z : (formationChain (lagI B U)).d 0 (-1)=0 :=
      (formationChain_isZero _ (by decide) (by decide)).eq_of_tgt _ _
    exact (congrArg (· ≫ t₀.f (-1)) z).trans zero_comp)

theorem diagonalDesc_zero : (diagonalDesc U B t₀ t₁ ht).f 0=t₀.f 0 :=
  twoTermComponentMap_zero (X:=diagonalChain U B) (Y:=T) (t₀.f 0) (biprod.desc (t₀.f 1) (t₁.f 1))

theorem diagonalDesc_one : (diagonalDesc U B t₀ t₁ ht).f 1=biprod.desc (t₀.f 1) (t₁.f 1) :=
  twoTermComponentMap_one (X:=diagonalChain U B) (Y:=T) (t₀.f 0) (biprod.desc (t₀.f 1) (t₁.f 1))

theorem diagonalLeft_desc : diagonalLeft U B ≫ diagonalDesc U B t₀ t₁ ht=t₀ := by
  apply twoTermChainMap_ext (fun _ h₀ h₁ => formationChain_isZero _ h₀ h₁)
  · change (diagonalLeft U B).f 0 ≫ (diagonalDesc U B t₀ t₁ ht).f 0=t₀.f 0
    refine (congrArg₂ (· ≫ ·) (diagonalLeft_zero U B) (diagonalDesc_zero U B t₀ t₁ ht)).trans ?_
    exact Category.id_comp _
  · change (diagonalLeft U B).f 1 ≫ (diagonalDesc U B t₀ t₁ ht).f 1=t₀.f 1
    refine (congrArg₂ (· ≫ ·) (diagonalLeft_one U B) (diagonalDesc_one U B t₀ t₁ ht)).trans ?_
    exact biprod.inl_desc _ _

theorem diagonalRight_desc : diagonalRight U B ≫ diagonalDesc U B t₀ t₁ ht=t₁ := by
  apply twoTermChainMap_ext (fun _ h₀ h₁ => formationChain_isZero _ h₀ h₁)
  · change (diagonalRight U B).f 0 ≫ (diagonalDesc U B t₀ t₁ ht).f 0=t₁.f 0
    refine (congrArg₂ (· ≫ ·) (diagonalRight_zero U B) (diagonalDesc_zero U B t₀ t₁ ht)).trans ?_
    exact (Category.id_comp _).trans (diagonal_zero U B t₀ t₁ ht)
  · change (diagonalRight U B).f 1 ≫ (diagonalDesc U B t₀ t₁ ht).f 1=t₁.f 1
    refine (congrArg₂ (· ≫ ·) (diagonalRight_one U B) (diagonalDesc_one U B t₀ t₁ ht)).trans ?_
    exact biprod.inr_desc _ _

theorem diagonal_unique (m : diagonalChain U B ⟶ T) (h₀ : diagonalLeft U B ≫ m=t₀)
    (h₁ : diagonalRight U B ≫ m=t₁) : m=diagonalDesc U B t₀ t₁ ht := by
  have l : diagonalLeft U B ≫ m=diagonalLeft U B ≫ diagonalDesc U B t₀ t₁ ht :=
    h₀.trans (diagonalLeft_desc U B t₀ t₁ ht).symm
  have r : diagonalRight U B ≫ m=diagonalRight U B ≫ diagonalDesc U B t₀ t₁ ht :=
    h₁.trans (diagonalRight_desc U B t₀ t₁ ht).symm
  apply twoTermChainMap_ext (fun _ h₀ h₁ => formationChain_isZero _ h₀ h₁)
  · have h := congrArg (fun t => t.f 0) l
    change (diagonalLeft U B).f 0 ≫ m.f 0=(diagonalLeft U B).f 0 ≫ (diagonalDesc U B t₀ t₁ ht).f 0 at h
    rw [diagonalLeft_zero] at h
    exact (Category.id_comp _).symm.trans (h.trans (Category.id_comp _))
  · change (m.f 1 : P ⊞ P ⟶ T.X 1)=(diagonalDesc U B t₀ t₁ ht).f 1
    apply biprod.hom_ext'
    · have h := congrArg (fun t => t.f 1) l
      change (diagonalLeft U B).f 1 ≫ m.f 1=(diagonalLeft U B).f 1 ≫ (diagonalDesc U B t₀ t₁ ht).f 1 at h
      rw [diagonalLeft_one] at h
      exact h
    · have h := congrArg (fun t => t.f 1) r
      change (diagonalRight U B).f 1 ≫ m.f 1=(diagonalRight U B).f 1 ≫ (diagonalDesc U B t₀ t₁ ht).f 1 at h
      rw [diagonalRight_one] at h
      exact h

end Union

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem torus_bottom {P : Karoubi C} (B : BinaryBicone P P) (J : projectiveDualObj e P ≅ P) (U : P ≅ P) :
    lagBottom e B J U ≫ (B.snd-B.fst)=torusB e J U := by
  change (-(J.hom ≫ (B.inl-U.hom ≫ B.inr))) ≫ (B.snd-B.fst)=J.hom ≫ (U.hom+𝟙 P)
  rw [neg_comp,Category.assoc,← comp_neg]
  refine congrArg (J.hom ≫ ·) ?_
  simp only [sub_comp,comp_sub,Category.assoc,B.inl_snd,B.inl_fst,B.inr_snd,B.inr_fst,
    comp_zero,Category.comp_id,zero_sub,sub_zero]
  abel

omit [HasZeroObject (Karoubi C)] in
theorem diagonal_structure {P : Karoubi C} (B : BinaryBicone P P) (J : projectiveDualObj e P ≅ P) (U : P ≅ P) :
    quasiSymmetricPush e (diagonalLeft U B ≫ diagonalToTorus U B) 1
        (formationPairing e (lagI B U) (lagBottom e B J U),fun _ => 0)-
      quasiSymmetricPush e (diagonalRight U B ≫ diagonalToTorus U B) 1
        (formationPairing e (lagI B (Iso.refl P))
          (lagBottom e B J (Iso.refl P)),fun _ => 0)=
      (formationPairing e (torusF U) (torusB e J U),fun _ => 0) := by
  refine Prod.ext ?_ (funext fun s => ?_)
  swap
  · change pushPairing e (diagonalLeft U B ≫ diagonalToTorus U B) _ 0-
      pushPairing e (diagonalRight U B ≫ diagonalToTorus U B) _ 0=0
    rw [map_zero,map_zero,sub_zero]
  have l₀ : (diagonalLeft U B ≫ diagonalToTorus U B).f 0=(B.snd-B.fst : B.pt ⟶ P) :=
    (congrArg₂ (· ≫ ·) (diagonalLeft_zero U B) (diagonalToTorus_zero U B)).trans (Category.id_comp _)
  have r₀ : (diagonalRight U B ≫ diagonalToTorus U B).f 0=(B.snd-B.fst : B.pt ⟶ P) :=
    (congrArg₂ (· ≫ ·) (diagonalRight_zero U B) (diagonalToTorus_zero U B)).trans (Category.id_comp _)
  have l₁ : (diagonalLeft U B ≫ diagonalToTorus U B).f 1=𝟙 P :=
    (congrArg₂ (· ≫ ·) (diagonalLeft_one U B) (diagonalToTorus_one U B)).trans biprod.inl_fst
  have r₁ : (diagonalRight U B ≫ diagonalToTorus U B).f 1=0 :=
    (congrArg₂ (· ≫ ·) (diagonalRight_one U B) (diagonalToTorus_one U B)).trans biprod.inr_fst
  apply twoTermPairing_ext e (fun _ h₀ h₁ => formationChain_isZero (torusF U) h₀ h₁)
  · change projectiveAdjoint e ((diagonalLeft U B ≫ diagonalToTorus U B).f 0) ≫
        formationPairing e (lagI B U) (lagBottom e B J U) ⟨(0,1),rfl⟩ ≫
          (diagonalLeft U B ≫ diagonalToTorus U B).f 1-
      projectiveAdjoint e ((diagonalRight U B ≫ diagonalToTorus U B).f 0) ≫
        formationPairing e (lagI B (Iso.refl P))
          (lagBottom e B J (Iso.refl P)) ⟨(0,1),rfl⟩ ≫
          (diagonalRight U B ≫ diagonalToTorus U B).f 1=
      formationPairing e (torusF U) (torusB e J U) ⟨(0,1),rfl⟩
    rw [formationPairing_zero_one,formationPairing_zero_one,formationPairing_zero_one]
    have a : projectiveAdjoint e (B.snd-B.fst : B.pt ⟶ P) ≫
          pairingTranspose e (lagBottom e B J U) ≫ 𝟙 P-
        projectiveAdjoint e (B.snd-B.fst : B.pt ⟶ P) ≫
          pairingTranspose e (lagBottom e B J (Iso.refl P)) ≫ (0 : P ⟶ P)=
            pairingTranspose e (torusB e J U) := by
      rw [comp_zero,comp_zero,sub_zero,← torus_bottom e B J U,pairingTranspose_comp]
      exact congrArg (projectiveAdjoint e (B.snd-B.fst : B.pt ⟶ P) ≫ ·) (Category.comp_id _)
    refine (congrArg₂ (· - ·) (congrArg₂ (fun (a : B.pt ⟶ P) (b : P ⟶ P) => projectiveAdjoint e a ≫
          pairingTranspose e (lagBottom e B J U) ≫ b) l₀ l₁)
      (congrArg₂ (fun (a : B.pt ⟶ P) (b : P ⟶ P) => projectiveAdjoint e a ≫
          pairingTranspose e (lagBottom e B J (Iso.refl P)) ≫ b) r₀ r₁)).trans a
  · change projectiveAdjoint e ((diagonalLeft U B ≫ diagonalToTorus U B).f 1) ≫
        formationPairing e (lagI B U) (lagBottom e B J U) ⟨(1,0),rfl⟩ ≫
          (diagonalLeft U B ≫ diagonalToTorus U B).f 0-
      projectiveAdjoint e ((diagonalRight U B ≫ diagonalToTorus U B).f 1) ≫
        formationPairing e (lagI B (Iso.refl P))
          (lagBottom e B J (Iso.refl P)) ⟨(1,0),rfl⟩ ≫
          (diagonalRight U B ≫ diagonalToTorus U B).f 0=
      formationPairing e (torusF U) (torusB e J U) ⟨(1,0),rfl⟩
    rw [formationPairing_one_zero,formationPairing_one_zero,formationPairing_one_zero]
    have a : projectiveAdjoint e (𝟙 P) ≫ lagBottom e B J U ≫
          (B.snd-B.fst : B.pt ⟶ P)-
        projectiveAdjoint e (0 : P ⟶ P) ≫ lagBottom e B J (Iso.refl P) ≫
          (B.snd-B.fst : B.pt ⟶ P)=torusB e J U := by
      rw [projectiveAdjoint_zero,zero_comp,sub_zero,projectiveAdjoint_id,← torus_bottom e B J U]
      exact Category.id_comp _
    exact (congrArg₂ (· - ·) (congrArg₂ (fun (a : P ⟶ P) (b : B.pt ⟶ P) => projectiveAdjoint e a ≫
          lagBottom e B J U ≫ b) l₁ l₀)
      (congrArg₂ (fun (a : P ⟶ P) (b : B.pt ⟶ P) => projectiveAdjoint e a ≫
          lagBottom e B J (Iso.refl P) ≫ b) r₁ r₀)).trans a

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem eqToHom_heq {X Y Y' Z : ProjectiveChain (C:=C)} (h : X=Y) (h' : X=Y') (f : Y ⟶ Z) (g : Y' ⟶ Z)
    (hfg : HEq f g) : eqToHom h ≫ f=eqToHom h' ≫ g := by
  subst Y Y'
  obtain rfl := eq_of_heq hfg
  rfl

theorem heq_square {D : Type*} [Category D] {X X' Y Y' L LV : D} (f : X ⟶ Y) (g : X' ⟶ Y')
    (h : HEq f g) (hX : X=X') (hY : Y=Y') (t : Y' ⟶ L) (a : X' ⟶ LV) (j : LV ⟶ L) (m : g ≫ t=a ≫ j) :
    f ≫ eqToHom hY ≫ t=eqToHom hX ≫ a ≫ j := by
  subst X' Y'
  obtain rfl := eq_of_heq h
  rw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.id_comp]
  exact m

theorem iso_inclusion {D : Type*} [Category D] {V F L LV T : D} (a : V ⟶ F) (h : F≅L) (hV : V≅LV) (j : LV ⟶ L)
    (m : a ≫ h.hom=hV.hom ≫ j) (s : F ⟶ T) (t : V ⟶ T) (n : a ≫ s=t) : j ≫ h.inv ≫ s=hV.inv ≫ t := by
  rw [← cancel_epi hV.hom,hV.hom_inv_id_assoc,← Category.assoc,← m,Category.assoc,h.hom_inv_id_assoc,n]

theorem iso_fac {D : Type*} [Category D] {F L Y T : D} (h : F≅L) (r : L ⟶ Y) (m : Y ⟶ T) (s : F ⟶ T)
    (q : r ≫ m=h.inv ≫ s) : (h.hom ≫ r) ≫ m=s := by
  rw [Category.assoc,q,h.hom_inv_id_assoc]

theorem iso_unfac {D : Type*} [Category D] {F L Y T : D} (h : F≅L) (r : L ⟶ Y) (m : Y ⟶ T) (s : F ⟶ T)
    (q : (h.hom ≫ r) ≫ m=s) : r ≫ m=h.inv ≫ s := by
  rw [← q,Category.assoc,h.inv_hom_id_assoc]

theorem cylinderUnion_class (H : ProjectiveHomUniqueHalf (C:=C)) {P : Karoubi C}
    (B : BinaryBicone P P) (hB : B.fst ≫ B.inl+B.snd ≫ B.inr=𝟙 B.pt)
    (J : projectiveDualObj e P ≅ P) (hJ : pairingTranspose e J.hom=J.hom)
    (U : P ≅ P) (hU : projectiveAdjoint e U.hom ≫ J.hom ≫ U.hom=J.hom)
    (σ : e.ProjectiveAd 0 (⟨2⟩ : SemiSimplexCategory)) (Bc : SymmetricPoincareComplex e 1)
    (hBc : σ.val.chain.obj (faceObj 2)=Bc.chain)
    (pB : HEq (σ.val.pairing (faceObj 2)) (quasiOfSymmetric e Bc.structureData))
    (E₀ E₁ : e.ProjectiveAdData 0 (⟨1⟩ : SemiSimplexCategory))
    (s₀ : σ.val.restrict e (semiSimplexFace (0 : Fin 3))=E₀)
    (s₁ : σ.val.restrict e (semiSimplexFace (1 : Fin 3))=E₁)
    (F₀ : CylinderFace e B J U E₀) (F₁ : CylinderFace e B J (Iso.refl P) E₁)
    (ha : HEq F₀.apex.hom F₁.apex.hom) :
    (torusFormation e H J U hJ hU).lClass+symmetricLClass e Bc=0 := by
  have o (i : Fin 3) : (Over.map (semiSimplexFace i)).obj (projectiveAdTop (⟨1⟩ : SemiSimplexCategory))=
      faceObj i := congrArg CategoryTheory.Over.mk (Category.id_comp _)
  have hsquare : semiSimplexFace (0 : Fin 2) ≫ semiSimplexFace (1 : Fin 3)=
      semiSimplexFace (0 : Fin 2) ≫ semiSimplexFace (0 : Fin 3) := by
    apply SemiSimplexCategory.hom_ext
    rw [SemiSimplexCategory.homEquiv_comp,SemiSimplexCategory.homEquiv_comp]
    apply DFunLike.ext
    intro x
    change SemiSimplexCategory.homEquiv (semiSimplexFace (1 : Fin 3))
        (SemiSimplexCategory.homEquiv (semiSimplexFace (0 : Fin 2)) x)=
      SemiSimplexCategory.homEquiv (semiSimplexFace (0 : Fin 3))
        (SemiSimplexCategory.homEquiv (semiSimplexFace (0 : Fin 2)) x)
    rw [face_apply,face_apply,face_apply]
    obtain rfl : x=0 := Fin.fin_one_eq_zero x
    rfl
  have v₀ : (Over.map (semiSimplexFace (0 : Fin 3))).obj (edgeFacet 0).obj=apexObj := rfl
  have v₁ : (Over.map (semiSimplexFace (1 : Fin 3))).obj (edgeFacet 0).obj=apexObj :=
    congrArg CategoryTheory.Over.mk hsquare
  have r₀ := restrictFace_obj e σ.val 0 _ s₀ (o 0)
  have r₁ := restrictFace_obj e σ.val 1 _ s₁ (o 1)
  have rV := restrictFace_obj e σ.val 0 _ s₀ v₀
  let h₀ : σ.val.chain.obj (faceObj 0) ≅ formationChain (lagI B U) := eqToIso r₀ ≪≫ F₀.top
  let h₁ : σ.val.chain.obj (faceObj 1) ≅ formationChain (lagI B (Iso.refl P)) := eqToIso r₁ ≪≫ F₁.top
  let hV : σ.val.chain.obj apexObj ≅ zeroDegreeChain B.pt := eqToIso rV ≪≫ F₀.apex
  have rV₁ := restrictFace_obj e σ.val 1 _ s₁ v₁
  have hV₁ : hV.hom=eqToHom rV₁ ≫ F₁.apex.hom := eqToHom_heq rV rV₁ _ _ ha
  have m (i : Fin 3) (V : P ≅ P) (E : e.ProjectiveAdData 0 (⟨1⟩ : SemiSimplexCategory))
      (r : σ.val.restrict e (semiSimplexFace i)=E) (F : CylinderFace e B J V E)
      (v : (Over.map (semiSimplexFace i)).obj (edgeFacet 0).obj=apexObj) (b : apexObj ⟶ faceObj i) :
      σ.val.chain.map b ≫ eqToHom (restrictFace_obj e σ.val i _ r (o i)) ≫ F.top.hom=
        eqToHom (restrictFace_obj e σ.val i _ r v) ≫ F.apex.hom ≫ lagInclusion B V := by
    exact heq_square _ _ (restrictFace_map e σ.val i _ r (projectiveAdTopInclusion (edgeFacet 0).obj) v (o i) b)
      (restrictFace_obj e σ.val i _ r v) (restrictFace_obj e σ.val i _ r (o i)) _ _ _ F.inclusion
  have p (i : Fin 3) (V : P ≅ P) (E : e.ProjectiveAdData 0 (⟨1⟩ : SemiSimplexCategory))
      (r : σ.val.restrict e (semiSimplexFace i)=E) (F : CylinderFace e B J V E) :
      quasiSymmetricPush e (eqToHom (restrictFace_obj e σ.val i _ r (o i)) ≫ F.top.hom) 1
          (σ.val.pairing (faceObj i))=
        ((formationPairing e (lagI B V) (lagBottom e B J V),
          fun _ => 0) : QuasiSymmetricStructure e (formationChain (lagI B V)) 1) :=
    (push_eqToHom e (restrictFace_obj e σ.val i _ r (o i)) _ _ _
      (restrictFace_pairing e σ.val i _ r (o i)) F.top.hom).trans F.pairing
  have m₀ (a : apexObj ⟶ faceObj 0) : σ.val.chain.map a ≫ h₀.hom=hV.hom ≫ lagInclusion B U :=
    (m 0 U _ s₀ F₀ v₀ a).trans (Category.assoc _ _ _).symm
  have m₁ (a : apexObj ⟶ faceObj 1) : σ.val.chain.map a ≫ h₁.hom=hV.hom ≫ lagInclusion B (Iso.refl P) :=
    (m 1 _ _ s₁ F₁ v₁ a).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ lagInclusion B (Iso.refl P)) hV₁.symm))
  have vertices (E : CategoryTheory.Over (⟨2⟩ : SemiSimplexCategory)) (hE : E.left.len=0)
      (avoid : ∀ x, SemiSimplexCategory.homEquiv E.hom x ≠ 2) : IsZero (σ.val.chain.obj E) := by
    have zero (i : Fin 3) (V : P ≅ P) (E' : e.ProjectiveAdData 0 (⟨1⟩ : SemiSimplexCategory))
        (r : σ.val.restrict e (semiSimplexFace i)=E') (F : CylinderFace e B J V E')
        (v : (Over.map (semiSimplexFace i)).obj (edgeFacet 1).obj=E) : IsZero (σ.val.chain.obj E) := by
      rw [restrictFace_obj e σ.val i _ r v]
      exact F.zero
    rcases E with ⟨⟨n⟩,u,g⟩
    obtain rfl : n=0 := hE
    cases u
    have key (x : Fin 3) (hx : SemiSimplexCategory.homEquiv g (0 : Fin 1)=x) (i : Fin 3)
        (hi : i.succAbove 0=x) : semiSimplexFace (1 : Fin 2) ≫ semiSimplexFace i=g := by
      apply SemiSimplexCategory.hom_ext
      rw [SemiSimplexCategory.homEquiv_comp]
      apply DFunLike.ext
      intro y
      change SemiSimplexCategory.homEquiv (semiSimplexFace i)
          (SemiSimplexCategory.homEquiv (semiSimplexFace (1 : Fin 2)) y)=SemiSimplexCategory.homEquiv g y
      rw [face_apply,face_apply]
      obtain rfl : y=0 := Fin.fin_one_eq_zero y
      exact hi.trans hx.symm
    have cases3 (x : Fin 3) (hx : x ≠ 2) : x=0 ∨ x=1 := by omega
    rcases cases3 _ (avoid (0 : Fin 1)) with h|h
    · exact zero 1 _ _ s₁ F₁ (congrArg CategoryTheory.Over.mk (key 0 h 1 rfl))
    · exact zero 0 U _ s₀ F₀ (congrArg CategoryTheory.Over.mk (key 1 h 0 rfl))
  have top : projectiveAdTopPoincare e σ.val := by
    have t := σ.property.2.2 (⟨2⟩ : SemiSimplexCategory) (𝟙 _)
    rwa [ProjectiveAdData.restrict_id] at t
  obtain ⟨c,hc,hcB,_,q,hBoundary,_,hND⟩ := top
  have compat (a : apexObj ⟶ faceObj 0) (b : apexObj ⟶ faceObj 1) :
      σ.val.chain.map a ≫ (h₀.hom ≫ diagonalLeft U B ≫ binaryChainInl (diagonalChain U B) Bc.chain)=
        σ.val.chain.map b ≫ (h₁.hom ≫ diagonalRight U B ≫ binaryChainInl (diagonalChain U B) Bc.chain) := by
    rw [← Category.assoc,← Category.assoc (σ.val.chain.map b),m₀,m₁,Category.assoc,Category.assoc,
      ← Category.assoc (lagInclusion B U),← Category.assoc (lagInclusion B (Iso.refl P)),diagonal_compatible]
  let leg (i : Fin 3) : σ.val.chain.obj (faceObj i) ⟶ binaryChain (diagonalChain U B) Bc.chain :=
    match i with
    | 0 => h₀.hom ≫ diagonalLeft U B ≫ binaryChainInl _ _
    | 1 => h₁.hom ≫ diagonalRight U B ≫ binaryChainInl _ _
    | 2 => eqToHom hBc ≫ binaryChainInr _ _
  let K := triangleCocone σ.val leg vertices compat
  have face (i : Fin 3) : K.ι.app (faceProper i)=leg i := triangleCocone_face σ.val leg vertices compat i
  let V : (properSimplexFaces (⟨2⟩ : SemiSimplexCategory)).FullSubcategory :=
    ⟨apexObj,show 0 < 2 by decide⟩
  let a₀ : apexObj ⟶ faceObj 0 := Over.homMk (semiSimplexFace (0 : Fin 2)) rfl
  let a₁ : apexObj ⟶ faceObj 1 := Over.homMk (semiSimplexFace (0 : Fin 2)) hsquare
  let b₀ : V ⟶ faceProper 0 := ObjectProperty.homMk a₀
  let b₁ : V ⟶ faceProper 1 := ObjectProperty.homMk a₁
  have hK : IsColimit K := by
    have mk (s : Cocone (projectiveAdBoundaryDiagram e σ.val)) :
        ∃ n : binaryChain (diagonalChain U B) Bc.chain ⟶ s.pt,
          (∀ i, leg i ≫ n=s.ι.app (faceProper i)) ∧
          ∀ n' : binaryChain (diagonalChain U B) Bc.chain ⟶ s.pt,
            (∀ i, leg i ≫ n'=s.ι.app (faceProper i)) → n'=n := by
      have n₀ : σ.val.chain.map a₀ ≫ s.ι.app (faceProper 0)=s.ι.app V :=
        (s.ι.naturality b₀).trans (Category.comp_id _)
      have n₁ : σ.val.chain.map a₁ ≫ s.ι.app (faceProper 1)=s.ι.app V :=
        (s.ι.naturality b₁).trans (Category.comp_id _)
      let t₀ : formationChain (lagI B U) ⟶ s.pt := h₀.inv ≫ s.ι.app (faceProper 0)
      let t₁ : formationChain (lagI B (Iso.refl P)) ⟶ s.pt := h₁.inv ≫ s.ι.app (faceProper 1)
      let tV : zeroDegreeChain B.pt ⟶ s.pt := hV.inv ≫ s.ι.app V
      have c₀ : lagInclusion B U ≫ t₀=tV := iso_inclusion _ h₀ hV _ (m₀ a₀) _ _ n₀
      have c₁ : lagInclusion B (Iso.refl P) ≫ t₁=tV := iso_inclusion _ h₁ hV _ (m₁ a₁) _ _ n₁
      have ht := c₀.trans c₁.symm
      let tB : Bc.chain ⟶ s.pt := eqToHom hBc.symm ≫ s.ι.app (faceProper 2)
      refine ⟨binaryChainDesc (diagonalDesc U B t₀ t₁ ht) tB,fun i => ?_,fun n' hn => ?_⟩
      · fin_cases i
        · refine iso_fac h₀ _ _ _ ?_
          rw [Category.assoc,binaryChainInl_desc,diagonalLeft_desc]
          rfl
        · refine iso_fac h₁ _ _ _ ?_
          rw [Category.assoc,binaryChainInl_desc,diagonalRight_desc]
          rfl
        · refine transport_fac hBc _ _ _ ?_
          exact binaryChainInr_desc _ _
      · have e₀ : diagonalLeft U B ≫ binaryChainInl _ _ ≫ n'=t₀ :=
          (Category.assoc _ _ _).symm.trans (iso_unfac h₀ _ _ _ (hn 0))
        have e₁ : diagonalRight U B ≫ binaryChainInl _ _ ≫ n'=t₁ :=
          (Category.assoc _ _ _).symm.trans (iso_unfac h₁ _ _ _ (hn 1))
        have eB : binaryChainInr _ _ ≫ n'=tB := transport_unfac hBc _ _ _ (hn 2)
        have es := diagonal_unique U B t₀ t₁ ht _ e₀ e₁
        calc n'=(binaryChainFst _ _ ≫ binaryChainInl _ _+binaryChainSnd _ _ ≫ binaryChainInr _ _) ≫ n' := by
              rw [binaryChain_total,Category.id_comp]
          _=binaryChainDesc (diagonalDesc U B t₀ t₁ ht) tB := by
              rw [add_comp,Category.assoc,Category.assoc,es,eB]
              rfl
    have every (s : Cocone (projectiveAdBoundaryDiagram e σ.val))
        (n : binaryChain (diagonalChain U B) Bc.chain ⟶ s.pt)
        (hn : ∀ i, leg i ≫ n=s.ι.app (faceProper i))
        (E : (properSimplexFaces (⟨2⟩ : SemiSimplexCategory)).FullSubcategory) :
        K.ι.app E ≫ n=s.ι.app E := by
      let b : E ⟶ faceProper (legIndex E) := ObjectProperty.homMk (legHom E)
      have hb := (s.ι.naturality b).trans (Category.comp_id _)
      change (σ.val.chain.map (legHom E) ≫ leg (legIndex E)) ≫ n=s.ι.app E
      rw [Category.assoc,hn]
      exact hb
    refine IsColimit.mk (fun s => (mk s).choose) (fun s E => ?_) (fun s n hn => ?_)
    · exact every s _ (mk s).choose_spec.1 E
    · refine (mk s).choose_spec.2 n (fun i => ?_)
      rw [← face i]
      exact hn (faceProper i)
  let u := hK.coconePointUniqueUpToIso hc
  let T := (torusFormation e H J U hJ hU).complex
  let Φ := binaryEquivalence (diagonalEquivalence U B hB) Bc.chain
  let ε : HomotopyEquiv c.pt (binaryChain (formationChain (torusF U)) Bc.chain) :=
    (HomotopyEquiv.ofIso u.symm).trans Φ
  let κ (i : Fin 3) : σ.val.chain.obj (faceObj i) ⟶ c.pt := c.ι.app (faceProper i)
  have legs (i : Fin 3) : κ i ≫ ε.hom=leg i ≫ Φ.hom := by
    have h : κ i ≫ u.inv=leg i :=
      (hK.comp_coconePointUniqueUpToIso_inv hc (faceProper i)).trans (face i)
    exact (Category.assoc _ _ _).symm.trans (congrArg (fun f => f ≫ Φ.hom) h)
  have term (i : Fin 3) : quasiSymmetricPush e ε.hom 1 (quasiSymmetricPush e (κ i) 1
        (σ.val.pairing (faceObj i)))=quasiSymmetricPush e (leg i ≫ Φ.hom) 1 (σ.val.pairing (faceObj i)) := by
    refine (quasiSymmetricPush_comp e _ _ _ _).symm.trans ?_
    exact congrArg (fun f => quasiSymmetricPush e f 1 (σ.val.pairing (faceObj i))) (legs i)
  have inl (X : ProjectiveChain (C:=C)) (a : X ⟶ diagonalChain U B) :
      (a ≫ binaryChainInl (diagonalChain U B) Bc.chain) ≫ Φ.hom=
        (a ≫ diagonalToTorus U B) ≫ binaryChainInl (formationChain (torusF U)) Bc.chain := by
    change (a ≫ binaryChainInl (diagonalChain U B) Bc.chain) ≫
      binaryChainDesc (diagonalToTorus U B ≫ binaryChainInl (formationChain (torusF U)) Bc.chain)
        (binaryChainInr (formationChain (torusF U)) Bc.chain)=_
    rw [Category.assoc,binaryChainInl_desc,Category.assoc]
  have l₀ : leg 0 ≫ Φ.hom=h₀.hom ≫ (diagonalLeft U B ≫ diagonalToTorus U B) ≫ binaryChainInl _ _ :=
    (Category.assoc _ _ _).trans (congrArg (h₀.hom ≫ ·) (inl _ _))
  have l₁ : leg 1 ≫ Φ.hom=h₁.hom ≫ (diagonalRight U B ≫ diagonalToTorus U B) ≫ binaryChainInl _ _ :=
    (Category.assoc _ _ _).trans (congrArg (h₁.hom ≫ ·) (inl _ _))
  have l₂ : leg 2 ≫ Φ.hom=eqToHom hBc ≫ binaryChainInr _ _ := by
    change (eqToHom hBc ≫ binaryChainInr (diagonalChain U B) Bc.chain) ≫
      binaryChainDesc (diagonalToTorus U B ≫ binaryChainInl (formationChain (torusF U)) Bc.chain)
        (binaryChainInr (formationChain (torusF U)) Bc.chain)=_
    rw [Category.assoc,binaryChainInr_desc]
  have faceB : quasiSymmetricPush e (eqToHom hBc) 1 (σ.val.pairing (faceObj 2))=
      quasiOfSymmetric e Bc.structureData := by
    have q := push_eqToHom e hBc 1 _ _ pB (𝟙 Bc.chain)
    rw [Category.comp_id,quasiSymmetricPush_id] at q
    exact q
  have total : pushSymmetricStructure e ε.hom q.boundaryStructure=
      orthogonalSymmetricStructure e T.structureData Bc.structureData := by
    apply quasiOfSymmetric_injective e
    have sum : quasiOfSymmetric e q.boundaryStructure=
        quasiSymmetricPush e (κ 0) 1 (σ.val.pairing (faceObj 0))-
        quasiSymmetricPush e (κ 1) 1 (σ.val.pairing (faceObj 1))+
        quasiSymmetricPush e (κ 2) 1 (σ.val.pairing (faceObj 2)) := by
      refine hBoundary.trans ?_
      unfold projectiveAdBoundaryPairing
      rw [dite_eq_left (show 0 < (⟨2⟩ : SemiSimplexCategory).len by decide)]
      change (∑ i : Fin 3, orientationSign (i.val : ℤ) •
        quasiSymmetricPush e (κ i) 1 (σ.val.pairing (faceObj i)))=_
      rw [Fin.sum_univ_three]
      have t₀ : orientationSign ((0 : Fin 3).val : ℤ)=1 := by decide
      have t₁ : orientationSign ((1 : Fin 3).val : ℤ)= -1 := by decide
      have t₂ : orientationSign ((2 : Fin 3).val : ℤ)=1 := by decide
      rw [t₀,t₁,t₂,one_smul,neg_one_zsmul,one_smul,← sub_eq_add_neg]
    change quasiSymmetricPush e ε.hom 1 (quasiOfSymmetric e q.boundaryStructure)=_
    rw [sum,map_add,map_sub,term,term,term,l₀,l₁,l₂]
    have t₀ := (push_two h₀.hom ((diagonalLeft U B ≫ diagonalToTorus U B) ≫
        binaryChainInl (formationChain (torusF U)) Bc.chain) _ _ (p 0 U _ s₀ F₀)).trans
      (quasiSymmetricPush_comp e _ _ _ _)
    have t₁ := (push_two h₁.hom ((diagonalRight U B ≫ diagonalToTorus U B) ≫
        binaryChainInl (formationChain (torusF U)) Bc.chain) _ _ (p 1 _ _ s₁ F₁)).trans
      (quasiSymmetricPush_comp e _ _ _ _)
    have t₂ := push_two (eqToHom hBc) (binaryChainInr (formationChain (torusF U)) Bc.chain) _ _ faceB
    refine (congrArg₂ (· + ·) (congrArg₂ (· - ·) t₀ t₁) t₂).trans ?_
    rw [← map_sub,diagonal_structure]
    rfl
  let Q := relativePoincarePairOfNondegenerate e q hcB (σ.property.1 _) hND
  let S := orthogonalPoincareComplex e T Bc
  have equivalent : (Q.boundary e).equivalent e S := by
    refine ⟨ε,?_⟩
    change structureHomotopic e (pushSymmetricStructure e ε.hom q.boundaryStructure)
      (orthogonalSymmetricStructure e T.structureData Bc.structureData)
    rw [total]
    exact structureHomotopic_refl _ _
  have zero := symmetricLClass_boundary_zero e Q
  exact (orthogonalPoincareComplex_class e T Bc).symm.trans
    ((symmetricLClass_equivalent e _ _ equivalent).symm.trans zero)

section Stage

omit [HasZeroObject (Karoubi C)] in
theorem cone_face_data (n k : ℤ) (h : k+1=n) (z : ProjectiveChain (C:=C)) (hz : IsZero z)
    (f : e.ProjectiveAd n (coneSimplex ⦋0⦌ₛ))
    (hb : projectiveAdRestriction e (AdditiveAdjoint.coneBase ⦋0⦌ₛ) f=zeroProjectiveAdAt e z hz n ⦋0⦌ₛ)
    (ha : projectiveAdRestriction e (AdditiveAdjoint.coneApex ⦋0⦌ₛ) f=zeroProjectiveAdAt e z hz n ⦋0⦌ₛ) :
    ∃ B : e.ProjectiveAd k ⦋0⦌ₛ,
      f.val.chain.obj (projectiveAdTop (coneSimplex ⦋0⦌ₛ))=B.val.chain.obj (projectiveAdTop ⦋0⦌ₛ) ∧
      HEq (f.val.pairing (projectiveAdTop (coneSimplex ⦋0⦌ₛ))) (B.val.pairing (projectiveAdTop ⦋0⦌ₛ)) ∧
      ∃ A : e.ProjectiveAd (k+1) (coneSimplex ⦋0⦌ₛ), HEq A f ∧ A.val=coneAdDataAt e z hz B.val := by
  subst n
  obtain ⟨B,hB⟩ := coneProjectiveAdAt_of_base_apex e z hz f hb ha
  subst f
  refine ⟨B,?_,?_,_,HEq.rfl,rfl⟩
  · exact (coneAdChainAt_eq e z hz B.val _ (coneTop_property (⟨0⟩ : SemiSimplexCategory))).trans
      (congrArg B.val.chain.obj (coneTop_strip (⟨0⟩ : SemiSimplexCategory)))
  · exact coneAdDataAt_topPairing_heq e _ _ B.val

variable {D : Type} [Category.{0} D] [Preadditive D] (d : AdditiveAdjoint D)

theorem cylinder_filling (e₀ e₁ : stageAd d 0 1)
    (h₀ : projectiveAdRestriction d.matrixAdjointData (semiSimplexFace (0 : Fin 2)) e₀ =
      projectiveAdRestriction d.matrixAdjointData (semiSimplexFace (0 : Fin 2)) e₁)
    (h₁ : projectiveAdRestriction d.matrixAdjointData (semiSimplexFace (1 : Fin 2)) e₀ = stageZero d 0 0)
    (h₂ : projectiveAdRestriction d.matrixAdjointData (semiSimplexFace (1 : Fin 2)) e₁ = stageZero d 0 0) :
    ∃ σ : stageAd d 0 2,
      projectiveAdRestriction d.matrixAdjointData (semiSimplexFace (0 : Fin 3)) σ=e₀ ∧
      projectiveAdRestriction d.matrixAdjointData (semiSimplexFace (1 : Fin 3)) σ=e₁ ∧
      projectiveAdRestriction d.matrixAdjointData (semiSimplexFace (0 : Fin 2))
        (projectiveAdRestriction d.matrixAdjointData (semiSimplexFace (2 : Fin 3)) σ)=stageZero d 0 0 ∧
      projectiveAdRestriction d.matrixAdjointData (semiSimplexFace (1 : Fin 2))
        (projectiveAdRestriction d.matrixAdjointData (semiSimplexFace (2 : Fin 3)) σ)=stageZero d 0 0 := by
  let M := d.matrixAdjointData
  obtain ⟨σ,hσ₀,hσ₁⟩ := stageEdge_filling d 0 e₀ e₁ h₀
  refine ⟨σ,hσ₀,hσ₁,?_,?_⟩
  · have he : semiSimplexFace (0 : Fin 2) ≫ semiSimplexFace (2 : Fin 3)=
        semiSimplexFace (1 : Fin 2) ≫ semiSimplexFace (0 : Fin 3) := by
      apply SemiSimplexCategory.hom_ext
      ext x
      have hx : x=0 := Fin.fin_one_eq_zero x
      subst x
      simp [semiSimplexFace,SemiSimplexCategory.homEquiv_comp,Fin.succAbove,Fin.lt_def]
    rw [projectiveAdRestriction_comp,he,← projectiveAdRestriction_comp,hσ₀,h₁]
  · have he : semiSimplexFace (1 : Fin 2) ≫ semiSimplexFace (2 : Fin 3)=
        semiSimplexFace (1 : Fin 2) ≫ semiSimplexFace (1 : Fin 3) := by
      apply SemiSimplexCategory.hom_ext
      ext x
      have hx : x=0 := Fin.fin_one_eq_zero x
      subst x
      simp [semiSimplexFace,SemiSimplexCategory.homEquiv_comp,Fin.succAbove,Fin.lt_def]
    rw [projectiveAdRestriction_comp,he,← projectiveAdRestriction_comp,hσ₁,h₂]

end Stage

end Novikov.ConeLag
