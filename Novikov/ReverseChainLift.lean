module

public import Novikov.MatrixCoverDualComplex
public import Mathlib.Algebra.Homology.HomotopyCategory

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace Novikov

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]

def reverseChainEmbeddingDown (n : ℤ) : ComplexShape.Embedding (.down ℤ) (.up ℤ) :=
  ComplexShape.Embedding.mk' _ _ (fun i=>n-i) (by intro i j h; change n-i=n-j at h; omega) (by
    intro i j
    change j+1=i ↔ n-i+1=n-j
    omega)

instance reverseChainEmbeddingDown_relIff (n : ℤ) : (reverseChainEmbeddingDown n).IsRelIff where
  rel' i j h := by
    change n-i+1=n-j at h
    change j+1=i
    omega

def reverseExtensionIso (n : ℤ) (X : ChainComplex C ℤ) :
    X.restriction (reverseChainEmbedding n) ≅ X.extend (reverseChainEmbeddingDown n) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => (X.extendXIso (reverseChainEmbeddingDown n)
      (show (reverseChainEmbeddingDown n).f ((reverseChainEmbedding n).f i)=i by
        change n-(n-i)=i; ring)).symm) (by
    intro i j _
    have hi : (reverseChainEmbeddingDown n).f ((reverseChainEmbedding n).f i)=i := by change n-(n-i)=i; ring
    have hj : (reverseChainEmbeddingDown n).f ((reverseChainEmbedding n).f j)=j := by change n-(n-j)=j; ring
    rw [HomologicalComplex.extend_d_eq _ _ hi hj]
    change (X.extendXIso (reverseChainEmbeddingDown n) hi).inv ≫
      (X.extendXIso (reverseChainEmbeddingDown n) hi).hom ≫
        X.d _ _ ≫ (X.extendXIso (reverseChainEmbeddingDown n) hj).inv =
      X.d _ _ ≫ (X.extendXIso (reverseChainEmbeddingDown n) hj).inv
    rw [Iso.inv_hom_id_assoc])

theorem reverseExtensionIso_natural (n : ℤ) {X Y : ChainComplex C ℤ} (f : X ⟶ Y) :
    (reverseExtensionIso n X).hom ≫ extendMap f (reverseChainEmbeddingDown n) =
      restrictionMap f (reverseChainEmbedding n) ≫ (reverseExtensionIso n Y).hom := by
  apply HomologicalComplex.Hom.ext
  funext i
  have hi : (reverseChainEmbeddingDown n).f ((reverseChainEmbedding n).f i)=i := by change n-(n-i)=i; ring
  change (X.extendXIso (reverseChainEmbeddingDown n) hi).inv ≫ (extendMap f (reverseChainEmbeddingDown n)).f i =
    f.f ((reverseChainEmbedding n).f i) ≫ (Y.extendXIso (reverseChainEmbeddingDown n) hi).inv
  rw [HomologicalComplex.extendMap_f _ _ hi,Iso.inv_hom_id_assoc]

def reverseSectionLift (n : ℤ) {X Y : ChainComplex C ℤ}
    (g : Y.restriction (reverseChainEmbedding n) ⟶ X.restriction (reverseChainEmbedding n)) : Y ⟶ X :=
  ((reverseChainEmbeddingDown n).extendFunctor C).preimage
    ((reverseExtensionIso n Y).inv ≫ g ≫ (reverseExtensionIso n X).hom)

theorem reverseSectionLift_map (n : ℤ) {X Y : ChainComplex C ℤ}
    (g : Y.restriction (reverseChainEmbedding n) ⟶ X.restriction (reverseChainEmbedding n)) :
    extendMap (reverseSectionLift n g) (reverseChainEmbeddingDown n)=
      (reverseExtensionIso n Y).inv ≫ g ≫ (reverseExtensionIso n X).hom :=
  ((reverseChainEmbeddingDown n).extendFunctor C).map_preimage _

def reverseSectionLift_homotopy (n : ℤ) {X Y : ChainComplex C ℤ}
    (f : X ⟶ Y) (g : Y.restriction (reverseChainEmbedding n) ⟶ X.restriction (reverseChainEmbedding n))
    (h : Homotopy (g ≫ restrictionMap f (reverseChainEmbedding n)) (𝟙 _)) :
    Homotopy (reverseSectionLift n g ≫ f) (𝟙 Y) := by
  let e := (reverseChainEmbeddingDown n)
  let a := reverseExtensionIso n X
  let b := reverseExtensionIso n Y
  have hh := ((h.compLeft b.inv).compRight b.hom)
  have he : Homotopy (extendMap (reverseSectionLift n g ≫ f) e) (extendMap (𝟙 Y) e) := by
    rw [HomologicalComplex.extendMap_comp,HomologicalComplex.extendMap_id,reverseSectionLift_map]
    refine (Homotopy.ofEq ?_).trans (hh.trans (Homotopy.ofEq ?_))
    · simp only [Category.assoc]
      have hn := reverseExtensionIso_natural n f
      exact congrArg (fun k=>b.inv ≫ g ≫ k) hn
    · change (b.inv ≫ 𝟙 _) ≫ b.hom=𝟙 _
      rw [Category.comp_id,Iso.inv_hom_id]
  exact he.ofExtend

def reverseHomotopyLift (n : ℤ) {X Y : ChainComplex C ℤ}
    {f g : X ⟶ Y}
    (h : Homotopy (restrictionMap f (reverseChainEmbedding n)) (restrictionMap g (reverseChainEmbedding n))) :
    Homotopy f g := by
  let a := reverseExtensionIso n X
  let b := reverseExtensionIso n Y
  have eq (u : X ⟶ Y) : a.inv ≫ restrictionMap u (reverseChainEmbedding n) ≫ b.hom =
      extendMap u (reverseChainEmbeddingDown n) := by
    rw [←reverseExtensionIso_natural n u,Iso.inv_hom_id_assoc]
  have h' := ((h.compLeft a.inv).compRight b.hom)
  have h'' : Homotopy (extendMap f (reverseChainEmbeddingDown n)) (extendMap g (reverseChainEmbeddingDown n)) := by
    exact (Homotopy.ofEq ((eq f).symm.trans (Category.assoc _ _ _).symm)).trans
      (h'.trans (Homotopy.ofEq ((Category.assoc _ _ _).trans (eq g))))
  exact h''.ofExtend

variable {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D]
    (F : D ⥤ C) [F.Additive] [F.Full] [F.Faithful]

def mapReverseSectionLift (n : ℤ) {X Y : ChainComplex D ℤ}
    (g : (((F.mapHomologicalComplex (.down ℤ)).obj Y).restriction (reverseChainEmbedding n)) ⟶
      (((F.mapHomologicalComplex (.down ℤ)).obj X).restriction (reverseChainEmbedding n))) : Y ⟶ X :=
  (F.mapHomologicalComplex (.down ℤ)).preimage (reverseSectionLift n g)

def mapReverseSectionLift_homotopy (n : ℤ) {X Y : ChainComplex D ℤ}
    (f : X ⟶ Y)
    (g : (((F.mapHomologicalComplex (.down ℤ)).obj Y).restriction (reverseChainEmbedding n)) ⟶
      (((F.mapHomologicalComplex (.down ℤ)).obj X).restriction (reverseChainEmbedding n)))
    (h : Homotopy (g ≫ restrictionMap ((F.mapHomologicalComplex (.down ℤ)).map f) (reverseChainEmbedding n)) (𝟙 _)) :
    Homotopy (mapReverseSectionLift F n g ≫ f) (𝟙 Y) := by
  apply F.preimageHomotopy
  let E := F.mapHomologicalComplex (.down ℤ)
  change Homotopy (E.map (mapReverseSectionLift F n g ≫ f)) (E.map (𝟙 Y))
  rw [E.map_comp,E.map_id,mapReverseSectionLift,E.map_preimage]
  exact reverseSectionLift_homotopy n _ g h

def mapReverseHomotopyLift (n : ℤ) {X Y : ChainComplex D ℤ} {f g : X ⟶ Y}
    (h : Homotopy (restrictionMap ((F.mapHomologicalComplex (.down ℤ)).map f) (reverseChainEmbedding n))
      (restrictionMap ((F.mapHomologicalComplex (.down ℤ)).map g) (reverseChainEmbedding n))) :
    Homotopy f g :=
  F.preimageHomotopy (reverseHomotopyLift n h)


end Novikov
