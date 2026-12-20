module

public import Novikov.ProjectiveLFunctor

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Preadditive

namespace Novikov.ProjectiveLFunctor

universe u v w

variable {C : Type u} {D : Type w} [Category.{v} C] [Category.{v} D] [Preadditive C] [Preadditive D]

structure AdjointMap (d : AdditiveAdjoint C) (d' : AdditiveAdjoint D) where
  obj : C → D
  map {X Y : C} : (X ⟶ Y) →+ (obj X ⟶ obj Y)
  map_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : map (f ≫ g)=map f ≫ map g
  map_adj {X Y : C} (f : X ⟶ Y) : map (d.adj X Y f)=d'.adj (obj X) (obj Y) (map f)

namespace AdjointMap

variable {d : AdditiveAdjoint C} {d' : AdditiveAdjoint D} (M : AdjointMap d d')

def projectiveObj (P : Karoubi C) : Karoubi D :=
  ⟨M.obj P.X,M.map P.p,by rw [← M.map_comp,P.idem]⟩

def projectiveMap {P Q : Karoubi C} (f : P ⟶ Q) : M.projectiveObj P ⟶ M.projectiveObj Q :=
  ⟨M.map f.f,by
    change M.map P.p ≫ M.map f.f ≫ M.map Q.p=M.map f.f
    rw [← M.map_comp,← M.map_comp,f.comm]⟩

def projectiveFunctor : Karoubi C ⥤ Karoubi D where
  obj := M.projectiveObj
  map := M.projectiveMap
  map_id _ := rfl
  map_comp f g := Karoubi.hom_ext _ _ (M.map_comp f.f g.f)

instance projectiveFunctor_additive : M.projectiveFunctor.Additive where
  map_add {_ _} f g := Karoubi.hom_ext _ _ (map_add M.map f.f g.f)

theorem projectiveDualObj (P : Karoubi C) :
    M.projectiveObj (d.projectiveDualObj P)=d'.projectiveDualObj (M.projectiveObj P) := by
  change @Karoubi.mk D _ (M.obj P.X) (M.map (d.adj P.X P.X P.p)) _ =
    @Karoubi.mk D _ (M.obj P.X) (d'.adj (M.obj P.X) (M.obj P.X) (M.map P.p)) _
  congr 1
  exact M.map_adj P.p

def projectiveDualIso (P : Karoubi C) :
    M.projectiveFunctor.obj (d.projectiveDualObj P) ≅ d'.projectiveDualObj (M.projectiveFunctor.obj P) :=
  eqToIso (M.projectiveDualObj P)

theorem projectiveDualIso_hom_f (P : Karoubi C) :
    (M.projectiveDualIso P).hom.f=M.map (d.adj P.X P.X P.p) := by
  change (eqToHom (M.projectiveDualObj P)).f=_
  rw [Karoubi.eqToHom_f]
  change M.map (d.adj P.X P.X P.p) ≫ eqToHom (rfl : M.obj P.X=M.obj P.X)=_
  rw [eqToHom_refl,Category.comp_id]

theorem projectiveDualIso_inv_f (P : Karoubi C) :
    (M.projectiveDualIso P).inv.f=d'.adj (M.obj P.X) (M.obj P.X) (M.map P.p) := by
  change (eqToHom (M.projectiveDualObj P).symm).f=_
  rw [Karoubi.eqToHom_f]
  change d'.adj (M.obj P.X) (M.obj P.X) (M.map P.p) ≫ eqToHom (rfl : M.obj P.X=M.obj P.X)=_
  rw [eqToHom_refl,Category.comp_id]

theorem projectiveDualIso_natural {P Q : Karoubi C} (f : P ⟶ Q) :
    M.projectiveFunctor.map (d.projectiveAdjoint f) ≫ (M.projectiveDualIso P).hom =
      (M.projectiveDualIso Q).hom ≫ d'.projectiveAdjoint (M.projectiveFunctor.map f) := by
  apply Karoubi.hom_ext
  rw [Karoubi.comp_f,Karoubi.comp_f,projectiveDualIso_hom_f,projectiveDualIso_hom_f]
  change M.map (d.adj P.X Q.X f.f) ≫ M.map (d.adj P.X P.X P.p)=
    M.map (d.adj Q.X Q.X Q.p) ≫ d'.adj (M.obj P.X) (M.obj Q.X) (M.map f.f)
  rw [M.map_adj,M.map_adj,M.map_adj]
  let g := d'.projectiveAdjoint (M.projectiveFunctor.map f)
  exact (Karoubi.comp_p g).trans (Karoubi.p_comp g).symm

theorem projectiveDualIso_pairing_f {P Q : Karoubi C} (p : d.projectiveDualObj P ⟶ Q) :
    ((M.projectiveDualIso P).inv ≫ M.projectiveFunctor.map p).f=M.map p.f := by
  rw [Karoubi.comp_f,projectiveDualIso_inv_f]
  rw [← M.map_adj]
  exact Karoubi.p_comp (M.projectiveFunctor.map p)

def duality : DualityCompatibility M.projectiveFunctor d d' where
  dualIso := M.projectiveDualIso
  dual_natural := M.projectiveDualIso_natural
  pairing_transpose f := by
    apply Karoubi.hom_ext
    rw [projectiveDualIso_pairing_f]
    change M.map (d.adj _ _ f.f)=d'.adj _ _ ((M.projectiveDualIso _).inv ≫ M.projectiveFunctor.map f).f
    rw [projectiveDualIso_pairing_f]
    exact M.map_adj f.f


def comp {E : Type*} [Category.{v} E] [Preadditive E] {d'' : AdditiveAdjoint E} (N : AdjointMap d' d'') :
    AdjointMap d d'' where
  obj X := N.obj (M.obj X)
  map := N.map.comp M.map
  map_comp f g := by
    change N.map (M.map (f ≫ g))=N.map (M.map f) ≫ N.map (M.map g)
    rw [M.map_comp,N.map_comp]
  map_adj f := by
    change N.map (M.map (d.adj _ _ f))=d''.adj _ _ (N.map (M.map f))
    rw [M.map_adj,N.map_adj]

structure UnitaryInclusion (M : AdjointMap d d) where
  inclusion (X : C) : X ⟶ M.obj X
  isometric (X : C) : inclusion X ≫ d.adj X (M.obj X) (inclusion X)=𝟙 X
  compresses {X Y : C} (f : X ⟶ Y) :
    d.adj X (M.obj X) (inclusion X) ≫ f ≫ inclusion Y=M.map f

namespace UnitaryInclusion

variable {M : AdjointMap d d} (V : M.UnitaryInclusion)

def component (P : Karoubi C) : P ≅ M.projectiveObj P where
  hom := ⟨P.p ≫ V.inclusion P.X,by
    change P.p ≫ (P.p ≫ V.inclusion P.X) ≫ M.map P.p=P.p ≫ V.inclusion P.X
    rw [← V.compresses P.p]
    simp only [Category.assoc]
    rw [← Category.assoc (V.inclusion P.X),V.isometric,Category.id_comp,
      ← Category.assoc P.p P.p, P.idem, ← Category.assoc P.p P.p, P.idem]⟩
  inv := ⟨d.adj _ _ (V.inclusion P.X) ≫ P.p,by
    change M.map P.p ≫ (d.adj _ _ (V.inclusion P.X) ≫ P.p) ≫ P.p=d.adj _ _ (V.inclusion P.X) ≫ P.p
    rw [← V.compresses P.p]
    simp only [Category.assoc]
    rw [← Category.assoc (V.inclusion P.X),V.isometric,Category.id_comp,
      ← Category.assoc P.p P.p, P.idem, P.idem]⟩
  hom_inv_id := by
    apply Karoubi.hom_ext
    change (P.p ≫ V.inclusion P.X) ≫ (d.adj _ _ (V.inclusion P.X) ≫ P.p)=P.p
    rw [Category.assoc,← Category.assoc (V.inclusion P.X),V.isometric,Category.id_comp,P.idem]
  inv_hom_id := by
    apply Karoubi.hom_ext
    change (d.adj _ _ (V.inclusion P.X) ≫ P.p) ≫ (P.p ≫ V.inclusion P.X)=M.map P.p
    rw [Category.assoc,← Category.assoc P.p,P.idem,V.compresses]

def naturalIso : 𝟭 (Karoubi C) ≅ M.projectiveFunctor :=
  NatIso.ofComponents V.component fun {P Q} f => by
    apply Karoubi.hom_ext
    change f.f ≫ (Q.p ≫ V.inclusion Q.X)=(P.p ≫ V.inclusion P.X) ≫ M.map f.f
    rw [← Category.assoc f.f,Karoubi.comp_p f,← V.compresses f.f,Category.assoc,
      ← Category.assoc (V.inclusion P.X),V.isometric,Category.id_comp,← Category.assoc P.p,Karoubi.p_comp f]

theorem naturalIso_pairing {P Q : Karoubi C} (b : d.projectiveDualObj P ⟶ Q) :
    d.projectiveAdjoint (V.naturalIso.hom.app P) ≫
      mapProjectivePairing (DualityCompatibility.identity d) b ≫ V.naturalIso.hom.app Q=
        mapProjectivePairing M.duality b := by
  apply Karoubi.hom_ext
  have h : mapProjectivePairing (DualityCompatibility.identity d) b=b := by
    change 𝟙 _ ≫ b=b
    rw [Category.id_comp]
  rw [h]
  change d.adj _ _ (P.p ≫ V.inclusion P.X) ≫ b.f ≫ Q.p ≫ V.inclusion Q.X=
    ((M.projectiveDualIso P).inv ≫ M.projectiveFunctor.map b).f
  rw [M.projectiveDualIso_pairing_f,d.adj_comp]
  let v : M.obj P.X ⟶ (d.projectiveDualObj P).X := d.adj _ _ (V.inclusion P.X)
  change (v ≫ (d.projectiveDualObj P).p) ≫ b.f ≫ Q.p ≫ V.inclusion Q.X=M.map b.f
  have hb : (d.projectiveDualObj P).p ≫ b.f ≫ Q.p=b.f := by
    rw [Karoubi.comp_p b,Karoubi.p_comp b]
  calc
    _ = v ≫ ((d.projectiveDualObj P).p ≫ b.f ≫ Q.p) ≫ V.inclusion Q.X := by
      simp only [Category.assoc]
    _ = _ := by
      rw [hb]
      exact V.compresses b.f

end UnitaryInclusion

theorem mapProjectivePairing_comp_f {E : Type*} [Category.{v} E] [Preadditive E]
    [Limits.HasFiniteBiproducts C] [Limits.HasFiniteBiproducts D] [Limits.HasFiniteBiproducts E]
    {d'' : AdditiveAdjoint E} (N : AdjointMap d' d'')
    {P Q : Karoubi C} (f : d.projectiveDualObj P ⟶ Q) :
    mapProjectivePairing (M.duality.comp N.duality) f =
      mapProjectivePairing (M.comp N).duality f := by
  rw [mapProjectivePairing_comp]
  apply Karoubi.hom_ext
  change ((N.projectiveDualIso _).inv ≫ N.projectiveFunctor.map
    ((M.projectiveDualIso _).inv ≫ M.projectiveFunctor.map f)).f =
      (((M.comp N).projectiveDualIso _).inv ≫ (M.comp N).projectiveFunctor.map f).f
  rw [N.projectiveDualIso_pairing_f, M.projectiveDualIso_pairing_f,
    (M.comp N).projectiveDualIso_pairing_f]
  rfl

theorem projectiveSymmetricLMap_comp {E : Type*} [Category.{v} E] [Preadditive E]
    [Limits.HasFiniteBiproducts C] [Limits.HasFiniteBiproducts D] [Limits.HasFiniteBiproducts E]
    {d'' : AdditiveAdjoint E} (N : AdjointMap d' d'') (n : ℤ) :
    projectiveSymmetricLMap (M.comp N).duality n =
      (projectiveSymmetricLMap N.duality n).comp (projectiveSymmetricLMap M.duality n) := by
  rw [← ProjectiveLFunctor.projectiveSymmetricLMap_comp]
  let e : (M.comp N).projectiveFunctor ≅ M.projectiveFunctor ⋙ N.projectiveFunctor := Iso.refl _
  refine projectiveSymmetricLMap_unitaryNatIso (M.comp N).duality (M.duality.comp N.duality) e ?_ n
  intro P Q f
  change d''.projectiveAdjoint (𝟙 _) ≫ mapProjectivePairing (M.comp N).duality f ≫ 𝟙 _ = _
  rw [AdditiveAdjoint.projectiveAdjoint_id, Category.id_comp, Category.comp_id]
  exact (M.mapProjectivePairing_comp_f N f).symm

theorem projectiveSymmetricLMap_comp_eq_id [Limits.HasFiniteBiproducts C]
    [Limits.HasFiniteBiproducts D] (N : AdjointMap d' d) (V : (M.comp N).UnitaryInclusion) (n : ℤ) :
    (projectiveSymmetricLMap N.duality n).comp (projectiveSymmetricLMap M.duality n) =
      AddMonoidHom.id (d.ProjectiveSymmetricL n) := by
  rw [← M.projectiveSymmetricLMap_comp N n]
  rw [← projectiveSymmetricLMap_unitaryNatIso (DualityCompatibility.identity d) (M.comp N).duality
      V.naturalIso (fun f => V.naturalIso_pairing f) n, projectiveSymmetricLMap_identity]

end AdjointMap

end Novikov.ProjectiveLFunctor
