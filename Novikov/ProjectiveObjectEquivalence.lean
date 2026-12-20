module

public import Novikov.InducedSpectrum

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open scoped Classical

namespace Novikov

variable {C D : Type} [Category.{0} C] [Category.{0} D] [Preadditive C] [Preadditive D]
    (F : C ⥤ D) [F.Full] [F.Faithful] [F.Additive] (h : Function.Bijective F.obj)
    (d : AdditiveAdjoint C) (e : AdditiveAdjoint D)
    (hF : ∀ {X Y : C} (f : X ⟶ Y), F.map (d.adj X Y f)=e.adj (F.obj X) (F.obj Y) (F.map f))

abbrev inverseTransportObj (Y : D) : C := (Equiv.ofBijective F.obj h).symm Y

omit [Preadditive C] [Preadditive D] [F.Full] [F.Faithful] [F.Additive] in
theorem inverseTransportObj_right (Y : D) : F.obj (inverseTransportObj F h Y)=Y :=
  (Equiv.ofBijective F.obj h).apply_symm_apply Y

omit [Preadditive C] [Preadditive D] [F.Full] [F.Faithful] [F.Additive] in
theorem inverseTransportObj_left (X : C) : inverseTransportObj F h (F.obj X)=X :=
  (Equiv.ofBijective F.obj h).symm_apply_apply X

abbrev inverseTransportFunctor : D ⥤ C where
  obj := inverseTransportObj F h
  map {X Y} f := F.preimage (eqToHom (inverseTransportObj_right F h X) ≫ f ≫
    eqToHom (inverseTransportObj_right F h Y).symm)
  map_id X := by
    apply F.map_injective
    rw [F.map_preimage,F.map_id,Category.id_comp,eqToHom_trans]
    simp
  map_comp {X Y Z} f g := by
    apply F.map_injective
    rw [F.map_preimage,F.map_comp,F.map_preimage,F.map_preimage]
    simp only [Category.assoc,eqToHom_trans_assoc,eqToHom_refl,Category.id_comp]

omit [Preadditive C] [Preadditive D] [F.Additive] in
theorem inverseTransportFunctor_map {X Y : D} (f : X ⟶ Y) :
    F.map ((inverseTransportFunctor F h).map f)=
      eqToHom (inverseTransportObj_right F h X) ≫ f ≫
        eqToHom (inverseTransportObj_right F h Y).symm :=
  F.map_preimage _

instance inverseTransportFunctor_additive : (inverseTransportFunctor F h).Additive where
  map_add {X Y} f g := by
    apply F.map_injective
    rw [inverseTransportFunctor_map,F.map_add,inverseTransportFunctor_map,inverseTransportFunctor_map,
      add_comp,comp_add]

theorem adj_eqToHom (d : AdditiveAdjoint C) {X Y : C} (p : X=Y) :
    d.adj X Y (eqToHom p)=eqToHom p.symm := by
  subst Y
  rw [eqToHom_refl,d.adj_id]

include hF in
omit [F.Additive] in
theorem inverseTransportFunctor_adjoint {X Y : D} (f : X ⟶ Y) :
    (inverseTransportFunctor F h).map (e.adj X Y f)=
      d.adj ((inverseTransportFunctor F h).obj X) ((inverseTransportFunctor F h).obj Y)
        ((inverseTransportFunctor F h).map f) := by
  apply F.map_injective
  rw [inverseTransportFunctor_map,hF,inverseTransportFunctor_map,e.adj_comp,e.adj_comp,
    adj_eqToHom,adj_eqToHom]
  simp only [Category.assoc]

def inverseTransportCounit : inverseTransportFunctor F h ⋙ F ≅ 𝟭 D :=
  NatIso.ofComponents (fun Y => eqToIso (inverseTransportObj_right F h Y)) (by
    intro X Y f
    change F.map ((inverseTransportFunctor F h).map f) ≫ eqToHom (inverseTransportObj_right F h Y)=
      eqToHom (inverseTransportObj_right F h X) ≫ f
    rw [inverseTransportFunctor_map]
    simp only [Category.assoc,eqToHom_trans,eqToHom_refl,Category.comp_id])

def inverseTransportUnit : F ⋙ inverseTransportFunctor F h ≅ 𝟭 C :=
  NatIso.ofComponents (fun X => eqToIso (inverseTransportObj_left F h X)) (by
    intro X Y f
    apply F.map_injective
    change F.map ((inverseTransportFunctor F h).map (F.map f) ≫
      eqToHom (inverseTransportObj_left F h Y)) =
      F.map (eqToHom (inverseTransportObj_left F h X) ≫ f)
    rw [F.map_comp,F.map_comp,inverseTransportFunctor_map]
    simp only [eqToHom_map]
    simp only [Category.assoc,eqToHom_trans,eqToHom_refl,Category.comp_id])

include h in
theorem projectiveSymmetricLMap_objectBijective (n : ℤ) :
    Function.Bijective (projectiveSymmetricLMap F d e hF n) := by
  let K := inverseTransportFunctor F h
  let hK := fun {X Y : D} (f : X ⟶ Y) => inverseTransportFunctor_adjoint F h d e hF f
  let f := projectiveSymmetricLMap F d e hF n
  let g := projectiveSymmetricLMap K e d hK n
  have hfg : g.comp f=AddMonoidHom.id _ := by
    change (projectiveSymmetricLMap K e d hK n).comp (projectiveSymmetricLMap F d e hF n)=_
    rw [← projectiveSymmetricLMap_comp d F K e d hF hK n]
    rw [projectiveSymmetricLMap_unitaryNatIso (F⋙K) (𝟭 C) (inverseTransportUnit F h) d d
      (compAdjointCompatible d F K e d hF hK) (idAdjointCompatible d)
      (fun X => adj_eqToHom d (inverseTransportObj_left F h X))]
    exact projectiveSymmetricLMap_id d n
  have hgf : f.comp g=AddMonoidHom.id _ := by
    change (projectiveSymmetricLMap F d e hF n).comp (projectiveSymmetricLMap K e d hK n)=_
    rw [← projectiveSymmetricLMap_comp e K F d e hK hF n]
    rw [projectiveSymmetricLMap_unitaryNatIso (K⋙F) (𝟭 D) (inverseTransportCounit F h) e e
      (compAdjointCompatible e K F d e hK hF) (idAdjointCompatible e)
      (fun Y => adj_eqToHom e (inverseTransportObj_right F h Y))]
    exact projectiveSymmetricLMap_id e n
  exact ⟨Function.LeftInverse.injective (fun x => DFunLike.congr_fun hfg x),
    Function.RightInverse.surjective (fun x => DFunLike.congr_fun hgf x)⟩

end Novikov
