module

public import Novikov.MatrixModuleComparison
public import Mathlib.Algebra.Category.ModuleCat.Projective

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents
open scoped Classical

namespace Novikov

universe u v

variable {R : Type u} [Ring R] {C : Type v} [Category C]
    (F : C ⥤ ModuleCat.{u} R)

abbrev moduleKaroubiIdempotent (P : Karoubi C) := F.map P.p

theorem moduleKaroubiIdempotent_sq (P : Karoubi C) :
    moduleKaroubiIdempotent F P ≫ moduleKaroubiIdempotent F P=moduleKaroubiIdempotent F P := by
  rw [← F.map_comp,Karoubi.idem]

def moduleKaroubiObj (P : Karoubi C) : ModuleCat R :=
  ModuleCat.of R (LinearMap.range (moduleKaroubiIdempotent F P).hom)

def moduleKaroubiInclusion (P : Karoubi C) : moduleKaroubiObj F P ⟶ F.obj P.X :=
  ModuleCat.ofHom (LinearMap.range (moduleKaroubiIdempotent F P).hom).subtype

def moduleKaroubiProjection (P : Karoubi C) : F.obj P.X ⟶ moduleKaroubiObj F P :=
  ModuleCat.ofHom (moduleKaroubiIdempotent F P).hom.rangeRestrict

@[reassoc] theorem moduleKaroubiProjection_inclusion (P : Karoubi C) :
    moduleKaroubiProjection F P ≫ moduleKaroubiInclusion F P=moduleKaroubiIdempotent F P := rfl

@[reassoc] theorem moduleKaroubiInclusion_projection (P : Karoubi C) :
    moduleKaroubiInclusion F P ≫ moduleKaroubiProjection F P=𝟙 _ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  obtain ⟨y,hy⟩ := x.property
  change moduleKaroubiIdempotent F P x.val=x.val
  rw [←hy]
  exact ConcreteCategory.congr_hom (moduleKaroubiIdempotent_sq F P) y

def moduleKaroubiMap {P Q : Karoubi C} (f : P ⟶ Q) :
    moduleKaroubiObj F P ⟶ moduleKaroubiObj F Q :=
  moduleKaroubiInclusion F P ≫ F.map f.f ≫ moduleKaroubiProjection F Q

def moduleKaroubiFunctor : Karoubi C ⥤ ModuleCat R where
  obj := moduleKaroubiObj F
  map := moduleKaroubiMap F
  map_id P := by
    change moduleKaroubiInclusion F P ≫ moduleKaroubiIdempotent F P ≫ moduleKaroubiProjection F P=𝟙 _
    rw [←moduleKaroubiProjection_inclusion_assoc,moduleKaroubiInclusion_projection_assoc,
      moduleKaroubiInclusion_projection]
  map_comp {P Q S} f g := by
    change moduleKaroubiInclusion F P ≫ F.map (f.f ≫ g.f) ≫ moduleKaroubiProjection F S =
      (moduleKaroubiInclusion F P ≫ F.map f.f ≫ moduleKaroubiProjection F Q) ≫
        moduleKaroubiInclusion F Q ≫ F.map g.f ≫ moduleKaroubiProjection F S
    simp only [Functor.map_comp,Category.assoc,moduleKaroubiProjection_inclusion_assoc]
    have h : F.map f.f ≫ moduleKaroubiIdempotent F Q=F.map f.f := by
      rw [← F.map_comp,Karoubi.comp_p]
    have hr : F.map f.f ≫ moduleKaroubiIdempotent F Q ≫
        F.map g.f ≫ moduleKaroubiProjection F S =
          F.map f.f ≫ F.map g.f ≫ moduleKaroubiProjection F S := by
      rw [←Category.assoc (F.map f.f) (moduleKaroubiIdempotent F Q),h]
    simp only [hr]

theorem moduleKaroubiMap_full_ambient {P Q : Karoubi C} (f : P ⟶ Q) :
    moduleKaroubiProjection F P ≫ moduleKaroubiMap F f ≫ moduleKaroubiInclusion F Q = F.map f.f := by
  unfold moduleKaroubiMap
  have hp : moduleKaroubiIdempotent F P ≫ F.map f.f = F.map f.f := by rw [← F.map_comp,Karoubi.p_comp]
  have hq : F.map f.f ≫ moduleKaroubiIdempotent F Q = F.map f.f := by rw [← F.map_comp,Karoubi.comp_p]
  simp only [Category.assoc,moduleKaroubiProjection_inclusion,moduleKaroubiProjection_inclusion_assoc]
  rw [←Category.assoc,hp,hq]

variable [F.Full] [F.Faithful]

def moduleKaroubiPreimage {P Q : Karoubi C}
    (f : moduleKaroubiObj F P ⟶ moduleKaroubiObj F Q) : P ⟶ Q where
  f := F.preimage (moduleKaroubiProjection F P ≫ f ≫ moduleKaroubiInclusion F Q)
  comm := by
    apply F.map_injective
    simp only [Functor.map_comp,Functor.map_preimage,Category.assoc]
    have hP : F.map P.p = moduleKaroubiProjection F P ≫ moduleKaroubiInclusion F P :=
      (moduleKaroubiProjection_inclusion F P).symm
    have hQ : F.map Q.p = moduleKaroubiProjection F Q ≫ moduleKaroubiInclusion F Q :=
      (moduleKaroubiProjection_inclusion F Q).symm
    rw [hP,hQ]
    simp only [Category.assoc,moduleKaroubiInclusion_projection_assoc]

theorem moduleKaroubiMap_preimage {P Q : Karoubi C}
    (f : moduleKaroubiObj F P ⟶ moduleKaroubiObj F Q) :
    moduleKaroubiMap F (moduleKaroubiPreimage F f)=f := by
  unfold moduleKaroubiMap
  change moduleKaroubiInclusion F P ≫ F.map (F.preimage _) ≫ moduleKaroubiProjection F Q=f
  rw [Functor.map_preimage]
  simp only [moduleKaroubiInclusion_projection_assoc,Category.assoc,moduleKaroubiInclusion_projection,
    Category.comp_id]

instance moduleKaroubiFunctor_full : (moduleKaroubiFunctor F).Full where
  map_surjective := fun f=>⟨moduleKaroubiPreimage F f,moduleKaroubiMap_preimage F f⟩

instance moduleKaroubiFunctor_faithful : (moduleKaroubiFunctor F).Faithful where
  map_injective {P Q} := by
    intro f g h
    apply Karoubi.hom_ext
    apply F.map_injective
    rw [←moduleKaroubiMap_full_ambient F f,←moduleKaroubiMap_full_ambient F g]
    change moduleKaroubiMap F f=moduleKaroubiMap F g at h
    rw [h]

omit [F.Full] [F.Faithful] in
instance moduleKaroubiFunctor_additive [Preadditive C] [F.Additive] : (moduleKaroubiFunctor F).Additive where
  map_add {_ _} f g := by
    change moduleKaroubiInclusion F _ ≫ F.map (f.f+g.f) ≫ moduleKaroubiProjection F _ =
      moduleKaroubiInclusion F _ ≫ F.map f.f ≫ moduleKaroubiProjection F _ +
      moduleKaroubiInclusion F _ ≫ F.map g.f ≫ moduleKaroubiProjection F _
    rw [Functor.map_add,Preadditive.add_comp,Preadditive.comp_add]

abbrev moduleKaroubiOfSplit (P : ModuleCat R) (X : C)
    (a : F.obj X ⟶ P) (b : P ⟶ F.obj X) (h : b ≫ a=𝟙 P) : Karoubi C where
  X := X
  p := F.preimage (a ≫ b)
  idem := by
    apply F.map_injective
    simp only [Functor.map_comp,Functor.map_preimage,Category.assoc]
    rw [←Category.assoc b a,h,Category.id_comp]

def moduleKaroubiOfSplitIso (P : ModuleCat R) (X : C)
    (a : F.obj X ⟶ P) (b : P ⟶ F.obj X) (h : b ≫ a=𝟙 P) :
    moduleKaroubiObj F (moduleKaroubiOfSplit F P X a b h) ≅ P where
  hom := moduleKaroubiInclusion F (moduleKaroubiOfSplit F P X a b h) ≫ a
  inv := b ≫ moduleKaroubiProjection F (moduleKaroubiOfSplit F P X a b h)
  hom_inv_id := by
    have hp : moduleKaroubiIdempotent F (moduleKaroubiOfSplit F P X a b h)=a ≫ b :=
      F.map_preimage _
    simp only [Category.assoc]
    rw [←Category.assoc a b,←hp,←moduleKaroubiProjection_inclusion_assoc,
      moduleKaroubiInclusion_projection_assoc,moduleKaroubiInclusion_projection]
  inv_hom_id := by
    have hp : moduleKaroubiIdempotent F (moduleKaroubiOfSplit F P X a b h)=a ≫ b :=
      F.map_preimage _
    simp only [Category.assoc,moduleKaroubiProjection_inclusion_assoc,hp]
    rw [←Category.assoc b a,h,Category.id_comp]

end Novikov
