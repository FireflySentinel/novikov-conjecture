module

public import Novikov.AssemblyLocalization
public import Novikov.KKExactness
public import Bost.Criterion.Universal

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Bost.KK Bost.Criterion Bost.MeyerNest

namespace Novikov.KK

universe u v

variable {G : Type} [Group G] [Countable G] [TopologicalSpace G] [DiscreteTopology G]

omit [Countable G] [DiscreteTopology G] in
theorem splitExact_of_injective_exact
    (F : StarObj.{u} ℂ G ⥤ AddCommGrpCat.{v})
    (h : ∀ {I E Q : StarObj.{u} ℂ G} (i : I ⟶ E) (p : E ⟶ Q) (s : Q ⟶ E),
      Function.Injective (starHom i) →
      (∀ x, starHom p x = 0 ↔ ∃ y, starHom i y = x) →
      (∀ q, starHom p (starHom s q) = q) →
      Function.Injective (F.map i) ∧ Function.Exact (F.map i) (F.map p)) :
    SplitExact F := by
  intro I E Q i p s hi he hs
  rcases h i p s hi he hs with ⟨hinj,hex⟩
  have hsp : s ≫ p = 𝟙 Q := EquivHom.ext hs
  have hsection : ∀ q, (F.map p) ((F.map s) q) = q := by
    have heq : F.map s ≫ F.map p = 𝟙 _ := by rw [← F.map_comp,hsp,F.map_id]
    exact fun q => DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom heq) q
  let a := (F.map i).hom
  let b := (F.map p).hom
  let c := (F.map s).hom
  let r := splitRetract a b c hinj hex hsection
  refine ⟨AddCommGrpCat.ofHom r,?_,?_,?_,?_⟩
  · ext x
    exact splitRetract_incl a b c hinj hex hsection x
  · ext x
    exact splitRetract_section a b c hinj hex hsection x
  · ext x
    exact (hex _).mpr ⟨x,rfl⟩
  · ext x
    exact splitRetract_decomposition a b c hinj hex hsection x

variable (S : ℤ → StarObj.{u} ℂ G ⥤ AddCommGrpCat.{v})
    (hH : ∀ j, HomotopyInvariant (S j))
    (hS : ∀ j, Stable (S j))
    (hE : ∀ j, SplitExact (S j))

def assemblySourceLift (j : ℤ) : Obj.{u} ℂ G ⥤ AddCommGrpCat.{v} :=
  meyerLift (S j) (hH j) (hS j) (hE j)

instance assemblySourceLift_additive (j : ℤ) :
    (assemblySourceLift S hH hS hE j).Additive :=
  meyerLift_additive (S j) (hH j) (hS j) (hE j)

theorem assemblySourceLift_map_ofHom (j : ℤ) {X Y : StarObj.{u} ℂ G} (f : X ⟶ Y) :
    (assemblySourceLift S hH hS hE j).map (toKK.map f) = (S j).map f :=
  meyerLift_map_ofHom (S j) (hH j) (hS j) (hE j) f

def assemblySourceLiftRestriction (j : ℤ) :
    toKK ⋙ assemblySourceLift S hH hS hE j ≅ S j :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun f =>
    (Category.comp_id _).trans
      ((assemblySourceLift_map_ofHom S hH hS hE j f).trans (Category.id_comp _).symm))

variable {L T : Obj.{u} ℂ G ⥤ AddCommGrpCat.{v}}

def actualMeyerExtension (L : Obj.{u} ℂ G ⥤ AddCommGrpCat.{v}) :
    MeyerExtension (toKK ⋙ L) where
  map x := L.map x
  map_id _ := L.map_id _
  map_comp x y := L.map_comp x y
  map_ofHom _ := rfl

def liftNaturalTransformation (η : toKK ⋙ L ⟶ toKK ⋙ T) : L ⟶ T where
  app X := η.app (X : StarObj.{u} ℂ G)
  naturality _ _ f :=
    (MeyerExtension.naturality (actualMeyerExtension L) (actualMeyerExtension T) η f).symm

def liftNaturalIso (η : toKK ⋙ L ≅ toKK ⋙ T) : L ≅ T :=
  NatIso.ofComponents (fun X => η.app (X : StarObj.{u} ℂ G))
    (fun f => (liftNaturalTransformation η.hom).naturality f)

variable
    (he : ∀ j {A B : Obj.{u} ℂ G} (f : EquivHom A B),
      Function.Exact ((S j).map f.susp) ((S j).map (KKCone.incl f)) ∧
      Function.Exact ((S j).map (KKCone.incl f)) ((S j).map (KKCone.proj f)) ∧
      Function.Exact ((S j).map (KKCone.proj f)) ((S j).map f))

include he in
theorem assemblySourceLift_exact :
    ConeExactFamily (assemblySourceLift S hH hS hE) := by
  intro j A B f
  rw [suspension_map_ofHom]
  have key {a b c : AddCommGrpCat.{v}} (x x' : a ⟶ b) (y y' : b ⟶ c) (hx : x = x')
      (hy : y = y') (h : Function.Exact x' y') : Function.Exact x y := by
    subst hx hy
    exact h
  have e {X Y : StarObj.{u} ℂ G} (g : X ⟶ Y) :=
    assemblySourceLift_map_ofHom S hH hS hE j g
  exact ⟨key _ _ _ _ (e f.susp) (e (KKCone.incl f)) (he j f).1,
    key _ _ _ _ (e (KKCone.incl f)) (e (KKCone.proj f)) (he j f).2.1,
    key _ _ _ _ (e (KKCone.proj f)) (e f) (he j f).2.2⟩

variable
    (hp : ∀ {ι : Type} [Countable ι] (A : ι → Obj.{u} ℂ G) (j : ℤ),
      Nonempty (IsColimit (Cofan.mk ((S j).obj (Bost.KK.Coproduct.obj A : StarObj.{u} ℂ G))
        (fun i => (S j).map (Bost.KK.Coproduct.ιHom A i)) :
          Cofan (fun i => (S j).obj (A i : StarObj.{u} ℂ G)))))

include hp in
theorem assemblySourceLift_preservesCountable {ι : Type} [Countable ι]
    (A : ι → Obj.{u} ℂ G) (j : ℤ) :
    PreservesColimit (Discrete.functor A) (assemblySourceLift S hH hS hE j) := by
  apply preservesColimit_of_preserves_colimit_cocone (Bost.KK.Coproduct.isColimit A)
  change IsColimit ((assemblySourceLift S hH hS hE j).mapCocone
    (Cofan.mk (Bost.KK.Coproduct.obj A : Obj.{u} ℂ G)
      (fun i => toKK.map (Bost.KK.Coproduct.ιHom A i)) : Cofan A))
  refine (isColimitMapCoconeCofanMkEquiv _ _ _).symm ?_
  have h : (fun i => (assemblySourceLift S hH hS hE j).map
        (toKK.map (Bost.KK.Coproduct.ιHom A i))) =
      fun i => (S j).map (Bost.KK.Coproduct.ιHom A i) :=
    funext fun i => assemblySourceLift_map_ofHom S hH hS hE j _
  exact Eq.mpr (congrArg (fun g => IsColimit (Cofan.mk
    ((S j).obj (Bost.KK.Coproduct.obj A : StarObj.{u} ℂ G)) g :
      Cofan (fun i => (S j).obj (A i : StarObj.{u} ℂ G)))) h) (hp A j).some

end Novikov.KK
