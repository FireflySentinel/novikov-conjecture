module

public import Novikov.MatrixCoverModel
public import Novikov.RepGroupDual

@[expose] public section

noncomputable section

open CategoryTheory Opposite Representation
open scoped Classical

namespace Novikov

variable {G : Type} [Group G]

abbrev coverGroupRing (G : Type) [Group G] := MonoidAlgebra ℚ G

theorem coverModuleInverse_action (M : ModuleCat (coverGroupRing G)) (g : G)
    (x : (coverModuleInverse (G:=G)).obj M) :
    ((coverModuleInverse (G:=G)).obj M).ρ g x =
      (show coverGroupRing G from MonoidAlgebra.single g 1) • (show M from x) := by
  change Representation.ofModule M g x = _
  rw [← Representation.asAlgebraHom_single_one]
  exact Representation.ofModule_asAlgebraHom_apply_apply _ _ _

def coverRegularModuleIso :
    (coverModuleFunctor (G:=G)).obj (Rep.leftRegular ℚ G) ≅
      ModuleCat.of (coverGroupRing G) (coverGroupRing G) :=
  LinearEquiv.toModuleIso
    { toFun := fun x=>x
      invFun := fun x=>x
      map_add' := fun _ _=>rfl
      map_smul' := by
        intro r x
        change ((Representation.leftRegular ℚ G).asAlgebraHom r) x = r * x
        exact Representation.asAlgebraHom_ofMulAction_smul_eq_mul r x
      left_inv := fun _=>rfl
      right_inv := fun _=>rfl }

def coverRegularRepIso :
    (coverModuleInverse (G:=G)).obj (ModuleCat.of (coverGroupRing G) (coverGroupRing G)) ≅ Rep.leftRegular ℚ G :=
  (coverModuleInverse (G:=G)).mapIso (coverRegularModuleIso (G:=G)).symm ≪≫
    ((Rep.equivalenceModuleMonoidAlgebra (k:=ℚ) (G:=G)).unitIso.app (Rep.leftRegular ℚ G)).symm

def moduleFunctionalToRep (M : ModuleCat (coverGroupRing G)) (φ : M →ₗ[coverGroupRing G] coverGroupRing G) :
    (coverModuleInverse (G:=G)).obj M ⟶ Rep.leftRegular ℚ G :=
  (coverModuleInverse (G:=G)).map (ModuleCat.ofHom φ) ≫ coverRegularRepIso.hom

@[simp] theorem moduleFunctionalToRep_apply (M : ModuleCat (coverGroupRing G))
    (φ : M →ₗ[coverGroupRing G] coverGroupRing G) (x : (coverModuleInverse (G:=G)).obj M) :
    (moduleFunctionalToRep M φ).hom x=φ x := rfl

theorem moduleFunctionalToRep_injective (M : ModuleCat (coverGroupRing G)) :
    Function.Injective (moduleFunctionalToRep M) := by
  intro φ ψ h
  apply LinearMap.ext
  intro x
  exact congrArg (fun f : (coverModuleInverse (G:=G)).obj M ⟶ Rep.leftRegular ℚ G=>f.hom x) h

theorem moduleFunctionalToRep_surjective (M : ModuleCat (coverGroupRing G)) :
    Function.Surjective (moduleFunctionalToRep M) := by
  intro f
  obtain ⟨a,ha⟩ := (coverModuleInverse (G:=G)).map_surjective (f ≫ coverRegularRepIso.inv)
  refine ⟨a.hom,?_⟩
  unfold moduleFunctionalToRep
  rw [show ModuleCat.ofHom a.hom=a from rfl,ha]
  simp

end Novikov
