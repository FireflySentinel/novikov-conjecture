module

public import Novikov.DirectedExactness
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Category.Preorder

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Classical

namespace Novikov

universe u v

variable {ι : Type u} [Preorder ι]

def moduleFunctorTransition (F : ι ⥤ ModuleCat.{v} ℚ) (i j : ι) (hij : i ≤ j) : F.obj i →ₗ[ℚ] F.obj j :=
  (F.map (homOfLE hij)).hom

instance moduleFunctorDirectedSystem (F : ι ⥤ ModuleCat.{v} ℚ) :
    DirectedSystem (fun i => F.obj i) (fun i j h => moduleFunctorTransition F i j h) where
  map_self {i} a := by
    unfold moduleFunctorTransition
    rw [show homOfLE (le_rfl : i ≤ i) = 𝟙 i from Subsingleton.elim _ _]
    exact ConcreteCategory.congr_hom (F.map_id i) a
  map_map {k j i} hij hjk a := by
    change _ = ((F.map (homOfLE hij ≫ homOfLE hjk)).hom a)
    rw [Functor.map_comp]
    rfl

abbrev moduleFunctorDirectLimit (F : ι ⥤ ModuleCat.{v} ℚ) :=
  Module.DirectLimit (fun i => F.obj i) (moduleFunctorTransition F)

def moduleFunctorDirectLimitOf (F : ι ⥤ ModuleCat.{v} ℚ) (i : ι) : F.obj i →ₗ[ℚ] moduleFunctorDirectLimit F :=
  Module.DirectLimit.of ℚ ι _ (moduleFunctorTransition F) i

def moduleFunctorDirectLimitMap {F G : ι ⥤ ModuleCat.{v} ℚ} (f : F ⟶ G) : moduleFunctorDirectLimit F →ₗ[ℚ] moduleFunctorDirectLimit G :=
  Module.DirectLimit.map (R := ℚ) (f := moduleFunctorTransition F) (f' := moduleFunctorTransition G) (fun i => (f.app i).hom) (fun i j hij => by
    exact congrArg ModuleCat.Hom.hom (f.naturality (homOfLE hij)))

lemma moduleFunctorDirectLimitMap_of {F G : ι ⥤ ModuleCat.{v} ℚ} (f : F ⟶ G) (i : ι) (a : F.obj i) :
    moduleFunctorDirectLimitMap f (Module.DirectLimit.of ℚ ι _ (moduleFunctorTransition F) i a) =
      Module.DirectLimit.of ℚ ι _ (moduleFunctorTransition G) i (f.app i a) :=
  Module.DirectLimit.map_apply_of _ _ _

lemma moduleFunctorDirectLimitMap_of' {F G : ι ⥤ ModuleCat.{v} ℚ} (f : F ⟶ G) (i : ι) (a : F.obj i) :
    moduleFunctorDirectLimitMap f (moduleFunctorDirectLimitOf F i a) = moduleFunctorDirectLimitOf G i (f.app i a) :=
  Module.DirectLimit.map_apply_of _ _ _

def moduleFunctorDirectLimitEquiv {F G : ι ⥤ ModuleCat.{v} ℚ} (e : F ≅ G) : moduleFunctorDirectLimit F ≃ₗ[ℚ] moduleFunctorDirectLimit G :=
  Module.DirectLimit.congr (f := moduleFunctorTransition F) (f' := moduleFunctorTransition G) (fun i => (e.app i).toLinearEquiv) (fun _ _ h =>
    congrArg ModuleCat.Hom.hom (e.hom.naturality (homOfLE h)))

lemma moduleFunctorDirectLimitEquiv_of {F G : ι ⥤ ModuleCat.{v} ℚ} (e : F ≅ G) (i : ι) (a : F.obj i) :
    moduleFunctorDirectLimitEquiv e (moduleFunctorDirectLimitOf F i a) = moduleFunctorDirectLimitOf G i ((e.app i).hom a) :=
  Module.DirectLimit.congr_apply_of _ _ _

theorem moduleFunctorDirectLimit_exact [IsDirectedOrder ι] {F G H : ι ⥤ ModuleCat.{v} ℚ} (f : F ⟶ G) (g : G ⟶ H)
    (h : ∀ i, Function.Exact (f.app i).hom (g.app i).hom) :
    Function.Exact (moduleFunctorDirectLimitMap f) (moduleFunctorDirectLimitMap g) :=
  directedLimit_exact (F := moduleFunctorTransition F) (G := moduleFunctorTransition G) (H := moduleFunctorTransition H)
    (fun i => (f.app i).hom) (fun i => (g.app i).hom)
    (fun _ _ hij => congrArg ModuleCat.Hom.hom (f.naturality (homOfLE hij)))
    (fun _ _ hij => congrArg ModuleCat.Hom.hom (g.naturality (homOfLE hij))) h

theorem moduleFunctorDirectLimit_injective [IsDirectedOrder ι] {F G : ι ⥤ ModuleCat.{v} ℚ} (f : F ⟶ G)
    (hf : ∀ i, Function.Injective (f.app i)) : Function.Injective (moduleFunctorDirectLimitMap f) := by
  cases isEmpty_or_nonempty ι with
  | inl h => exact fun a b _ => Subsingleton.elim a b
  | inr h =>
    apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    obtain ⟨i,b,rfl⟩ := Module.DirectLimit.exists_of (f := moduleFunctorTransition F) a
    rw [moduleFunctorDirectLimitMap_of,←map_zero (Module.DirectLimit.of ℚ ι _ (moduleFunctorTransition G) i)] at ha
    obtain ⟨j,hij,hj⟩ := Module.DirectLimit.exists_eq_of_of_eq (f := moduleFunctorTransition G) ha
    rw [map_zero] at hj
    have hn := ConcreteCategory.congr_hom (f.naturality (homOfLE hij)) b
    change f.app j (moduleFunctorTransition F i j hij b) = moduleFunctorTransition G i j hij (f.app i b) at hn
    have hz : moduleFunctorTransition F i j hij b = 0 := hf j (hn.trans (hj.trans (map_zero (f.app j).hom).symm))
    rw [←Module.DirectLimit.of_f (hij := hij),hz,map_zero]

end Novikov
