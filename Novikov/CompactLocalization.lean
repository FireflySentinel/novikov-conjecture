module

public import Novikov.CompactInductionResolution
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Bost.KK Bost.MeyerNest

namespace Novikov.KK

universe u v

private theorem subsingleton_middle {A B D : AddCommGrpCat.{v}} {f : A ⟶ B} {g : B ⟶ D}
    (h : Function.Exact f g) (hA : Subsingleton A) (hD : Subsingleton D) : Subsingleton B := by
  have hz (y : B) : y = 0 := by
    obtain ⟨x,rfl⟩ := (h y).mp (Subsingleton.elim _ _)
    rw [Subsingleton.elim x 0]
    exact map_zero _
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

variable {G : Type} [Group G] [Countable G] [TopologicalSpace G] [DiscreteTopology G]
    (C : ℤ → Obj.{u} ℂ G ⥤ AddCommGrpCat.{v})

def VanishesAt (A : Obj.{u} ℂ G) : Prop := ∀ j, Subsingleton ((C j).obj A)

variable {C} {X Y : Obj.{u} ℂ G}

theorem VanishesAt.iso (h : VanishesAt C X) (e : X ≅ Y) : VanishesAt C Y := by
  intro j
  have := h j
  exact (ConcreteCategory.bijective_of_isIso ((C j).map e.inv)).injective.subsingleton

theorem VanishesAt.sum {ι : Type} [Countable ι] (A : ι → Obj.{u} ℂ G)
    (h : ∀ i, VanishesAt C (A i)) (hp : ∀ j, PreservesColimit (Discrete.functor A) (C j)) :
    VanishesAt C (∐ A) := by
  intro j
  have := hp j
  have e : 𝟙 ((C j).obj (∐ A)) = 0 := by
    apply (isColimitOfPreserves (C j) (colimit.isColimit (Discrete.functor A))).hom_ext
    rintro ⟨i⟩
    change (C j).map (Sigma.ι A i) ≫ 𝟙 _ = (C j).map (Sigma.ι A i) ≫ 0
    rw [Category.comp_id,comp_zero]
    apply ConcreteCategory.hom_ext
    intro a
    change (C j).map (Sigma.ι A i) a = 0
    have := h i j
    rw [Subsingleton.elim a 0]
    exact map_zero _
  exact ⟨fun x y => (DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom e) x).trans
    (DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom e) y).symm⟩

def ExactFamily (C : ℤ → Obj.{u} ℂ G ⥤ AddCommGrpCat.{v}) : Prop :=
  ∀ j {A B : Obj.{u} ℂ G} (f : EquivHom A B),
    Function.Exact ((C j).map (ofHom (KKCone.incl f))) ((C j).map (ofHom (KKCone.proj f))) ∧
    Function.Exact ((C j).map (ofHom f.susp)) ((C j).map (ofHom (KKCone.incl f)))

variable (he : ExactFamily C) (hs : ∀ A : Obj.{u} ℂ G, VanishesAt C A.susp ↔ VanishesAt C A)
    (hp : ∀ {ι : Type} [Countable ι] (A : ι → Obj.{u} ℂ G) (j : ℤ),
      PreservesColimit (Discrete.functor A) (C j))
    (hi : ∀ (H : FiniteSubgroup G) (A : Obj.{u} ℂ H.1), VanishesAt C (compactInduced H A))

include he hs hp hi in
theorem CompactGenerated.vanishesAt (h : CompactGenerated X) : VanishesAt C X := by
  induction h with
  | induced H Y => exact hi H Y
  | iso e _ ih => exact ih.iso e
  | cofiber f e _ _ hA hB =>
    apply (hs _).mp
    refine VanishesAt.iso (X := KKCone.obj f) ?_ e.symm
    intro j
    exact subsingleton_middle (he j f).1 ((hs _).mpr hB j) (hA j)
  | sum A _ ih => exact VanishesAt.sum A ih (hp A)

include he hs hp hi in
theorem vanishesAt_of_finite_restriction
    (hn : ∀ A, TrivialOnFinite A → VanishesAt C A) (A : Obj.{u} ℂ G) :
    VanishesAt C A := by
  obtain ⟨P,N,f,hP,_,⟨e⟩,hN⟩ := exists_localizing_triangle A
  have hv := hP.vanishesAt he hs hp hi
  have hz := ((hs N).mpr (hn N hN)).iso e
  apply (hs A).mp
  intro j
  exact subsingleton_middle (he j f).2 ((hs P).mpr hv j) (hz j)

end Novikov.KK
