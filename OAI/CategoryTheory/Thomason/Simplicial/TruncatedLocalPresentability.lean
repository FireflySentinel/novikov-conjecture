module

public import OAI.CategoryTheory.Thomason.Gray.TopologicalConePrism
public import OAI.CategoryTheory.Thomason.Simplicial.NonsingularFaceCarriers
public import OAI.CategoryTheory.Thomason.Strict.OrientalFiniteCells
public import OAI.CategoryTheory.Thomason.Strict.StreetSingularWeakReflection
public import OAI.CategoryTheory.Thomason.Strict.StrictIsomorphisms
public import OAI.CategoryTheory.Thomason.Strict.StrictTerminalConeCategory
public import OAI.CategoryTheory.Thomason.Strict.UnderlyingCategory
public import OAI.CategoryTheory.Thomason.Transfer.FiniteEmptyAttachmentFibers
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
public import Mathlib.CategoryTheory.Monad.Limits
public import Mathlib.CategoryTheory.Presentable.Adjunction

@[expose] public section

namespace OAI

section

namespace Thomason.Construction.FiniteReflectionInput

open CategoryTheory CategoryTheory.Limits StrictOmegaCategory

variable {n : ℕ} (r : FiniteReflectionInput n)

@[instance_reducible]
noncomputable def reflectiveInclusion : Reflective (StrictOmegaCategory.inclusion (n+1)) where
  toFull := inferInstance
  toFaithful := inferInstance
  L := r.reflect
  adj := r.adjunction

include r

theorem hasSmallColimits : HasColimitsOfSize.{0,0} (Truncated.{0} (n+1)) := by
  let := r.reflectiveInclusion
  exact hasColimits_of_reflective (StrictOmegaCategory.inclusion (n+1))

theorem hasFiniteLimits : HasFiniteLimits (Truncated.{0} (n+1)) := by
  let := r.reflectiveInclusion
  have := strictOmegaHasFiniteLimits
  exact { out := fun _J _ _ =>
    hasLimitsOfShape_of_reflective (StrictOmegaCategory.inclusion (n+1)) }

end Thomason.Construction.FiniteReflectionInput

namespace Thomason.Construction

open CategoryTheory.Limits StrictOmegaCategory

instance constructedFiniteHasSmallColimits (n : ℕ) :
    HasColimitsOfSize.{0,0} (Truncated.{0} (n+1)) :=
  (constructedFiniteReflection n).hasSmallColimits

instance constructedFiniteHasFiniteLimits (n : ℕ) :
    HasFiniteLimits (Truncated.{0} (n+1)) :=
  (constructedFiniteReflection n).hasFiniteLimits

end Thomason.Construction

end

section

namespace Thomason.Construction

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial

theorem retraction_weakEquivalences {C : Type*} [Category* C]
    (W : MorphismProperty C) [W.HasTwoOutOfThreeProperty]
    [W.ContainsIdentities] [W.IsStableUnderRetracts]
    {A X : C} (i : A ⟶ X) (r : X ⟶ A) (hi : i ≫ r = 𝟙 A)
    (hri : W (r ≫ i)) : W i ∧ W r := by
  have hretract : RetractArrow i (r ≫ i) :=
    { i := Arrow.homMk i (𝟙 X) (by simp [← Category.assoc, hi])
      r := Arrow.homMk r (𝟙 X) (by simp)
      retract := by apply Arrow.hom_ext <;> simp [hi] }
  have hwi : W i := MorphismProperty.of_retract hretract hri
  refine ⟨hwi, W.of_precomp i r hwi ?_⟩
  rw [hi]
  exact W.id_mem A

theorem weak_component_iff {C : Type*} [Category* C]
    (W : MorphismProperty C) [W.HasTwoOutOfThreeProperty]
    {F : C ⥤ C} (η : 𝟭 C ⟶ F) {X Y : C} (f : X ⟶ Y)
    (hf : W f) (hFf : W (F.map f)) : W (η.app X) ↔ W (η.app Y) := by
  have hn : f ≫ η.app Y = η.app X ≫ F.map f := η.naturality f
  constructor
  · intro hx
    apply W.of_precomp f (η.app Y) hf
    rw [hn]
    exact W.comp_mem _ _ hx hFf
  · intro hy
    apply W.of_postcomp (η.app X) (F.map f) hFf
    rw [← hn]
    exact W.comp_mem _ _ hf hy

abbrev PosetPoint : Type := ULift.{0} (Fin 1)

def posetToPoint (P : Type) [PartialOrder P] : P →o PosetPoint :=
  OrderHom.const P ⟨0⟩

def posetFromPoint {P : Type} [PartialOrder P] (x : P) : PosetPoint →o P :=
  OrderHom.const PosetPoint x

theorem poset_point_retraction {P : Type} [PartialOrder P] (x : P) :
    (posetToPoint P).comp (posetFromPoint x) = OrderHom.id := by
  apply DFunLike.ext
  intro a
  exact Subsingleton.elim _ _

def greatestElementPrism {P : Type} [PartialOrder P] (x : P) (hx : ∀ y, y ≤ x) :
    RelativePrismData P where
  old := ∅
  lower := by intro a b hab hb; exact hb.elim
  first := OrderHom.id
  last := (posetFromPoint x).comp (posetToPoint P)
  le := hx
  agree := by intro y hy; exact hy.elim
  constant := by intros; rfl

theorem nerve_greatest_point_weakEquivalences (kq : KanQuillenPublishedInput.{0})
    {P : Type} [PartialOrder P] (x : P) (hx : ∀ y, y ≤ x) :
    realizationWeakEquivalences (nerveMap (posetFromPoint x).monotone.functor) ∧
      realizationWeakEquivalences (nerveMap (posetToPoint P).monotone.functor) := by
  have : realizationWeakEquivalences.{0}.HasTwoOutOfThreeProperty := kq.twoOutOfThree
  have := kq.weakEquivalences_retracts
  apply retraction_weakEquivalences realizationWeakEquivalences
  · rw [← orderNerveMap_comp, poset_point_retraction, orderNerveMap_id]
  · rw [← orderNerveMap_comp]
    apply (orderNerve_weakEquivalence_iff kq OrderHom.id
      ((posetFromPoint x).comp (posetToPoint P)) hx).mp
    rw [orderNerveMap_id]
    exact realizationWeakEquivalences.id_mem _

namespace NormalizedSimplexIdentities

variable (h : NormalizedSimplexIdentities)

theorem object_zero_subsingleton : Subsingleton (h.object 0) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨i, hi⟩ := SimplexComplex.eq_vertex_of_dimensionLE h x (h.isTruncated 0 x)
  obtain ⟨j, hj⟩ := SimplexComplex.eq_vertex_of_dimensionLE h y (h.isTruncated 0 y)
  have he : i = j := by omega
  exact hi.trans ((congrArg (SimplexComplex.vertex h) he).trans hj.symm)

noncomputable def object_zero_isTerminal : IsTerminal (h.object 0) := by
  letI := h.object_zero_subsingleton
  apply IsTerminal.ofUniqueHom (X := h.object 0)
    (fun X => (show StrictOmegaCategory.Hom X (h.object 0) from
              { toFun := fun _ => SimplexComplex.vertex h 0
                map_face := fun _ _ _ => Subsingleton.elim _ _
                map_comp := fun _ _ _ _ _ => Subsingleton.elim _ _ }))
  intro X f
  apply StrictOmegaCategory.Hom.ext
  funext x
  exact Subsingleton.elim _ _

variable [StrictColimitsInput]

theorem unit_point_isIso : IsIso (h.categorificationAdjunction.unit.app (Δ[0])) := by
  have := h.categorificationAdjunction.rightAdjoint_preservesLimits
  have ht : IsTerminal (h.categorification.obj (Δ[0])) :=
    h.object_zero_isTerminal.ofIso (h.categorificationSimplexIso.app (.mk 0)).symm
  exact isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀
    (ht.isTerminalObj h.streetNerve _) _

theorem unit_of_point_iso (kq : KanQuillenPublishedInput.{0})
    {X : SSet.{0}} (e : (Δ[0] : SSet.{0}) ≅ X) :
    realizationWeakEquivalences (h.categorificationAdjunction.unit.app X) := by
  have : realizationWeakEquivalences.{0}.HasTwoOutOfThreeProperty := kq.twoOutOfThree
  have := kq.weakEquivalences_retracts
  have := h.unit_point_isIso
  exact (weak_component_iff realizationWeakEquivalences h.categorificationAdjunction.unit
    e.hom (realizationWeakEquivalences.of_isIso _)
    (realizationWeakEquivalences.of_isIso _)).mp
      (realizationWeakEquivalences.of_isIso _)

theorem categorified_greatest_point_weakEquivalences
    (G : RightGrayInput h) (aw : SimplexComplex.AlexanderWhitneyInput h)
    (kq : KanQuillenPublishedInput.{0})
    {P : Type} [PartialOrder P] (x : P) (hx : ∀ y, y ≤ x) :
    h.streetWeakEquivalences (h.posetMap (posetFromPoint x)) ∧
      h.streetWeakEquivalences (h.posetMap (posetToPoint P)) := by
  have : realizationWeakEquivalences.{0}.HasTwoOutOfThreeProperty := kq.twoOutOfThree
  have := kq.weakEquivalences_retracts
  have : h.streetWeakEquivalences.HasTwoOutOfThreeProperty :=
    inferInstanceAs (realizationWeakEquivalences.inverseImage h.streetNerve).HasTwoOutOfThreeProperty
  have : h.streetWeakEquivalences.IsStableUnderRetracts :=
    inferInstanceAs (realizationWeakEquivalences.inverseImage h.streetNerve).IsStableUnderRetracts
  have : h.streetWeakEquivalences.ContainsIdentities :=
    inferInstanceAs (realizationWeakEquivalences.inverseImage h.streetNerve).ContainsIdentities
  apply retraction_weakEquivalences h.streetWeakEquivalences
  · rw [← h.posetMap_comp, poset_point_retraction, h.posetMap_id]
  · rw [← h.posetMap_comp]
    apply ((greatestElementPrism x hx).weakEquivalence_iff h G aw kq).mp
    change h.streetWeakEquivalences (h.posetMap (OrderHom.id : P →o P))
    rw [h.posetMap_id]
    exact h.streetWeakEquivalences.id_mem _

theorem unit_greatestElement (G : RightGrayInput h)
    (aw : SimplexComplex.AlexanderWhitneyInput h) (kq : KanQuillenPublishedInput.{0})
    {P : Type} [PartialOrder P] (x : P) (hx : ∀ y, y ≤ x) :
    realizationWeakEquivalences (h.categorificationAdjunction.unit.app (nerve P)) := by
  have : realizationWeakEquivalences.{0}.HasTwoOutOfThreeProperty := kq.twoOutOfThree
  exact (weak_component_iff realizationWeakEquivalences h.categorificationAdjunction.unit
    (nerveMap (posetFromPoint x).monotone.functor)
    (nerve_greatest_point_weakEquivalences kq x hx).1
    (h.categorified_greatest_point_weakEquivalences G aw kq x hx).1).mp
      (h.unit_of_point_iso kq (SSet.stdSimplex.isoNerve 0))

end NormalizedSimplexIdentities

end Thomason.Construction

end

section

namespace Thomason.Construction.FiniteReflectionInput

open CategoryTheory CategoryTheory.Limits StrictOmegaCategory
open scoped Simplicial

variable {n : ℕ} (r : FiniteReflectionInput n)
  (h : NormalizedSimplexIdentities) [StrictColimitsInput]

noncomputable def finitePoint : Truncated (n + 1) :=
  ⟨h.object 0, fun x => (h.object 0).dimensionLE_mono (Nat.zero_le _) (h.isTruncated 0 x)⟩

noncomputable def finitePoint_isTerminal : IsTerminal ((finitePoint (n := n) h)) := by
  apply IsTerminal.ofUniqueHom (X := (finitePoint (n := n) h))
    (fun X => h.object_zero_isTerminal.from X.val)
  intro X f
  exact h.object_zero_isTerminal.hom_ext f (h.object_zero_isTerminal.from X.val)

theorem unit_point_isIso : IsIso ((r.categorificationAdjunction h).unit.app (Δ[0])) := by
  have := (r.categorificationAdjunction h).rightAdjoint_preservesLimits
  have he : IsIso (C := Truncated (n + 1)) (r.adjunction.counit.app ((finitePoint (n := n) h))) := inferInstance
  let e₀ : r.reflect.obj ((finitePoint (n := n) h).val) ≅ finitePoint (n := n) h :=
    @asIso (Truncated (n + 1)) _ _ _ (r.adjunction.counit.app (finitePoint (n := n) h)) he
  let e : (r.categorification h).obj (Δ[0]) ≅ (finitePoint (n := n) h) :=
    r.reflect.mapIso (h.categorificationSimplexIso.app (.mk 0)) ≪≫
      e₀
  have ht : IsTerminal ((r.categorification h).obj (Δ[0])) :=
    (finitePoint_isTerminal (n := n) h).ofIso e.symm
  exact isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀
    (ht.isTerminalObj (h.finiteStreetNerve (n + 1)) _) _

theorem unit_of_point_iso (kq : KanQuillenPublishedInput.{0})
    {X : SSet.{0}} (e : (Δ[0] : SSet.{0}) ≅ X) :
    realizationWeakEquivalences ((r.categorificationAdjunction h).unit.app X) := by
  have : realizationWeakEquivalences.{0}.HasTwoOutOfThreeProperty := kq.twoOutOfThree
  have := kq.weakEquivalences_retracts
  have := r.unit_point_isIso h
  exact (weak_component_iff realizationWeakEquivalences (r.categorificationAdjunction h).unit
    e.hom (realizationWeakEquivalences.of_isIso _)
    (realizationWeakEquivalences.of_isIso _)).mp
      (realizationWeakEquivalences.of_isIso _)

theorem categorified_greatest_point_weakEquivalences
    (G : RightGrayInput h) (t : GrayTruncationInput G)
    (aw : SimplexComplex.AlexanderWhitneyInput h) (kq : KanQuillenPublishedInput.{0})
    {P : Type} [PartialOrder P] (x : P) (hx : ∀ y, y ≤ x) :
    realizationWeakEquivalences ((h.finiteStreetNerve (n + 1)).map
      (r.reflect.map (h.posetMap (posetFromPoint x)))) ∧
    realizationWeakEquivalences ((h.finiteStreetNerve (n + 1)).map
      (r.reflect.map (h.posetMap (posetToPoint P)))) := by
  have : realizationWeakEquivalences.{0}.HasTwoOutOfThreeProperty := kq.twoOutOfThree
  have := kq.weakEquivalences_retracts
  let F := h.categorification ⋙ r.reflect ⋙ h.finiteStreetNerve (n + 1)
  apply retraction_weakEquivalences realizationWeakEquivalences
  · change F.map (nerveMap (posetFromPoint x).monotone.functor) ≫
      F.map (nerveMap (posetToPoint P).monotone.functor) = 𝟙 _
    rw [← F.map_comp, ← orderNerveMap_comp, poset_point_retraction,
      orderNerveMap_id, F.map_id]
  · change realizationWeakEquivalences (F.map (nerveMap (posetToPoint P).monotone.functor) ≫
      F.map (nerveMap (posetFromPoint x).monotone.functor))
    rw [← F.map_comp, ← orderNerveMap_comp]
    apply ((greatestElementPrism x hx).finite_weakEquivalence_iff h G t r aw kq).mp
    change realizationWeakEquivalences (F.map (nerveMap (OrderHom.id : P →o P).monotone.functor))
    rw [orderNerveMap_id, F.map_id]
    exact realizationWeakEquivalences.id_mem _

theorem unit_greatestElement
    (G : RightGrayInput h) (t : GrayTruncationInput G)
    (aw : SimplexComplex.AlexanderWhitneyInput h) (kq : KanQuillenPublishedInput.{0})
    {P : Type} [PartialOrder P] (x : P) (hx : ∀ y, y ≤ x) :
    realizationWeakEquivalences ((r.categorificationAdjunction h).unit.app (nerve P)) := by
  have : realizationWeakEquivalences.{0}.HasTwoOutOfThreeProperty := kq.twoOutOfThree
  exact (weak_component_iff realizationWeakEquivalences (r.categorificationAdjunction h).unit
    (nerveMap (posetFromPoint x).monotone.functor)
    (nerve_greatest_point_weakEquivalences kq x hx).1
    (r.categorified_greatest_point_weakEquivalences h G t aw kq x hx).1).mp
      (r.unit_of_point_iso h kq (SSet.stdSimplex.isoNerve 0))

end Thomason.Construction.FiniteReflectionInput

end

section

namespace Thomason.Construction

open CategoryTheory StrictOmegaCategory Opposite

theorem isIso_of_empty_levels {X Y : SSet.{0}} (f : X ⟶ Y)
    (hx : ∀ m, IsEmpty (X.obj m)) (hy : ∀ m, IsEmpty (Y.obj m)) : IsIso f := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro m
  rw [isIso_iff_bijective]
  constructor
  · intro x
    exact (hx m).false x |>.elim
  · intro y
    exact (hy m).false y |>.elim

namespace NormalizedSimplexIdentities

variable (h : NormalizedSimplexIdentities) [StrictColimitsInput]

theorem unit_empty_isIso (P : Type) [PartialOrder P] [IsEmpty P] :
    IsIso (h.categorificationAdjunction.unit.app (nerve P)) := by
  apply isIso_of_empty_levels
  · intro m
    exact ⟨fun s => isEmptyElim (s.obj 0)⟩
  · intro m
    refine ⟨fun f => ?_⟩
    let x := f.toFun (SimplexComplex.vertex h 0)
    exact isEmptyElim (h.posetObjectsEquiv P
      ((h.categorification.obj (nerve P)).boundaryObject false x))

end NormalizedSimplexIdentities

namespace FiniteReflectionInput

variable {n : ℕ} (r : FiniteReflectionInput n)
  (h : NormalizedSimplexIdentities) [StrictColimitsInput]

theorem unit_empty_isIso (P : Type) [PartialOrder P] [IsEmpty P] :
    IsIso ((r.categorificationAdjunction h).unit.app (nerve P)) := by
  apply isIso_of_empty_levels
  · intro m
    exact ⟨fun s => isEmptyElim (s.obj 0)⟩
  · intro m
    refine ⟨fun f => ?_⟩
    let x := f.toFun (SimplexComplex.vertex h 0)
    exact isEmptyElim (r.posetObjectsEquiv h P
      (((r.categorification h).obj (nerve P)).val.boundaryObject false x))

end FiniteReflectionInput
end Thomason.Construction

end

section

namespace Thomason.Construction.StrictOmegaCategory

open CategoryTheory CategoryTheory.Limits

namespace TruncatedFilteredColimit

variable {J : Type} [Category.{0} J] [IsFiltered J] (n : ℕ)
    (F : J ⥤ Truncated.{0} n)

theorem isTruncated :
    (FilteredColimit.category (F ⋙ inclusion n)).IsTruncated n := by
  intro x
  obtain ⟨j, y, rfl⟩ := FilteredColimit.exists_representative (F ⋙ inclusion n) x
  constructor
  · change FilteredColimit.face (F ⋙ inclusion n) false n
      (FilteredColimit.ι (F ⋙ inclusion n) j y) = _
    rw [FilteredColimit.face_ι]
    exact congrArg (FilteredColimit.ι (F ⋙ inclusion n) j) ((F.obj j).property y).1
  · change FilteredColimit.face (F ⋙ inclusion n) true n
      (FilteredColimit.ι (F ⋙ inclusion n) j y) = _
    rw [FilteredColimit.face_ι]
    exact congrArg (FilteredColimit.ι (F ⋙ inclusion n) j) ((F.obj j).property y).2

noncomputable def cocone : Cocone F where
  pt := ⟨FilteredColimit.category (F ⋙ inclusion n), isTruncated n F⟩
  ι := {
    app j := FilteredColimit.leg (F ⋙ inclusion n) j
    naturality _j _k f := (FilteredColimit.cocone (F ⋙ inclusion n)).w f }

noncomputable def underlyingIsColimit :
    IsColimit ((inclusion n).mapCocone (cocone n F)) :=
  FilteredColimit.isColimit (F ⋙ inclusion n)

noncomputable def isColimit : IsColimit (cocone n F) :=
  isColimitOfReflects (inclusion n) (underlyingIsColimit n F)

end TruncatedFilteredColimit

instance inclusion_preservesFilteredColimitsOfShape {J : Type} [Category.{0} J]
    [IsFiltered J] (n : ℕ) : PreservesColimitsOfShape J (inclusion.{0} n) where
  preservesColimit {F} := preservesColimit_of_preserves_colimit_cocone
    (TruncatedFilteredColimit.isColimit n F)
    (TruncatedFilteredColimit.underlyingIsColimit n F)

end Thomason.Construction.StrictOmegaCategory

end

section

namespace Thomason.Construction.StrictOmegaCategory

open CategoryTheory CategoryTheory.Limits

attribute [local instance] Cardinal.fact_isRegular_aleph0

instance inclusion_preservesFilteredColimits (n : ℕ) :
    PreservesFilteredColimitsOfSize.{0,0} (inclusion.{0} n) where
  preserves_filtered_colimits _J := inferInstance

instance inclusion_finitelyAccessible (n : ℕ) :
    (inclusion.{0} n).IsFinitelyAccessible.{0} :=
  Functor.IsFinitelyAccessible_iff_preservesFilteredColimitsOfSize.mpr inferInstance

instance truncated_locallyFinitelyPresentable (n : ℕ) :
    IsCardinalLocallyPresentable.{0} (Truncated.{0} n) Cardinal.aleph0 :=
  (IntelligentTruncation.adjunction n).isCardinalLocallyPresentable Cardinal.aleph0

instance truncated_locallyPresentable (n : ℕ) :
    IsLocallyPresentable.{0} (Truncated.{0} n) where
  exists_cardinal := ⟨Cardinal.aleph0, inferInstance, inferInstance⟩

instance truncated_globe_finitelyPresentable (n k : ℕ) :
    IsFinitelyPresentable.{0} ((IntelligentTruncation.functor n).obj (Globe.category k)) :=
  (IntelligentTruncation.adjunction n).isCardinalPresentable_leftAdjoint_obj
    Cardinal.aleph0 (Globe.category k)

end Thomason.Construction.StrictOmegaCategory

end

end OAI
