module

public import OAI.CategoryTheory.Thomason.Simplicial.LoopDimensionShift
public import OAI.CategoryTheory.Thomason.Strict.StrictIsomorphisms
public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import Mathlib.CategoryTheory.MorphismProperty.WeakFactorizationSystem
public import Mathlib.CategoryTheory.Presentable.LocallyPresentable
public import Mathlib.CategoryTheory.SmallObject.Basic

@[expose] public section

namespace OAI

section

namespace Thomason.Construction

open CategoryTheory HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

structure KanQuillenPublishedInput : Prop where
  twoOutOfThree : realizationWeakEquivalences.{u}.HasTwoOutOfThreeProperty
  cofibrationFactorization : MorphismProperty.IsWeakFactorizationSystem
    (MorphismProperty.monomorphisms SSet.{u})
    (J.rlp ⊓ realizationWeakEquivalences.{u})
  fibrationFactorization : MorphismProperty.IsWeakFactorizationSystem
    (MorphismProperty.monomorphisms SSet.{u} ⊓ realizationWeakEquivalences.{u}) J.rlp

namespace KanQuillenPublishedInput

variable (kq : KanQuillenPublishedInput.{u})

@[instance_reducible]
noncomputable def model : ModelCategory SSet.{u} := by
  letI : CategoryWithWeakEquivalences SSet.{u} := ⟨realizationWeakEquivalences⟩
  letI : (weakEquivalences SSet.{u}).HasTwoOutOfThreeProperty := kq.twoOutOfThree
  letI : MorphismProperty.IsWeakFactorizationSystem
      (cofibrations SSet.{u}) (trivialFibrations SSet.{u}) := kq.cofibrationFactorization
  letI : MorphismProperty.IsWeakFactorizationSystem
      (trivialCofibrations SSet.{u}) (fibrations SSet.{u}) := kq.fibrationFactorization
  exact ModelCategory.mk' SSet.{u}

include kq

theorem trivialFibrations_eq_boundary_rlp :
    J.rlp ⊓ realizationWeakEquivalences.{u} = I.rlp := by
  have := kq.cofibrationFactorization
  exact (MorphismProperty.rlp_eq_of_wfs
    (MorphismProperty.monomorphisms SSet.{u}) _).symm.trans SSet.rlp_monomorphisms

end KanQuillenPublishedInput

namespace NormalizedSimplexIdentities

variable (h : NormalizedSimplexIdentities)

noncomputable def thomasonRight : StrictOmegaCategory.{0} ⥤ SSet.{0} :=
  h.streetNerve ⋙ SSet.ex ⋙ SSet.ex

noncomputable def thomasonFibrations : MorphismProperty StrictOmegaCategory.{0} :=
  J.rlp.inverseImage h.thomasonRight

noncomputable def thomasonCofibrations : MorphismProperty StrictOmegaCategory.{0} :=
  (h.thomasonFibrations ⊓ h.streetWeakEquivalences).llp

theorem thomason_trivialFibrations_eq_boundary_lifting
    (kq : KanQuillenPublishedInput.{0})
    (hj : ∀ X, realizationWeakEquivalences.{0} (canonicalExtension.app X)) :
    h.thomasonFibrations ⊓ h.streetWeakEquivalences =
      I.rlp.inverseImage h.thomasonRight := by
  have := kq.twoOutOfThree
  apply MorphismProperty.ext
  intro C D f
  change (J.rlp (h.thomasonRight.map f) ∧
    realizationWeakEquivalences (h.streetNerve.map f)) ↔ I.rlp (h.thomasonRight.map f)
  rw [← kq.trivialFibrations_eq_boundary_rlp]
  change (_ ∧ _) ↔ (_ ∧ realizationWeakEquivalences (h.thomasonRight.map f))
  apply and_congr Iff.rfl
  exact (realization_ex_twice_iff hj (h.streetNerve.map f)).symm

end NormalizedSimplexIdentities
end Thomason.Construction

end

section

namespace Thomason.Construction

open CategoryTheory CategoryTheory.Limits

structure PublishedSimplicialGluingInput : Prop where
  glue {A B C P A' B' C' P' : SSet.{0}}
    {i : A ⟶ B} {j : A ⟶ C} {b : B ⟶ P} {c : C ⟶ P}
    {i' : A' ⟶ B'} {j' : A' ⟶ C'} {b' : B' ⟶ P'} {c' : C' ⟶ P'}
    (hp : IsPushout i j b c) (hp' : IsPushout i' j' b' c')
    [Mono i] [Mono i']
    (fA : A ⟶ A') (fB : B ⟶ B') (fC : C ⟶ C') (fP : P ⟶ P')
    (hi : i ≫ fB = fA ≫ i') (hj : j ≫ fC = fA ≫ j')
    (hb : b ≫ fP = fB ≫ b') (hc : c ≫ fP = fC ≫ c')
    (hA : realizationWeakEquivalences fA) (hB : realizationWeakEquivalences fB)
    (hC : realizationWeakEquivalences fC) : realizationWeakEquivalences fP

namespace PublishedSimplicialGluingInput

variable (g : PublishedSimplicialGluingInput)

include g

theorem common_source {A B C P X : SSet.{0}}
    {i : A ⟶ B} {j : A ⟶ C} {b : B ⟶ P} {c : C ⟶ P}
    (hp : IsPushout i j b c) [Mono i]
    (fA : X ⟶ A) (fB : X ⟶ B) (fC : X ⟶ C) (fP : X ⟶ P)
    (hi : fA ≫ i = fB) (hj : fA ≫ j = fC)
    (hb : fB ≫ b = fP) (hc : fC ≫ c = fP)
    (hA : realizationWeakEquivalences fA) (hB : realizationWeakEquivalences fB)
    (hC : realizationWeakEquivalences fC) : realizationWeakEquivalences fP := by
  have htop : IsPushout (𝟙 X) (𝟙 X) (𝟙 X) (𝟙 X) := IsPushout.of_id_fst
  exact g.glue htop hp fA fB fC fP
    (by simpa using hi.symm) (by simpa using hj.symm)
    (by simpa using hb.symm) (by simpa using hc.symm) hA hB hC

end PublishedSimplicialGluingInput
end Thomason.Construction

end

section

namespace Thomason.Construction

open CategoryTheory CategoryTheory.Limits

universe u

variable {C : Type u} [Category.{0} C] [IsLocallyPresentable.{0} C]
    {ι : Type} {A B : ι → C}

theorem smallFamily_hasSmallObjectArgument (f : ∀ i, A i ⟶ B i) :
    (MorphismProperty.ofHoms f).HasSmallObjectArgument.{0} := by
  have : HasColimitsOfSize.{0,0} C := by
    obtain ⟨κ, _, hC⟩ := IsLocallyPresentable.exists_cardinal.{0} C
    exact hC.toHasColimitsOfSize
  obtain ⟨κ, hκ, hA⟩ :=
    ObjectProperty.le_isCardinalPresentable.{0} (ObjectProperty.ofObj A)
  let : Fact κ.IsRegular := hκ
  have : Nonempty κ.ord.ToType := by simpa using hκ.out.ne_zero
  let := WellFoundedLT.toOrderBot κ.ord.ToType
  refine ⟨κ, inferInstance, inferInstance, ?_⟩
  refine { preservesColimit := ?_ }
  rintro _ _ _ _ _ ⟨j⟩ _g hg
  have : IsCardinalPresentable (A j) κ := hA _ (ObjectProperty.ofObj_apply A j)
  let := (coyoneda.obj (Opposite.op (A j))).preservesColimitsOfShape_of_isCardinalAccessible
    κ κ.ord.ToType
  exact (inferInstance : PreservesColimit hg.F (coyoneda.obj (Opposite.op (A j))))

theorem smallFamily_weakFactorizationSystem (f : ∀ i, A i ⟶ B i) :
    MorphismProperty.IsWeakFactorizationSystem
      (MorphismProperty.ofHoms f).rlp.llp (MorphismProperty.ofHoms f).rlp := by
  let := smallFamily_hasSmallObjectArgument f
  exact { rlp := (MorphismProperty.ofHoms f).rlp_llp_rlp, llp := rfl }

end Thomason.Construction

end

section

namespace Thomason.Construction

open CategoryTheory CategoryTheory.MorphismProperty

universe v u

variable {C : Type u} [Category.{v} C] (W F : MorphismProperty C)
    [W.HasTwoOutOfThreeProperty] [IsWeakFactorizationSystem F.llp F]

theorem leftLifting_eq_cofibration_inter_weak (h : F.llp ≤ W) :
    F.llp = (F ⊓ W).llp ⊓ W := by
  apply le_antisymm
  · intro X Y f hf
    exact ⟨antitone_llp inf_le_left f hf, h f hf⟩
  · intro X Y f hf
    let d := factorizationData F.llp F f
    have hiw : W d.i := h d.i d.hi
    have hpw : W d.p := by
      apply W.of_precomp d.i d.p hiw
      simpa only [d.fac] using hf.2
    let : HasLiftingProperty f d.p := hf.1 d.p ⟨d.hp, hpw⟩
    let sq : CommSq d.i f d.p (𝟙 Y) := ⟨d.fac.trans (Category.comp_id f).symm⟩
    let r : RetractArrow f d.i := {
      i := Arrow.homMk (𝟙 X) sq.lift ((Category.id_comp d.i).trans sq.fac_left.symm)
      r := Arrow.homMk (𝟙 X) d.p ((Category.id_comp f).trans d.fac.symm)
      retract := by
        apply Arrow.hom_ext
        · simp
        · exact sq.fac_right }
    exact F.llp.of_retract r d.hi

theorem weakCofibration_factorization_of_leftLifting_weak (h : F.llp ≤ W) :
    IsWeakFactorizationSystem ((F ⊓ W).llp ⊓ W) F := by
  rw [← leftLifting_eq_cofibration_inter_weak W F h]
  infer_instance

end Thomason.Construction

end

end OAI
