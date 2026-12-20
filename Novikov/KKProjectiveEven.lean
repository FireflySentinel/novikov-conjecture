module

public import Novikov.KK
public import Novikov.KKProjective
public import Novikov.RationalWittLComparison
public import Mathlib.Algebra.Category.Grp.Ulift

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Bost.KK Bost.Criterion

namespace Novikov.KK

variable {G : Type} [Group G] [TopologicalSpace G]

def F0ProjectiveComponent (X : StarObj.{0} ℂ G) :
    ((F0 (G := G)) ⋙ AddCommGrpCat.uliftFunctor.{1,0}).obj X ≅ (projectiveF 0).obj X := by
  let e := (reducedWittSymmetricLEquiv (representative X)).toAddEquiv
  refine {
    hom := (F0ProjectiveComparison (G := G)).app X
    inv := AddCommGrpCat.ofHom {
      toFun := fun a => ULift.up (e.symm a)
      map_zero' := congrArg ULift.up e.symm.map_zero
      map_add' := fun a b => congrArg ULift.up (e.symm.map_add a b) }
    hom_inv_id := by
      ext a
      change ULift.up ((reducedWittSymmetricLEquiv (representative X)).symm
        (reducedWittToSymmetricL (representative X) a.down))=a
      rw [← reducedWittSymmetricLEquiv_toLinearMap]
      exact congrArg ULift.up (LinearEquiv.symm_apply_apply _ a.down)
    inv_hom_id := by
      ext a
      change reducedWittToSymmetricL (representative X) ((reducedWittSymmetricLEquiv (representative X)).symm a)=a
      rw [← reducedWittSymmetricLEquiv_toLinearMap]
      exact LinearEquiv.apply_symm_apply _ a }

def F0ProjectiveIso : (F0 (G := G) ⋙ AddCommGrpCat.uliftFunctor.{1,0}) ≅ projectiveF 0 :=
  NatIso.ofComponents (F0ProjectiveComponent (G := G)) (fun f => (F0ProjectiveComparison (G := G)).naturality f)

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

def F0LiftUlift : Obj.{0} ℂ G ⥤ AddCommGrpCat.{1} :=
  (F0Lift (G := G)) ⋙ AddCommGrpCat.uliftFunctor.{1,0}

instance : (F0LiftUlift (G := G)).Additive :=
  inferInstanceAs (((F0Lift (G := G)) ⋙ AddCommGrpCat.uliftFunctor.{1,0}).Additive)

def F0LiftUliftRestriction : toKK ⋙ F0LiftUlift (G := G) ≅
    F0 (G := G) ⋙ AddCommGrpCat.uliftFunctor.{1,0} :=
  NatIso.ofComponents (fun X => eqToIso (congrArg AddCommGrpCat.uliftFunctor.{1,0}.obj (F0Lift_obj X)))
    (fun {X Y} f => by
      change AddCommGrpCat.uliftFunctor.{1,0}.map ((F0Lift (G := G)).map (toKK.map f)) ≫ _ = _
      have h := F0Lift_map_ofHom f
      rw [h]
      rfl)

def projectiveEvenLiftComparison (k : ℤ) : toKK ⋙ F0LiftUlift (G := G) ≅ projectiveF (2*k) :=
  F0LiftUliftRestriction ≪≫ F0ProjectiveIso ≪≫ projectiveFComplexPeriodicityIterate 0 k ≪≫
    eqToIso (congrArg (projectiveF (G := G)) (zero_add _))

theorem projectiveEvenLift_coneExact {t : Bost.MeyerNest.Stable.CTri
    (Bost.MeyerNest.KKCone.S : Obj.{0} ℂ G ⥤ _)}
    (ht : Bost.MeyerNest.KKCone.coneClass.mem t) :
    Function.Exact ((F0LiftUlift (G := G)).map t.u) ((F0LiftUlift (G := G)).map t.v) ∧
    Function.Exact ((F0LiftUlift (G := G)).map t.v) ((F0LiftUlift (G := G)).map t.w) ∧
    Function.Exact ((F0LiftUlift (G := G)).map (Bost.MeyerNest.KKCone.S.map t.w))
      ((F0LiftUlift (G := G)).map t.u) := by
  have liftExact {A B C : Obj.{0} ℂ G} {f : A ⟶ B} {g : B ⟶ C}
      (h : Function.Exact ((F0Lift (G := G)).map f) ((F0Lift (G := G)).map g)) :
      Function.Exact ((F0LiftUlift (G := G)).map f) ((F0LiftUlift (G := G)).map g) := by
    rintro ⟨x⟩
    change ULift.up ((F0Lift (G := G)).map g x)=0 ↔
      ∃ y : ULift.{1} ((F0Lift (G := G)).obj A), ULift.up ((F0Lift (G := G)).map f y.down)=ULift.up x
    constructor
    · intro hx
      have hx' : (F0Lift (G := G)).map g x=0 := ULift.up.inj hx
      obtain ⟨y,hy⟩ := (h x).mp hx'
      exact ⟨ULift.up y,congrArg ULift.up hy⟩
    · rintro ⟨⟨y⟩,hy⟩
      exact congrArg ULift.up ((h x).mpr ⟨y,ULift.up.inj hy⟩)
  obtain ⟨h₁,h₂,h₃⟩ := F0Lift_exact_on_coneClass ht
  exact ⟨liftExact h₁,liftExact h₂,liftExact h₃⟩

instance {ι : Type} [Countable ι] : PreservesColimitsOfShape (Discrete ι) (F0LiftUlift (G := G)) :=
  inferInstanceAs (PreservesColimitsOfShape (Discrete ι)
    ((F0Lift (G := G)) ⋙ AddCommGrpCat.uliftFunctor.{1,0}))

end Novikov.KK
