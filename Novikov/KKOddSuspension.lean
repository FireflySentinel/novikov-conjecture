module

public import Novikov.KKSuspendedLift
public import Novikov.KKBott
public import Bost.KK.SuspensionFullyFaithful

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Bost Bost.KK Bost.MeyerNest
open scoped ZeroAtInfty

namespace Novikov.KK

variable {G : Type} [Group G] [TopologicalSpace G]

def F0RealSuspensionEquiv (X : Obj.{0} ℂ G) :
    (F0 (G := G)).obj (X.susp : StarObj ℂ G) ≃+
      ReducedRationalWitt C₀(ℝ, representative (X : StarObj ℂ G)) :=
  (F0EuclideanSuspensionEquiv 1 X).trans
    (reducedRationalWittEquiv (reparametrizeC0 (Homeomorph.funUnique (Fin 1) ℝ).symm))

theorem F0RealSuspensionEquiv_natural {X Y : Obj.{0} ℂ G} (f : EquivHom X Y)
    (a : (F0 (G := G)).obj (X.susp : StarObj ℂ G)) :
    F0RealSuspensionEquiv Y ((F0 (G := G)).map (X := (X.susp : StarObj ℂ G))
      (Y := (Y.susp : StarObj ℂ G)) f.susp a) =
    reducedRationalWittMap
      (postcomposeC0 (crossedMap (X := (X : StarObj ℂ G)) (Y := (Y : StarObj ℂ G)) f)
        (CrossedProduct.continuous_coefficientLinearMap f.toHom.toNonUnitalAlgHom f.norm_le))
      (F0RealSuspensionEquiv X a) := by
  let k := crossedMap (X := (X : StarObj ℂ G)) (Y := (Y : StarObj ℂ G)) f
  let hk : Continuous k :=
    CrossedProduct.continuous_coefficientLinearMap f.toHom.toNonUnitalAlgHom f.norm_le
  have h := congrArg (fun g => reducedRationalWittMap g (F0EuclideanSuspensionEquiv 1 X a))
    (reparametrizeC0_postcompose (Homeomorph.funUnique (Fin 1) ℝ).symm k hk)
  simpa only [F0RealSuspensionEquiv, AddEquiv.trans_apply, EquivHom.susp,
    F0EuclideanSuspensionEquiv_natural, reducedRationalWittEquiv_apply,
    reducedRationalWittMap_comp, AddMonoidHom.comp_apply] using h

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

instance oddLift_preservesCountable {ι : Type} [Countable ι] :
    PreservesColimitsOfShape (Discrete ι) (oddLift (G := G)) := by
  let : (suspension.{0,0} (G := G) (𝕜 := ℂ)).IsEquivalence := {}
  exact inferInstanceAs (PreservesColimitsOfShape (Discrete ι)
    (suspension ⋙ F0LiftUlift (G := G)))

def liftedSuspensionEquiv (X : Obj.{0} ℂ G) :
    (oddLift (G := G)).obj X ≃+
      ReducedRationalWitt C₀(ℝ, representative (X : StarObj ℂ G)) where
  toFun a := F0RealSuspensionEquiv X a.down
  invFun b := ULift.up ((F0RealSuspensionEquiv X).symm b)
  left_inv a := congrArg ULift.up ((F0RealSuspensionEquiv X).symm_apply_apply a.down)
  right_inv b := (F0RealSuspensionEquiv X).apply_symm_apply b
  map_add' a b := map_add _ a.down b.down

theorem liftedSuspensionEquiv_natural {X Y : Obj.{0} ℂ G} (f : EquivHom X Y)
    (a : (oddLift (G := G)).obj X) :
    liftedSuspensionEquiv Y ((oddLift (G := G)).map (ofHom f) a) =
    reducedRationalWittMap
      (postcomposeC0 (crossedMap (X := (X : StarObj ℂ G)) (Y := (Y : StarObj ℂ G)) f)
        (CrossedProduct.continuous_coefficientLinearMap f.toHom.toNonUnitalAlgHom f.norm_le))
      (liftedSuspensionEquiv X a) := by
  have h := F0Lift_map_ofHom (X := (X.susp : StarObj ℂ G)) (Y := (Y.susp : StarObj ℂ G)) f.susp
  change F0RealSuspensionEquiv Y ((F0Lift (G := G)).map (suspension.map (ofHom f)) a.down) = _
  rw [suspension_map_ofHom]
  exact (congrArg (F0RealSuspensionEquiv Y)
    (DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom h) a.down)).trans
      (F0RealSuspensionEquiv_natural f a.down)

def projectiveOneLiftComparison
    (e : ∀ X : StarObj.{0} ℂ G, ReducedRationalWitt C₀(ℝ, representative X) ≃+
      ReducedProjectiveRationalL (representative X) 1)
    (he : ∀ {X Y : StarObj.{0} ℂ G} (f : X ⟶ Y) (x : ReducedRationalWitt C₀(ℝ, representative X)),
      e Y (reducedRationalWittMap (postcomposeC0 (crossedMap f)
        (CrossedProduct.continuous_coefficientLinearMap (EquivHom.toHom f).toNonUnitalAlgHom
          (EquivHom.norm_le f))) x) = reducedProjectiveRationalLMap (crossedMap f) 1 (e X x)) :
    toKK ⋙ oddLift (G := G) ≅ projectiveF 1 :=
  NatIso.ofComponents
    (fun X => ((liftedSuspensionEquiv (X : Obj.{0} ℂ G)).trans (e X)).toAddCommGrpIso)
    (fun {X Y} f => by
      ext a
      change e Y (liftedSuspensionEquiv (Y : Obj.{0} ℂ G)
        ((oddLift (G := G)).map (ofHom f) a)) =
        reducedProjectiveRationalLMap (crossedMap f) 1 (e X (liftedSuspensionEquiv (X : Obj.{0} ℂ G) a))
      exact (congrArg (e Y) (liftedSuspensionEquiv_natural (X := (X : Obj.{0} ℂ G))
        (Y := (Y : Obj.{0} ℂ G)) f a)).trans (he f _))

def projectiveLift (j : ℤ) : Obj.{0} ℂ G ⥤ AddCommGrpCat.{1} :=
  if j % 2 = 0 then F0LiftUlift else oddLift

instance projectiveLift_additive (j : ℤ) : (projectiveLift (G := G) j).Additive := by
  by_cases h : j % 2 = 0
  · rw [projectiveLift, ite_eq_left h]
    infer_instance
  · rw [projectiveLift, ite_eq_right h]
    infer_instance

instance projectiveLift_preservesCountable (j : ℤ) {ι : Type} [Countable ι] :
    PreservesColimitsOfShape (Discrete ι) (projectiveLift (G := G) j) := by
  by_cases h : j % 2 = 0
  · rw [projectiveLift, ite_eq_left h]
    infer_instance
  · rw [projectiveLift, ite_eq_right h]
    infer_instance

theorem projectiveLift_coneExact (j : ℤ)
    {t : Bost.MeyerNest.Stable.CTri (KKCone.S : Obj.{0} ℂ G ⥤ _)}
    (ht : KKCone.coneClass.mem t) :
    Function.Exact ((projectiveLift (G := G) j).map t.u) ((projectiveLift (G := G) j).map t.v) ∧
    Function.Exact ((projectiveLift (G := G) j).map t.v) ((projectiveLift (G := G) j).map t.w) ∧
    Function.Exact ((projectiveLift (G := G) j).map (KKCone.S.map t.w))
      ((projectiveLift (G := G) j).map t.u) := by
  by_cases h : j % 2 = 0
  · rw [projectiveLift, ite_eq_left h]
    exact projectiveEvenLift_coneExact ht
  · rw [projectiveLift, ite_eq_right h]
    exact oddLift_coneExact ht

def oddLiftSuspensionIso : suspension ⋙ oddLift (G := G) ≅ F0LiftUlift (G := G) :=
  (Functor.associator suspension suspension (F0LiftUlift (G := G))).symm ≪≫
    Functor.isoWhiskerRight (suspensionNCurryIso (G := G) (𝕜 := ℂ) 1).symm
      (F0LiftUlift (G := G)) ≪≫
    (Functor.associator (suspensionN (G := G) (𝕜 := ℂ) 2)
      (F0Lift (G := G)) AddCommGrpCat.uliftFunctor.{1,0}).symm ≪≫
    Functor.isoWhiskerRight (F0LiftBottIso (G := G) (δ := 1) zero_lt_one).symm
      AddCommGrpCat.uliftFunctor.{1,0}

def projectiveLiftSuspensionIso (j : ℤ) :
    suspension ⋙ projectiveLift (G := G) j ≅ projectiveLift (G := G) (j+1) := by
  by_cases h : j % 2 = 0
  · have h' : (j+1) % 2 ≠ 0 := by omega
    simp only [projectiveLift, ite_eq_left h, ite_eq_right h']
    exact Iso.refl _
  · have h' : (j+1) % 2 = 0 := by omega
    simp only [projectiveLift, ite_eq_right h, ite_eq_left h']
    exact oddLiftSuspensionIso

end Novikov.KK
