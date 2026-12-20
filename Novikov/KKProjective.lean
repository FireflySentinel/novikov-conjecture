module

public import Novikov.KKFunctor
public import Novikov.ReducedProjectiveLPeriodicity
public import Novikov.ComplexRingLPeriodicity
public import Novikov.ReducedProjectiveLFunctoriality

@[expose] public section

noncomputable section

open CategoryTheory Bost.KK Bost.Criterion
open scoped TensorProduct

namespace Novikov

section Functoriality

variable {X Y : Type}
  [NonUnitalRing X] [StarRing X] [Module ℂ X] [IsScalarTower ℂ X X] [SMulCommClass ℂ X X] [StarModule ℂ X]
  [NonUnitalRing Y] [StarRing Y] [Module ℂ Y] [IsScalarTower ℂ Y Y] [SMulCommClass ℂ Y Y] [StarModule ℂ Y]

theorem reducedWittToSymmetricL_natural (f : X →⋆ₙₐ[ℂ] Y) (x : ReducedRationalWitt X) :
    reducedProjectiveRationalLMap f 0 (reducedWittToSymmetricL X x) =
      reducedWittToSymmetricL Y (reducedRationalWittMap f x) := by
  apply Subtype.ext
  exact DFunLike.congr_fun (rationalWittToSymmetricL_natural (Unitization.starMap f).toRingHom
    (map_star (Unitization.starMap f))) x.val

end Functoriality

namespace KK

variable {G : Type} [Group G] [TopologicalSpace G]

def projectiveF (n : ℤ) : StarObj.{0} ℂ G ⥤ AddCommGrpCat.{1} where
  obj X := AddCommGrpCat.of (ReducedProjectiveRationalL (representative X) n)
  map f := AddCommGrpCat.ofHom (reducedProjectiveRationalLMap (crossedMap f) n).toAddMonoidHom
  map_id X := by
    rw [crossedMap_id, reducedProjectiveRationalLMap_id]
    rfl
  map_comp f g := by
    rw [crossedMap_comp, reducedProjectiveRationalLMap_comp]
    rfl

def projectiveFPeriodicity (n : ℤ) : projectiveF (G := G) n ≅ projectiveF (n+4) :=
  NatIso.ofComponents (fun X => (reducedProjectiveLPeriodicity (representative X) n).toAddEquiv.toAddCommGrpIso)
    (fun {X _} f => by
      ext a
      exact (DFunLike.congr_fun (reducedProjectiveLPeriodicity_natural (representative X) (crossedMap f) n) a).symm)

def projectiveFComplexPeriodicity (n : ℤ) : projectiveF (G := G) n ≅ projectiveF (n+2) :=
  NatIso.ofComponents
    (fun X => (reducedComplexProjectiveLPeriodicity (representative X) n).toAddEquiv.toAddCommGrpIso)
    (fun {X _} f => by
      ext a
      exact (DFunLike.congr_fun
        (reducedComplexProjectiveLPeriodicity_natural (representative X) (crossedMap f) n) a).symm)

def projectiveFComplexPeriodicityNat (n : ℤ) :
    ∀ k : ℕ, projectiveF (G := G) n ≅ projectiveF (n+2*k)
  | 0 => eqToIso (congrArg (projectiveF (G := G)) (by omega))
  | k+1 => projectiveFComplexPeriodicityNat n k ≪≫ projectiveFComplexPeriodicity (n+2*k) ≪≫
      eqToIso (congrArg (projectiveF (G := G)) (by omega))

def projectiveFComplexPeriodicityIterate (n k : ℤ) : projectiveF (G := G) n ≅ projectiveF (n+2*k) :=
  if h : 0 ≤ k then
    projectiveFComplexPeriodicityNat n k.toNat ≪≫
      eqToIso (congrArg (projectiveF (G := G)) (by omega))
  else (projectiveFComplexPeriodicityNat (n+2*k) (-k).toNat ≪≫
    eqToIso (congrArg (projectiveF (G := G)) (by omega))).symm

def F0ProjectiveComparison : (F0 (G := G) ⋙ AddCommGrpCat.uliftFunctor.{1,0}) ⟶ projectiveF 0 where
  app X := AddCommGrpCat.ofHom
    { toFun := fun x => reducedWittToSymmetricL (representative X) x.down
      map_zero' := map_zero _
      map_add' x y := map_add _ x.down y.down }
  naturality {_ _} f := by
    ext x
    exact (reducedWittToSymmetricL_natural (crossedMap f) x.down).symm

end KK

end Novikov
