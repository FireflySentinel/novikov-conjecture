module

public import Novikov.BanachConeAlgebra
public import Novikov.BanachConeWittBasic
public import Novikov.BanachWittExact

@[expose] public section

noncomputable section

open scoped Classical unitInterval

namespace Novikov.Banach

open Novikov.LTheory Novikov.KK

variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [StarRing A] [ContinuousStar A] [StarModule ℂ A] [CompleteSpace A]

variable {B : Type*} [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
  [StarRing B] [ContinuousStar B] [StarModule ℂ B] [CompleteSpace B]
  (f : A →⋆ₙₐ[ℂ] B)

omit [CompleteSpace B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [ContinuousStar B] [StarModule ℂ B] in
theorem idealConeKernelWitt_subsingleton (hc : Continuous f) : Subsingleton (ReducedRationalWitt (PathCone (nonUnitalKernel f))) := by
  let : CompleteSpace (nonUnitalKernel f) := nonUnitalKernel_complete f hc
  exact pathConeWitt_subsingleton (A:=nonUnitalKernel f)

abbrev idealConeWitt_subsingleton (hc : Continuous f) (hf : Function.Surjective f) :=
  @reducedWitt_subsingleton_of_exact (IdealCone f) (PathSuspension (PathCone B)) (PathCone (nonUnitalKernel f))
    (idealConeRing f) (idealConeModule f) (idealConeScalarTower f) (idealConeSmulComm f)
    (idealConeStarRing f) (idealConeStarModule f)
    (pathBoundaryRing (A:=PathCone B) {0,1}) (pathBoundaryModule (A:=PathCone B) {0,1})
    (pathBoundaryScalarTower (A:=PathCone B) {0,1}) (pathBoundarySmulComm (A:=PathCone B) {0,1})
    (pathBoundaryStarRing (A:=PathCone B) {0,1}) (pathBoundaryStarModule (A:=PathCone B) {0,1})
    (pathBoundaryRing (A:=nonUnitalKernel f) {1}) (pathBoundaryModule (A:=nonUnitalKernel f) {1})
    (pathBoundaryScalarTower (A:=nonUnitalKernel f) {1}) (pathBoundarySmulComm (A:=nonUnitalKernel f) {1})
    (pathBoundaryStarRing (A:=nonUnitalKernel f) {1}) (pathBoundaryStarModule (A:=nonUnitalKernel f) {1})
    (idealConeToSuspension f)
    (idealConeToSuspension_surjective f hc hf) (idealConeKernelEquiv f)
    (idealConeKernelWitt_subsingleton f hc) (pathConeSuspensionWitt_subsingleton (A:=B))

end Novikov.Banach
