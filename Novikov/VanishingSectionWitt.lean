module

public import Novikov.VanishingSections

@[expose] public section

noncomputable section

open Bost WithLp
open scoped Classical Matrix

namespace Novikov.Cut

variable {G A X Y ι : Type*} [Group G] [MulAction G X] [TopologicalSpace Y] [Fintype ι] [DecidableEq ι]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [CompleteSpace A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarRing A] [CStarRing A] [StarModule ℂ A]
  (α : IsometricAction ℂ G A) [α.PreservesStar]

theorem matchingWitt_eq_scalar_of_vanishing (x : Y → ι → X) (Z : Set Y)
    [Nonempty Y] [Nonempty ι] (h : Subsingleton (ReducedRationalWitt (matchingSectionIdeal α x Z)))
    (a : RationalWitt (matchingSectionAlgebra α x Z)) :
    a = RationalWitt.map (NonUnitalStarRingHom.ofClass (matchingScalarLift α x Z))
      (RationalWitt.map (NonUnitalStarRingHom.ofClass (matchingScalarPart α x Z)) a) := by
  let B := matchingSectionAlgebra α x Z
  let C := scalarMatchingAlgebra x
  let D := matchingSectionIdeal α x Z
  let : Ring B := SubringClass.toRing B
  let : StarRing B := StarSubalgebra.starRing B
  let : Algebra ℂ B := StarSubalgebra.algebra B
  let : StarModule ℂ B := StarSubalgebra.starModule B
  let : Ring C := SubringClass.toRing C
  let : StarRing C := StarSubalgebra.starRing C
  let : Algebra ℂ C := StarSubalgebra.algebra C
  let : StarModule ℂ C := StarSubalgebra.starModule C
  let : Nontrivial C := inferInstance
  let : NonUnitalRing D := NonUnitalStarSubalgebra.toNonUnitalRing D
  let : StarRing D := StarMemClass.instStarRing D
  let : Module ℂ D := D.instModule
  let : IsScalarTower ℂ D D := D.instIsScalarTower
  let : SMulCommClass ℂ D D := D.instSMulCommClass
  let : StarModule ℂ D := StarMemClass.instStarModule ℂ D
  let f := matchingScalarPart α x Z
  let s := matchingScalarLift α x Z
  refine rationalWitt_eq_section_of_kernel_equiv (B := B) (C := C) (I := D)
    f s (matchingScalarPart_lift α x Z) ?_ h a
  exact matchingKernelEquiv α x Z

end Novikov.Cut
