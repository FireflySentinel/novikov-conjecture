module

public import Novikov.LFormationTorusFunctor
public import Novikov.LFormationEvaluationData
public import Novikov.WittLComparison

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open Matrix
open scoped Classical Matrix

namespace Novikov

open ProjectiveLFunctor AdditiveAdjoint AdditiveAdjoint.SplitFormation Banach

universe u

variable {R : Type u} [Ring R] [StarRing R]
  {ι : Type} [Fintype ι] (a : HermitianFormData R ι)
  (U : a.Isometry a)

theorem hermitianTorus_symmetric :
    pairingTranspose (ringAdjoint R) (hermitianDegreeZeroIso a).hom=(hermitianDegreeZeroIso a).hom := by
  apply Karoubi.hom_ext
  change matrixAsMorphism a.inverseᴴ=matrixAsMorphism a.inverse
  rw [a.inverse_selfAdjoint]

theorem hermitianTorus_unitary :
    projectiveAdjoint (ringAdjoint R) (hermitianProjectiveIso U).hom≫(hermitianDegreeZeroIso a).hom≫
      (hermitianProjectiveIso U).hom=(hermitianDegreeZeroIso a).hom := by
  apply Karoubi.hom_ext
  change matrixAsMorphism (U.forwardᴴ)≫matrixAsMorphism a.inverse≫matrixAsMorphism U.forward=
    matrixAsMorphism a.inverse
  rw [matrixAsMorphism_comp,matrixAsMorphism_comp,U.preserves_inverse]

def hermitianTorusFormation (H : ProjectiveHomUniqueHalf (C:=RingFree R)) :
    SplitFormation (ringAdjoint R) (hermitianProjective a) (hermitianProjective a) :=
  torusFormation (ringAdjoint R) H (hermitianDegreeZeroIso a) (hermitianProjectiveIso U)
    (hermitianTorus_symmetric a) (hermitianTorus_unitary a U)

theorem hermitianTorus_differential (H : ProjectiveHomUniqueHalf (C:=RingFree R)) :
    projectiveMorphismMatrix (hermitianTorusFormation a U H).differential=U.forward-a.projection := by
  ext i j
  change U.forward i j + -(a.projection i j) = U.forward i j-a.projection i j
  rw [sub_eq_add_neg]

theorem hermitianTorus_pairing (H : ProjectiveHomUniqueHalf (C:=RingFree R)) :
    projectiveMorphismMatrix (hermitianTorusFormation a U H).pairing=(U.forward+a.projection)*a.inverse := rfl

def hermitianTorusClass (H : ProjectiveHomUniqueHalf (C:=RingFree R)) : RingL R 1 :=
  (hermitianTorusFormation a U H).lClass

set_option backward.isDefEq.respectTransparency false in
theorem hermitianTorus_map {S : Type u} [Ring S] [StarRing S] (f : R→⋆ₙ+* S)
    (H : ProjectiveHomUniqueHalf (C:=RingFree R)) (H' : ProjectiveHomUniqueHalf (C:=RingFree S)) :
    ringLMap f 1 (hermitianTorusClass a U H)=hermitianTorusClass (a.map f) (U.map f) H' := by
  let E := entrywiseAdjointMap f
  let x := hermitianTorusFormation a U H
  let y := hermitianTorusFormation (a.map f) (U.map f) H'
  have h : ringLMap f 1 x.lClass=(x.map E.duality).lClass := x.map_class E.duality
  change ringLMap f 1 x.lClass=y.lClass
  rw [h]
  apply SplitFormation.class_congr
  · apply projectiveMorphismMatrix_injective
    change (projectiveMorphismMatrix x.differential).map f=projectiveMorphismMatrix y.differential
    rw [hermitianTorus_differential,hermitianTorus_differential]
    ext i j
    exact map_sub f _ _
  · apply projectiveMorphismMatrix_injective
    change matrixHom ((E.projectiveDualIso (hermitianProjective a)).inv≫E.projectiveFunctor.map x.pairing).f=
      projectiveMorphismMatrix y.pairing
    rw [E.projectiveDualIso_pairing_f]
    change (projectiveMorphismMatrix x.pairing).map f=projectiveMorphismMatrix y.pairing
    rw [hermitianTorus_pairing,hermitianTorus_pairing,Matrix.map_mul]
    congr 1
    ext i j
    exact map_add f _ _

theorem hermitianTorus_id (H : ProjectiveHomUniqueHalf (C:=RingFree R)) :
    (hermitianTorusFormation a (HermitianFormData.Isometry.refl a) H).lClass=0 := by
  exact torus_identity_class (ringAdjoint R) H (hermitianDegreeZeroIso a) (hermitianTorus_symmetric a)

end Novikov
