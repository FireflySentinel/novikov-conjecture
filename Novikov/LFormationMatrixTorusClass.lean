module

public import Novikov.LFormationTorusUnitary
public import Novikov.LFormationHyperbolicPairingIso
public import Novikov.LFormationCircleClutchImage
public import Novikov.LFormationCanonicalMatrix

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents
open Matrix
open scoped Classical Matrix Matrix.Norms.Operator unitInterval

namespace Novikov

open Banach ProjectiveLFunctor AdditiveAdjoint AdditiveAdjoint.SplitFormation BottIndex BottPeriodicity

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [NormedAlgebra ℂ R]
  [StarRing R] [StarModule ℝ R] [StarModule ℂ R] [ContinuousStar R] [CompleteSpace R]
  {κ : Type} [Fintype κ]

local instance (priority := 1001) matrixTorusSumDecidable : DecidableEq (κ⊕κ) :=
  Classical.decEq _

local notation "J" => (freeHyperbolicPairing : Matrix (κ⊕κ) (κ⊕κ) R)
local notation "d" => ringAdjoint R

omit [NormedAlgebra ℝ R] [NormedAlgebra ℂ R] [StarRing R] [StarModule ℝ R] [StarModule ℂ R]
  [ContinuousStar R] [CompleteSpace R] in
theorem matrixTorusPairing_sq : J*J=1 :=
  (freeHyperbolicPairing_sq (ι:=κ) (R:=R)).trans (matrix_one_decEq_independent _ _)

omit [NormedAlgebra ℝ R] [NormedAlgebra ℂ R] [StarModule ℝ R] [StarModule ℂ R] [ContinuousStar R]
  [CompleteSpace R] in
theorem matrixHyperbolicUnitary_preserves_gram (a : MatrixHyperbolicUnitary R κ) :
    a.forwardᴴ*J*a.forward=J := by
  have hJ : J*J=1 := matrixTorusPairing_sq
  have hinv : a.backward*a.forward=(1 : Matrix (κ⊕κ) (κ⊕κ) R) :=
    a.inv_mul.trans (matrix_one_decEq_independent _ _)
  have h₁ : J*a.forwardᴴ=a.backward*J := by
    calc
      _ = (a.backward*a.forward)*J*a.forwardᴴ := by rw [hinv,one_mul]
      _ = a.backward*(a.forward*J*a.forwardᴴ) := by noncomm_ring
      _ = _ := by rw [a.pairing]
  have h₂ : a.forwardᴴ*J=J*a.backward := by
    calc
      _ = (J*J)*a.forwardᴴ*J := by rw [hJ,one_mul]
      _ = J*(J*a.forwardᴴ)*J := by noncomm_ring
      _ = J*(a.backward*J)*J := by rw [h₁]
      _ = J*a.backward*(J*J) := by noncomm_ring
      _ = _ := by rw [hJ,mul_one]
  rw [h₂,Matrix.mul_assoc,hinv,Matrix.mul_one]

def MatrixHyperbolicUnitary.relativePair (a : MatrixHyperbolicUnitary R κ) :
    RelativePair J :=
  ⟨(a.forward,a.backward),a.mul_inv.trans (matrix_one_decEq_independent _ _),
    a.inv_mul.trans (matrix_one_decEq_independent _ _),matrixHyperbolicUnitary_preserves_gram a⟩

omit [NormedAlgebra ℝ R] [StarModule ℝ R] in
set_option backward.isDefEq.respectTransparency false in
theorem matrixHyperbolicUnitary_torus_class (a : MatrixHyperbolicUnitary R κ)
    (H : ProjectiveHomUniqueHalf (C:=RingFree R)) :
    hermitianTorusClass (fullPairingForm J freeHyperbolicPairing_star matrixTorusPairing_sq)
      (fullPairingUnitary J freeHyperbolicPairing_star matrixTorusPairing_sq a.relativePair) H =
      freeMatrixFormation a := by
  let P := formationMatrixFreeObject (R:=R) κ
  let hP := projectiveMatrix_free P rfl
  let S := formationMatrixFreeObject (R:=R) (κ⊕κ)
  let b := fullPairingForm J freeHyperbolicPairing_star matrixTorusPairing_sq
  let B := hermitianProjective b
  let U := freeUnitaryOfMatrix hP a
  let v := fullPairingUnitary J freeHyperbolicPairing_star matrixTorusPairing_sq a.relativePair
  let V := hermitianProjectiveIso v
  let K := hermitianDegreeZeroIso b
  let J₀ := formationHyperbolicPairingIso d P
  have hB : projectiveMatrix B=(1 : Matrix (κ⊕κ) (κ⊕κ) R) := rfl
  let e : S≅B := (formationCanonicalIso hB).symm
  let w := freeHyperbolicIso hP
  have he : projectiveMorphismMatrix e.hom=(1 : Matrix (κ⊕κ) (κ⊕κ) R) := rfl
  have heAdj : projectiveMorphismMatrix (projectiveAdjoint d e.hom)=(1 : Matrix (κ⊕κ) (κ⊕κ) R) := by
    change ((projectiveMorphismMatrix e.hom : Matrix (κ⊕κ) (κ⊕κ) R)ᴴ)=(1 : Matrix (κ⊕κ) (κ⊕κ) R)
    rw [he,conjTranspose_one]
  have hPair : projectiveAdjoint d e.hom≫standardFreePairing (P:=P)≫e.hom=K.hom := by
    apply projectiveMorphismMatrix_injective
    change projectiveMorphismMatrix (projectiveAdjoint d e.hom≫standardFreePairing (P:=P)≫e.hom)=1*J
    simp only [projectiveMorphismMatrix_comp,he,heAdj,Matrix.one_mul,Matrix.mul_one]
    rfl
  have hV : a.iso.hom≫e.hom=e.hom≫V.hom := by
    apply projectiveMorphismMatrix_injective
    rw [projectiveMorphismMatrix_comp,projectiveMorphismMatrix_comp,he,a.iso_hom]
    change (1 : Matrix (κ⊕κ) (κ⊕κ) R)*a.forward=a.forward*(1 : Matrix (κ⊕κ) (κ⊕κ) R)
    rw [Matrix.one_mul,Matrix.mul_one]
  have hJ₀ : J₀.hom=formationHyperbolicPairing d P := formationHyperbolicPairingIso_hom d P
  have hE : projectiveAdjoint d (w≪≫e).hom≫J₀.hom≫(w≪≫e).hom=K.hom := by
    change projectiveAdjoint d (w.hom≫e.hom)≫J₀.hom≫(w.hom≫e.hom)=_
    rw [projectiveAdjoint_comp,hJ₀]
    calc
      _ = projectiveAdjoint d e.hom≫(projectiveAdjoint d w.hom≫formationHyperbolicPairing d P≫w.hom)≫e.hom := by
        simp only [Category.assoc]
      _ = _ := by rw [freeHyperbolicIso_pairing hP,hPair]
  have hUV : U.hom≫(w≪≫e).hom=(w≪≫e).hom≫V.hom := by
    change (w.hom≫a.iso.hom≫w.inv)≫(w.hom≫e.hom)=(w.hom≫e.hom)≫V.hom
    simp only [Category.assoc,Iso.inv_hom_id_assoc]
    rw [hV]
  have hs : pairingTranspose d J₀.hom=J₀.hom := by
    rw [hJ₀,formationHyperbolicPairing_symmetric]
  have hu : projectiveAdjoint d U.hom≫J₀.hom≫U.hom=J₀.hom := by
    rw [hJ₀]
    exact freeUnitaryOfMatrix_isometry hP a
  calc
    _ = (torusFormation d H J₀ U hs hu).lClass :=
      (torus_isometry_class d H J₀ K U V hs (hermitianTorus_symmetric b)
        hu (hermitianTorus_unitary b v) (w≪≫e) hE hUV).symm
    _ = _ := torusFormation_class_ofUnitary P J₀ U H hJ₀ hs hu

theorem matrixClutch_monodromy_free (a : MatrixHyperbolicUnitary R κ)
    (H : ProjectiveHomUniqueHalf (C:=RingFree R))
    (H' : ProjectiveHomUniqueHalf (C:=RingFree C(I,R))) :
    ∃ z : Witt C(LoopCircle,R), Witt.map (evaluationStar LoopCircle R 0) z=0 ∧
      circleWittMonodromy H H' z=freeMatrixFormation a := by
  refine ⟨matrixClutchDifference J freeHyperbolicPairing_star matrixTorusPairing_sq a.relativePair,
    matrixClutchDifference_eval J freeHyperbolicPairing_star matrixTorusPairing_sq a.relativePair,?_⟩
  rw [matrixClutchDifference_monodromy J freeHyperbolicPairing_star matrixTorusPairing_sq a.relativePair H H']
  exact matrixHyperbolicUnitary_torus_class a H

end Novikov
