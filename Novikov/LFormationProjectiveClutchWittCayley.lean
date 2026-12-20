module

public import Novikov.LFormationProjectiveClutchWittSum
public import Novikov.LFormationTorusCayley

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive Matrix
open scoped Classical Matrix

namespace Novikov

open Banach ProjectiveLFunctor AdditiveAdjoint HermitianFormData

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [NormedAlgebra ℂ R] [StarRing R]
  [StarModule ℂ R] [ContinuousStar R]

local notation "d" => ringAdjoint R

variable {P : Karoubi (RingFree R)} (J : projectiveDualObj (ringAdjoint R) P ≅ P)
  (hJ : pairingTranspose (ringAdjoint R) J.hom = J.hom)
  (U : P ≅ P) (hU : projectiveAdjoint (ringAdjoint R) U.hom ≫ J.hom ≫ U.hom = J.hom)

theorem projectiveAutomorphismClutch_cayley :
    projectiveAutomorphismClutch J hJ U hU =
      formationHyperbolicClutch P (cayleyTorusUnitary P J U)
        (cayleyTorusUnitary_isometry P J U hJ hU) := by
  let K := negativeProjectivePairing J
  have hK : pairingTranspose d K.hom = K.hom := negativeProjectivePairing_symmetric J hJ
  let J₀ := formationHyperbolicPairingIso d P
  have hJ₀ : pairingTranspose d J₀.hom = J₀.hom := by
    simpa only [J₀, formationHyperbolicPairingIso_hom] using formationHyperbolicPairing_symmetric d P
  let T := cayleyTorusUnitary P J U
  have hT : projectiveAdjoint d T.hom ≫ J₀.hom ≫ T.hom = J₀.hom := by
    simpa only [J₀, formationHyperbolicPairingIso_hom, IsFormationIsometry] using
      cayleyTorusUnitary_isometry P J U hJ hU
  let V := biprod.mapIso (Iso.refl P) U
  let e := cayleyIso P J
  have he : projectiveAdjoint d e.hom ≫ J₀.hom ≫ e.hom =
      (torusSumPairing d K J).hom := by
    simp only [J₀, formationHyperbolicPairingIso_hom, torusSumPairing_hom]
    exact cayleyIso_pairing P J hJ
  have hi : T.hom ≫ e.hom = e.hom ≫ V.hom := by
    simp only [T, cayleyTorusUnitary, e, V, Iso.trans_hom, Iso.symm_hom,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let hV := torusSumPairing_unitary d K J (Iso.refl P) U (torus_identity_isometry d K) hU
  have h₀ := projectiveAutomorphismClutch_conj J₀ hJ₀ (torusSumPairing d K J)
    (torusSumPairing_symmetric d K J hK hJ) e he T hT V hV hi
  have h₁ := projectiveAutomorphismClutch_sum K J hK hJ (Iso.refl P) U
    (torus_identity_isometry d K) hU
  rw [projectiveAutomorphismClutch_refl, zero_add] at h₁
  exact (h₀.trans h₁).symm

theorem hermitianAutomorphismClutch_cayley {ι : Type} [Fintype ι]
    (a : HermitianFormData R ι) (u : a.Isometry a) :
    automorphismClutchWitt a u =
      formationHyperbolicClutch (hermitianProjective a)
        (cayleyTorusUnitary (hermitianProjective a) (hermitianDegreeZeroIso a) (hermitianProjectiveIso u))
        (cayleyTorusUnitary_isometry (hermitianProjective a) (hermitianDegreeZeroIso a)
          (hermitianProjectiveIso u) (hermitianTorus_symmetric a) (hermitianTorus_unitary a u)) :=
  (hermitianProjectiveAutomorphismClutch a u).symm.trans
    (projectiveAutomorphismClutch_cayley (hermitianDegreeZeroIso a) (hermitianTorus_symmetric a)
      (hermitianProjectiveIso u) (hermitianTorus_unitary a u))


end Novikov
