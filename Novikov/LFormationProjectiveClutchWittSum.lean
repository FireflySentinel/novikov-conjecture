module

public import Novikov.LFormationProjectiveClutchWitt
public import Novikov.LFormationHermitianTorusSum
public import Novikov.LFormationUnitarySum

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive Matrix
open scoped Classical Matrix

namespace Novikov

open Banach ProjectiveLFunctor AdditiveAdjoint HermitianFormData

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

section Canonical

variable {R : Type} [Ring R] [StarRing R]

local notation "d" => ringAdjoint R

variable {P : Karoubi (RingFree R)} (J : projectiveDualObj (ringAdjoint R) P ≅ P)
  (hJ : pairingTranspose (ringAdjoint R) J.hom = J.hom)

def pairingCanonicalIso : P ≅ hermitianProjective (projectivePairingForm J hJ) := by
  let p := projectiveMatrix P
  let a := projectivePairingForm J hJ
  have hp : p * p = p := projectiveMatrix_sq P
  let h : P ⟶ hermitianProjective a := projectiveMorphismOfMatrix p (by
    change p * p * p = p
    rw [hp, hp])
  let k : hermitianProjective a ⟶ P := projectiveMorphismOfMatrix p (by
    change p * p * p = p
    rw [hp, hp])
  refine ⟨h, k, ?_, ?_⟩
  · apply projectiveMorphismMatrix_injective
    change p * p = p
    exact hp
  · apply projectiveMorphismMatrix_injective
    change p * p = p
    exact hp

theorem pairingCanonicalIso_matrix :
    projectiveMorphismMatrix (pairingCanonicalIso J hJ).hom = projectiveMatrix P := rfl

theorem pairingCanonicalIso_pairing :
    projectiveAdjoint d (pairingCanonicalIso J hJ).hom ≫ J.hom ≫
      (pairingCanonicalIso J hJ).hom =
        (hermitianDegreeZeroIso (projectivePairingForm J hJ)).hom := by
  apply projectiveMorphismMatrix_injective
  simp only [projectiveMorphismMatrix_comp, projectiveMorphismMatrix_adjoint,
    pairingCanonicalIso_matrix]
  change projectiveMatrix P * projectiveMorphismMatrix J.hom *
    projectiveMatrix (projectiveDualObj d P) = projectiveMorphismMatrix J.hom
  exact projectiveMorphismMatrix_sandwich J.hom

variable (U : P ≅ P) (hU : projectiveAdjoint (ringAdjoint R) U.hom ≫ J.hom ≫ U.hom = J.hom)

theorem pairingCanonicalIso_intertwine :
    U.hom ≫ (pairingCanonicalIso J hJ).hom =
      (pairingCanonicalIso J hJ).hom ≫
        (hermitianProjectiveIso (projectivePairingFormIso J hJ J hJ U hU)).hom := by
  apply projectiveMorphismMatrix_injective
  simp only [projectiveMorphismMatrix_comp, pairingCanonicalIso_matrix]
  change projectiveMatrix P * projectiveMorphismMatrix U.hom =
    projectiveMorphismMatrix U.hom * projectiveMatrix P
  rw [projectiveMorphismMatrix_left, projectiveMorphismMatrix_right]

end Canonical

section Sum

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [StarRing R] [ContinuousStar R]

local notation "d" => ringAdjoint R

variable {ι : Type} [Fintype ι] (a : HermitianFormData R ι) (U : a.Isometry a)

theorem hermitianProjectiveAutomorphismClutch :
    projectiveAutomorphismClutch (hermitianDegreeZeroIso a) (hermitianTorus_symmetric a)
      (hermitianProjectiveIso U) (hermitianTorus_unitary a U) = automorphismClutchWitt a U := by
  let b := projectivePairingForm (hermitianDegreeZeroIso a) (hermitianTorus_symmetric a)
  have he : b = a := by apply HermitianFormData.ext' <;> rfl
  let E : b.Isometry a := (Isometry.refl a).castForms he.symm rfl
  unfold projectiveAutomorphismClutch
  apply automorphismClutchWitt_conj E
  simp only [E]
  change a.projection * U.forward = U.forward * a.projection
  exact U.projection_forward.trans U.forward_projection.symm

omit [NormedAlgebra ℝ R] [ContinuousStar R] in
private theorem torusSumPairing_transport {P Q P' Q' : Karoubi (RingFree R)}
    (J : projectiveDualObj d P ≅ P) (K : projectiveDualObj d Q ≅ Q)
    (J' : projectiveDualObj d P' ≅ P') (K' : projectiveDualObj d Q' ≅ Q')
    (e : P ≅ P') (f : Q ≅ Q')
    (he : projectiveAdjoint d e.hom ≫ J.hom ≫ e.hom = J'.hom)
    (hf : projectiveAdjoint d f.hom ≫ K.hom ≫ f.hom = K'.hom) :
    projectiveAdjoint d (biprod.mapIso e f).hom ≫ (torusSumPairing d J K).hom ≫
      (biprod.mapIso e f).hom = (torusSumPairing d J' K').hom := by
  let u := (biprod.mapIso e f).hom
  let l : P ⟶ P ⊞ Q := biprod.inl
  let r : Q ⟶ P ⊞ Q := biprod.inr
  let l' : P' ⟶ P' ⊞ Q' := biprod.inl
  let r' : Q' ⟶ P' ⊞ Q' := biprod.inr
  have hl : l ≫ u = e.hom ≫ l' := biprod.inl_map _ _
  have hr : r ≫ u = f.hom ≫ r' := biprod.inr_map _ _
  have h₁ : projectiveAdjoint d u ≫ projectiveAdjoint d l ≫ J.hom ≫ l ≫ u =
      projectiveAdjoint d l' ≫ J'.hom ≫ l' := by
    rw [← Category.assoc (projectiveAdjoint d u), ← projectiveAdjoint_comp, hl,
      projectiveAdjoint_comp]
    simpa only [Category.assoc] using congrArg (fun z => projectiveAdjoint d l' ≫ z ≫ l') he
  have h₂ : projectiveAdjoint d u ≫ projectiveAdjoint d r ≫ K.hom ≫ r ≫ u =
      projectiveAdjoint d r' ≫ K'.hom ≫ r' := by
    rw [← Category.assoc (projectiveAdjoint d u), ← projectiveAdjoint_comp, hr,
      projectiveAdjoint_comp]
    simpa only [Category.assoc] using congrArg (fun z => projectiveAdjoint d r' ≫ z ≫ r') hf
  rw [torusSumPairing_hom, torusSumPairing_hom]
  simpa only [add_comp, comp_add, Category.assoc] using congrArg₂ (· + ·) h₁ h₂

variable {P Q : Karoubi (RingFree R)} (J : projectiveDualObj (ringAdjoint R) P ≅ P)
  (K : projectiveDualObj (ringAdjoint R) Q ≅ Q) (hJ : pairingTranspose (ringAdjoint R) J.hom = J.hom)
  (hK : pairingTranspose (ringAdjoint R) K.hom = K.hom)
  (V : P ≅ P) (W : Q ≅ Q)
  (hV : projectiveAdjoint (ringAdjoint R) V.hom ≫ J.hom ≫ V.hom = J.hom)
  (hW : projectiveAdjoint (ringAdjoint R) W.hom ≫ K.hom ≫ W.hom = K.hom)

theorem projectiveAutomorphismClutch_sum :
    projectiveAutomorphismClutch (torusSumPairing d J K)
      (torusSumPairing_symmetric d J K hJ hK) (biprod.mapIso V W)
      (torusSumPairing_unitary d J K V W hV hW) =
      projectiveAutomorphismClutch J hJ V hV + projectiveAutomorphismClutch K hK W hW := by
  let A := projectivePairingForm J hJ
  let B := projectivePairingForm K hK
  let v : A.Isometry A := projectivePairingFormIso J hJ J hJ V hV
  let w : B.Isometry B := projectivePairingFormIso K hK K hK W hW
  let e := biprod.mapIso (pairingCanonicalIso J hJ) (pairingCanonicalIso K hK)
  let f := hermitianSumIso A B
  let E := e ≪≫ f
  have he : projectiveAdjoint d e.hom ≫ (torusSumPairing d J K).hom ≫ e.hom =
      (torusSumPairing d (hermitianDegreeZeroIso A) (hermitianDegreeZeroIso B)).hom := by
    exact torusSumPairing_transport J K (hermitianDegreeZeroIso A) (hermitianDegreeZeroIso B)
      (pairingCanonicalIso J hJ) (pairingCanonicalIso K hK)
      (pairingCanonicalIso_pairing J hJ) (pairingCanonicalIso_pairing K hK)
  have hE : projectiveAdjoint d E.hom ≫ (torusSumPairing d J K).hom ≫ E.hom =
      (hermitianDegreeZeroIso (A.orthogonalSum B)).hom := by
    change projectiveAdjoint d (e.hom ≫ f.hom) ≫ (torusSumPairing d J K).hom ≫
      (e.hom ≫ f.hom) = _
    rw [projectiveAdjoint_comp]
    calc
      _ = projectiveAdjoint d f.hom ≫
          (projectiveAdjoint d e.hom ≫ (torusSumPairing d J K).hom ≫ e.hom) ≫ f.hom := by
        simp only [Category.assoc]
      _ = _ := by
        rw [he]
        exact hermitianSumIso_pairing A B
  have hmap : (biprod.mapIso V W).hom ≫ e.hom =
      e.hom ≫ (biprod.mapIso (hermitianProjectiveIso v) (hermitianProjectiveIso w)).hom := by
    simp only [e, biprod.mapIso_hom]
    apply biprod.hom_ext'
    · simp only [biprod.inl_map_assoc, biprod.inl_map]
      simpa only [Category.assoc] using
        congrArg (fun g => g ≫
          (biprod.inl : hermitianProjective A ⟶ hermitianProjective A ⊞ hermitianProjective B))
          (pairingCanonicalIso_intertwine J hJ V hV)
    · simp only [biprod.inr_map_assoc, biprod.inr_map]
      simpa only [Category.assoc] using
        congrArg (fun g => g ≫
          (biprod.inr : hermitianProjective B ⟶ hermitianProjective A ⊞ hermitianProjective B))
          (pairingCanonicalIso_intertwine K hK W hW)
  have hUV : (biprod.mapIso V W).hom ≫ E.hom =
      E.hom ≫ (hermitianProjectiveIso (v.orthogonalSum w)).hom := by
    change (biprod.mapIso V W).hom ≫ (e.hom ≫ f.hom) =
      (e.hom ≫ f.hom) ≫ (hermitianProjectiveIso (v.orthogonalSum w)).hom
    rw [← Category.assoc (biprod.mapIso V W).hom, hmap]
    simp only [Category.assoc]
    rw [hermitianSumIso_intertwine A B v w]
  rw [projectiveAutomorphismClutch_conj (torusSumPairing d J K)
    (torusSumPairing_symmetric d J K hJ hK) (hermitianDegreeZeroIso (A.orthogonalSum B))
    (hermitianTorus_symmetric _) E hE (biprod.mapIso V W)
    (torusSumPairing_unitary d J K V W hV hW) (hermitianProjectiveIso (v.orthogonalSum w))
    (hermitianTorus_unitary _ _) hUV]
  exact (hermitianProjectiveAutomorphismClutch (A.orthogonalSum B) (v.orthogonalSum w)).trans
    (automorphismClutchWitt_sum (U := v) (V := w))

end Sum

section Hyperbolic

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [StarRing R] [ContinuousStar R]

local notation "d" => ringAdjoint R

variable (P Q : Karoubi (RingFree R))
  (T : formationHyperbolicObject (ringAdjoint R) P ≅ formationHyperbolicObject (ringAdjoint R) P)
  (S : formationHyperbolicObject (ringAdjoint R) Q ≅ formationHyperbolicObject (ringAdjoint R) Q)
  (hT : IsFormationIsometry (ringAdjoint R) T) (hS : IsFormationIsometry (ringAdjoint R) S)

theorem formationHyperbolicClutch_sum :
    formationHyperbolicClutch (P⊞Q) (hyperbolicUnitarySum d P Q T S)
      (hyperbolicUnitarySum_isometry d P Q T S hT hS) =
      formationHyperbolicClutch P T hT + formationHyperbolicClutch Q S hS := by
  let J₀ := formationHyperbolicPairingIso d (P⊞Q)
  let J₁ := formationHyperbolicPairingIso d P
  let J₂ := formationHyperbolicPairingIso d Q
  have hJ₀ : pairingTranspose d J₀.hom = J₀.hom := by
    simpa only [J₀, formationHyperbolicPairingIso_hom] using
      formationHyperbolicPairing_symmetric d (P⊞Q)
  have hJ₁ : pairingTranspose d J₁.hom = J₁.hom := by
    simpa only [J₁, formationHyperbolicPairingIso_hom] using formationHyperbolicPairing_symmetric d P
  have hJ₂ : pairingTranspose d J₂.hom = J₂.hom := by
    simpa only [J₂, formationHyperbolicPairingIso_hom] using formationHyperbolicPairing_symmetric d Q
  have hT' : projectiveAdjoint d T.hom ≫ J₁.hom ≫ T.hom = J₁.hom := by
    simpa only [J₁, formationHyperbolicPairingIso_hom, IsFormationIsometry] using hT
  have hS' : projectiveAdjoint d S.hom ≫ J₂.hom ≫ S.hom = J₂.hom := by
    simpa only [J₂, formationHyperbolicPairingIso_hom, IsFormationIsometry] using hS
  let e := hyperbolicSumIso d P Q
  let TS := hyperbolicUnitarySum d P Q T S
  have hTS : projectiveAdjoint d TS.hom ≫ J₀.hom ≫ TS.hom = J₀.hom := by
    simpa only [J₀, formationHyperbolicPairingIso_hom, IsFormationIsometry] using
      hyperbolicUnitarySum_isometry d P Q T S hT hS
  have he : projectiveAdjoint d e.hom ≫ J₀.hom ≫ e.hom =
      (torusSumPairing d J₁ J₂).hom := by
    simpa only [J₀, J₁, J₂, formationHyperbolicPairingIso_hom, torusSumPairing_hom] using
      hyperbolicSumIso_pairing d P Q
  have hi : TS.hom ≫ e.hom = e.hom ≫ (biprod.mapIso T S).hom := by
    simp only [TS, hyperbolicUnitarySum, e, Iso.trans_hom, Iso.symm_hom,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hc := projectiveAutomorphismClutch_conj J₀ hJ₀ (torusSumPairing d J₁ J₂)
    (torusSumPairing_symmetric d J₁ J₂ hJ₁ hJ₂) e he TS hTS (biprod.mapIso T S)
    (torusSumPairing_unitary d J₁ J₂ T S hT' hS') hi
  exact hc.trans (projectiveAutomorphismClutch_sum J₁ J₂ hJ₁ hJ₂ T S hT' hS')

end Hyperbolic

section Negative

variable {R : Type} [Ring R] [StarRing R]

local notation "d" => ringAdjoint R

variable {P : Karoubi (RingFree R)} (J : projectiveDualObj (ringAdjoint R) P ≅ P)

def negativeProjectivePairing : projectiveDualObj d P ≅ P where
  hom := -J.hom
  inv := -J.inv
  hom_inv_id := by rw [neg_comp, comp_neg, neg_neg, J.hom_inv_id]
  inv_hom_id := by rw [neg_comp, comp_neg, neg_neg, J.inv_hom_id]

theorem negativeProjectivePairing_symmetric (hJ : pairingTranspose d J.hom = J.hom) :
    pairingTranspose d (negativeProjectivePairing J).hom = (negativeProjectivePairing J).hom := by
  change pairingTranspose d (-J.hom) = -J.hom
  simpa only [neg_one_zsmul, hJ] using pairingTranspose_zsmul d (-1) J.hom

end Negative

end Novikov
