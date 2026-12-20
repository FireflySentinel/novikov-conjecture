module

public import Novikov.LFormationClutchNilpotent
public import Novikov.LFormationDiagonal

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive Matrix
open scoped Classical Matrix unitInterval

namespace Novikov

open Banach ProjectiveLFunctor AdditiveAdjoint HermitianFormData

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

section Coordinates

variable {R : Type} [NormedRing R] [StarRing R] (P : Karoubi (RingFree R))

local notation "d" => ringAdjoint R
local notation "p" => projectiveMatrix P
local notation "E" => formationHyperbolicObject d P
local notation "A₀" => HermitianFormData.hyperbolic p (projectiveMatrix_sq P)
local notation "D" => projectiveDualObj d P
local notation "Q₀" => hermitianProjective A₀
local notation "Z₀" => (0 : Matrix P.X.ι P.X.ι R)

def projectiveHyperbolicLeft : D⟶Q₀ :=
  projectiveMorphismOfMatrix (P:=D) (Q:=Q₀) (fromRows Z₀ pᴴ) (by
    have h : fromBlocks p Z₀ Z₀ pᴴ*fromRows Z₀ pᴴ*pᴴ=fromRows Z₀ pᴴ := by
      rw [fromBlocks_mul_fromRows,fromRows_mul]
      simp only [Matrix.mul_zero,Matrix.zero_mul,zero_add,←conjTranspose_mul,projectiveMatrix_sq P]
    exact h)

def projectiveHyperbolicRight : P⟶Q₀ :=
  projectiveMorphismOfMatrix (P:=P) (Q:=Q₀) (fromRows p Z₀) (by
    have h : fromBlocks p Z₀ Z₀ pᴴ*fromRows p Z₀*p=fromRows p Z₀ := by
      rw [fromBlocks_mul_fromRows,fromRows_mul]
      simp only [Matrix.mul_zero,Matrix.zero_mul,add_zero,projectiveMatrix_sq P]
    exact h)

def projectiveHyperbolicFst : Q₀⟶D :=
  projectiveMorphismOfMatrix (P:=Q₀) (Q:=D) (fromCols Z₀ pᴴ) (by
    have h : pᴴ*fromCols Z₀ pᴴ*fromBlocks p Z₀ Z₀ pᴴ=fromCols Z₀ pᴴ := by
      rw [mul_fromCols,fromCols_mul_fromBlocks]
      simp only [Matrix.mul_zero,Matrix.zero_mul,zero_add,←conjTranspose_mul,projectiveMatrix_sq P]
    exact h)

def projectiveHyperbolicSnd : Q₀⟶P :=
  projectiveMorphismOfMatrix (P:=Q₀) (Q:=P) (fromCols p Z₀) (by
    have h : p*fromCols p Z₀*fromBlocks p Z₀ Z₀ pᴴ=fromCols p Z₀ := by
      rw [mul_fromCols,fromCols_mul_fromBlocks]
      simp only [Matrix.mul_zero,Matrix.zero_mul,add_zero,projectiveMatrix_sq P]
    exact h)

theorem projectiveHyperbolic_left_fst : projectiveHyperbolicLeft P≫projectiveHyperbolicFst P=𝟙 D := by
  apply projectiveMorphismMatrix_injective
  change fromCols Z₀ pᴴ*fromRows Z₀ pᴴ=pᴴ
  simp [fromCols_mul_fromRows,←conjTranspose_mul,projectiveMatrix_sq]

theorem projectiveHyperbolic_left_snd : projectiveHyperbolicLeft P≫projectiveHyperbolicSnd P=0 := by
  apply projectiveMorphismMatrix_injective
  change fromCols p Z₀*fromRows Z₀ pᴴ=Z₀
  simp [fromCols_mul_fromRows]

theorem projectiveHyperbolic_right_fst : projectiveHyperbolicRight P≫projectiveHyperbolicFst P=0 := by
  apply projectiveMorphismMatrix_injective
  change fromCols Z₀ pᴴ*fromRows p Z₀=Z₀
  simp [fromCols_mul_fromRows]

theorem projectiveHyperbolic_right_snd : projectiveHyperbolicRight P≫projectiveHyperbolicSnd P=𝟙 P := by
  apply projectiveMorphismMatrix_injective
  change fromCols p Z₀*fromRows p Z₀=p
  simp [fromCols_mul_fromRows,projectiveMatrix_sq]

def projectiveHyperbolicIso : E≅Q₀ where
  hom := biprod.desc (projectiveHyperbolicLeft P) (projectiveHyperbolicRight P)
  inv := biprod.lift (projectiveHyperbolicFst P) (projectiveHyperbolicSnd P)
  hom_inv_id := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext
    · simp only [Category.assoc,biprod.inl_desc_assoc,biprod.lift_fst,projectiveHyperbolic_left_fst,
        Category.comp_id,biprod.inl_fst]
    · simp only [Category.assoc,biprod.inl_desc_assoc,biprod.lift_snd,projectiveHyperbolic_left_snd,
        Category.comp_id,biprod.inl_snd]
    · simp only [Category.assoc,biprod.inr_desc_assoc,biprod.lift_fst,projectiveHyperbolic_right_fst,
        Category.comp_id,biprod.inr_fst]
    · simp only [Category.assoc,biprod.inr_desc_assoc,biprod.lift_snd,projectiveHyperbolic_right_snd,
        Category.comp_id,biprod.inr_snd]
  inv_hom_id := by
    rw [biprod.lift_desc]
    apply projectiveMorphismMatrix_injective
    change fromRows Z₀ pᴴ*fromCols Z₀ pᴴ+fromRows p Z₀*fromCols p Z₀=fromBlocks p Z₀ Z₀ pᴴ
    simp only [fromRows_mul_fromCols,Matrix.zero_mul,Matrix.mul_zero,←conjTranspose_mul,
      projectiveMatrix_sq P,fromBlocks_add,zero_add,add_zero]

theorem projectiveHyperbolicIso_left :
    (biprod.inl : D⟶E)≫(projectiveHyperbolicIso P).hom=projectiveHyperbolicLeft P := biprod.inl_desc _ _

theorem projectiveHyperbolicIso_right :
    (biprod.inr : P⟶E)≫(projectiveHyperbolicIso P).hom=projectiveHyperbolicRight P := biprod.inr_desc _ _

theorem projectiveMatrix_doubleDualIso :
    projectiveMorphismMatrix (eqToHom (projectiveDualObj_dual d P))=p := by
  have hh : (eqToHom (projectiveDualObj_dual d P)).f=P.p := by
    rw [Karoubi.eqToHom_f]
    change (ringAdjoint R).adj P.X P.X ((ringAdjoint R).adj P.X P.X P.p)≫eqToHom (rfl : P.X=P.X)=P.p
    rw [eqToHom_refl,Category.comp_id,(ringAdjoint R).adj_adj]
  exact congrArg matrixHom hh

set_option backward.isDefEq.respectTransparency false in
theorem projectiveHyperbolicIso_pairing :
    projectiveAdjoint d (projectiveHyperbolicIso P).hom≫formationHyperbolicPairing d P≫(projectiveHyperbolicIso P).hom=
      (hermitianDegreeZeroIso A₀).hom := by
  let W := (projectiveHyperbolicIso P).hom
  let l : D⟶E := biprod.inl
  let r : P⟶E := biprod.inr
  have hl : l≫W=projectiveHyperbolicLeft P := projectiveHyperbolicIso_left P
  have hr : r≫W=projectiveHyperbolicRight P := projectiveHyperbolicIso_right P
  have he : projectiveAdjoint d W≫formationHyperbolicPairing d P≫W =
      projectiveAdjoint d (projectiveHyperbolicRight P)≫projectiveHyperbolicLeft P+
        projectiveAdjoint d (projectiveHyperbolicLeft P)≫eqToHom (projectiveDualObj_dual d P)≫projectiveHyperbolicRight P := by
    change projectiveAdjoint d W≫(projectiveAdjoint d r≫l+
      projectiveAdjoint d l≫eqToHom (projectiveDualObj_dual d P)≫r)≫W=_
    rw [add_comp,comp_add]
    simp only [Category.assoc]
    rw [hl,hr,← Category.assoc (projectiveAdjoint d W),← Category.assoc (projectiveAdjoint d W),
      ← projectiveAdjoint_comp,← projectiveAdjoint_comp,hl,hr]
  rw [he]
  apply projectiveMorphismMatrix_injective
  let m : Matrix P.X.ι P.X.ι R := projectiveMorphismMatrix (P:=projectiveDualObj d D) (Q:=P)
    (eqToHom (projectiveDualObj_dual d P))
  have hm : m=p := projectiveMatrix_doubleDualIso P
  change fromRows Z₀ pᴴ*(fromRows p Z₀)ᴴ+fromRows p Z₀*m*(fromRows Z₀ pᴴ)ᴴ=
      fromBlocks Z₀ p pᴴ Z₀
  rw [hm,conjTranspose_fromRows_eq_fromCols_conjTranspose,
    conjTranspose_fromRows_eq_fromCols_conjTranspose,conjTranspose_zero,conjTranspose_conjTranspose]
  have hL : fromRows (0 : Matrix P.X.ι P.X.ι R) pᴴ*fromCols pᴴ (0 : Matrix P.X.ι P.X.ι R)=
      fromBlocks 0 0 pᴴ 0 := by
    simp only [fromRows_mul_fromCols,Matrix.zero_mul,Matrix.mul_zero,←conjTranspose_mul,
      projectiveMatrix_sq P]
  have hR : fromRows p (0 : Matrix P.X.ι P.X.ι R)*p*fromCols (0 : Matrix P.X.ι P.X.ι R) p=
      fromBlocks 0 p 0 0 := by
    rw [fromRows_mul,projectiveMatrix_sq P]
    simp only [fromRows_mul_fromCols,Matrix.zero_mul,Matrix.mul_zero,projectiveMatrix_sq P]
  rw [hL,hR,fromBlocks_add]
  simp only [add_zero,zero_add]

def projectiveHyperbolicAutomorphism (V : P≅P) :
    (HermitianFormData.hyperbolic p (projectiveMatrix_sq P)).Isometry
      (HermitianFormData.hyperbolic p (projectiveMatrix_sq P)) :=
  hyperbolicIdempotentIso (R:=R) (X:=P.X.ι) (Y:=P.X.ι) (a:=p) (b:=p)
    (projectiveMatrix_sq P) (projectiveMatrix_sq P) (isoToMatrix V)

theorem projectiveHyperbolicIso_diagonal (V : P≅P) :
    (formationDiagonalIso d V.symm).hom≫(projectiveHyperbolicIso P).hom=
      (projectiveHyperbolicIso P).hom≫(hermitianProjectiveIso (projectiveHyperbolicAutomorphism P V)).hom := by
  apply biprod.hom_ext'
  · rw [←Category.assoc,formationDiagonalIso_left,Category.assoc,projectiveHyperbolicIso_left,
      ←Category.assoc,projectiveHyperbolicIso_left]
    apply projectiveMorphismMatrix_injective
    change fromRows Z₀ pᴴ*(projectiveMorphismMatrix V.inv)ᴴ=
      fromBlocks (projectiveMorphismMatrix V.hom) Z₀ Z₀ (projectiveMorphismMatrix V.inv)ᴴ*fromRows Z₀ pᴴ
    simp only [fromRows_mul,fromBlocks_mul_fromRows,Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,
      ←conjTranspose_mul,projectiveMorphismMatrix_left V.inv,projectiveMorphismMatrix_right V.inv]
  · rw [←Category.assoc,formationDiagonalIso_right,Category.assoc,projectiveHyperbolicIso_right,
      ←Category.assoc,projectiveHyperbolicIso_right]
    apply projectiveMorphismMatrix_injective
    change fromRows p Z₀*projectiveMorphismMatrix V.hom=
      fromBlocks (projectiveMorphismMatrix V.hom) Z₀ Z₀ (projectiveMorphismMatrix V.inv)ᴴ*fromRows p Z₀
    simp only [fromRows_mul,fromBlocks_mul_fromRows,Matrix.zero_mul,Matrix.mul_zero,add_zero,
      projectiveMorphismMatrix_left V.hom,projectiveMorphismMatrix_right V.hom]
end Coordinates

section Clutch

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [StarRing R] [ContinuousStar R]
    [StarModule ℝ R]

local notation "d" => ringAdjoint R

theorem formationHyperbolicClutch_upper_zero (P : Karoubi (RingFree R))
    (b : projectiveDualObj d P⟶P) (hb : pairingTranspose d b=-b) :
    formationHyperbolicClutch P (formationUpperIso d b) (formationUpperIso_isometry d b hb)=0 := by
  unfold formationHyperbolicClutch formationUpperIso
  apply projectiveNilpotent_clutch_zero

theorem formationHyperbolicClutch_lower_zero (P : Karoubi (RingFree R))
    (c : P⟶projectiveDualObj d P)
    (hc : pairingTranspose d (formationSwappedPairing d c)=-formationSwappedPairing d c) :
    formationHyperbolicClutch P (formationLowerIso d c) (formationLowerIso_isometry d c hc)=0 := by
  unfold formationHyperbolicClutch formationLowerIso
  apply projectiveNilpotent_clutch_zero

omit [StarModule ℝ R] in
theorem formationHyperbolicClutch_diagonal_zero (P : Karoubi (RingFree R)) (V : P≅P) :
    formationHyperbolicClutch P (formationDiagonalIso d V) (formationDiagonalIso_isometry d V)=0 := by
  let J := formationHyperbolicPairingIso d P
  let a := HermitianFormData.hyperbolic (projectiveMatrix P) (projectiveMatrix_sq P)
  let U := projectiveHyperbolicAutomorphism P V.symm
  let e := projectiveHyperbolicIso P
  have hJ : pairingTranspose d J.hom=J.hom := by rw [formationHyperbolicPairingIso_hom,formationHyperbolicPairing_symmetric]
  have he : projectiveAdjoint d e.hom≫J.hom≫e.hom=(hermitianDegreeZeroIso a).hom := by
    rw [formationHyperbolicPairingIso_hom]
    exact projectiveHyperbolicIso_pairing P
  have hV : projectiveAdjoint d (formationDiagonalIso d V).hom≫J.hom≫(formationDiagonalIso d V).hom=J.hom := by
    rw [formationHyperbolicPairingIso_hom]
    exact formationDiagonalIso_isometry d V
  have hUV : (formationDiagonalIso d V).hom≫e.hom=e.hom≫(hermitianProjectiveIso U).hom :=
    projectiveHyperbolicIso_diagonal P V.symm
  change projectiveAutomorphismClutch J hJ (formationDiagonalIso d V) hV=0
  rw [projectiveAutomorphismClutch_conj J hJ (hermitianDegreeZeroIso a)
    (hermitianTorus_symmetric a) e he _ hV (hermitianProjectiveIso U)
    (hermitianTorus_unitary a U) hUV]
  change automorphismClutchWitt a U=0
  have hz := automorphismClutchWitt_hyperbolic (R:=R) (projectiveMatrix P)
    (projectiveMatrix_sq P) (isoToMatrix V.symm)
  exact hz

end Clutch

end Novikov
