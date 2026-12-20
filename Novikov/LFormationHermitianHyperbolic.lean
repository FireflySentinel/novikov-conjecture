module

public import Novikov.LFormationHermitianTorusPath
public import Novikov.LFormationTorusHyperbolic
public import Novikov.LFormationDiagonal

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open Matrix
open scoped Classical Matrix

namespace Novikov

open ProjectiveLFunctor AdditiveAdjoint

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {R : Type*} [Ring R] [StarRing R] {ι : Type} [Fintype ι]
  (p : Matrix ι ι R) (hp : p*p=p)

local notation "P" => idempotentProjective p hp
local notation "Q" => projectiveDualObj (ringAdjoint R) P
local notation "a" => HermitianFormData.hyperbolic p hp

def hyperbolicDualSection : Q⟶hermitianProjective a :=
  ⟨matrixAsMorphism (fromRows 0 pᴴ),by
    change matrixAsMorphism pᴴ≫matrixAsMorphism (fromRows 0 pᴴ)≫matrixAsMorphism (fromBlocks p 0 0 pᴴ)=_
    rw [matrixAsMorphism_comp,matrixAsMorphism_comp]
    have h : pᴴ*pᴴ=pᴴ := by rw [← conjTranspose_mul,hp]
    simp [fromRows_mul,fromBlocks_mul_fromRows,h]⟩

theorem hyperbolic_dual_section_projection :
    hyperbolicDualSection p hp≫hyperbolicDualProjection p hp=𝟙 Q := by
  apply Karoubi.hom_ext
  change matrixAsMorphism (fromRows 0 pᴴ)≫matrixAsMorphism (fromCols 0 pᴴ)=matrixAsMorphism pᴴ
  rw [matrixAsMorphism_comp,fromCols_mul_fromRows,Matrix.zero_mul,zero_add,← conjTranspose_mul,hp]

theorem hyperbolic_section_projection : hyperbolicSection p hp≫hyperbolicProjection p hp=𝟙 P := by
  apply Karoubi.hom_ext
  change matrixAsMorphism (fromRows p 0)≫matrixAsMorphism (fromCols p 0)=matrixAsMorphism p
  rw [matrixAsMorphism_comp,fromCols_mul_fromRows,hp,Matrix.zero_mul,add_zero]

theorem hyperbolic_dual_section_cross :
    hyperbolicDualSection p hp≫hyperbolicProjection p hp=0 := by
  apply Karoubi.hom_ext
  change matrixAsMorphism (fromRows 0 pᴴ)≫matrixAsMorphism (fromCols p 0)=matrixAsMorphism 0
  rw [matrixAsMorphism_comp,fromCols_mul_fromRows,Matrix.mul_zero,Matrix.zero_mul,add_zero]

theorem hyperbolic_section_cross :
    hyperbolicSection p hp≫hyperbolicDualProjection p hp=0 := by
  apply Karoubi.hom_ext
  change matrixAsMorphism (fromRows p 0)≫matrixAsMorphism (fromCols 0 pᴴ)=matrixAsMorphism 0
  rw [matrixAsMorphism_comp,fromCols_mul_fromRows,Matrix.zero_mul,Matrix.mul_zero,add_zero]

theorem hyperbolic_projective_total :
    hyperbolicDualProjection p hp≫hyperbolicDualSection p hp+
      hyperbolicProjection p hp≫hyperbolicSection p hp=𝟙 (hermitianProjective a) := by
  apply Karoubi.hom_ext
  change matrixAsMorphism (fromCols 0 pᴴ)≫matrixAsMorphism (fromRows 0 pᴴ)+
    matrixAsMorphism (fromCols p 0)≫matrixAsMorphism (fromRows p 0)=matrixAsMorphism (fromBlocks p 0 0 pᴴ)
  rw [matrixAsMorphism_comp,matrixAsMorphism_comp]
  change matrixAsMorphism (fromRows 0 pᴴ*fromCols 0 pᴴ+fromRows p 0*fromCols p 0)=_
  have h : pᴴ*pᴴ=pᴴ := by rw [← conjTranspose_mul,hp]
  simp only [fromRows_mul_fromCols,Matrix.zero_mul,Matrix.mul_zero,h,hp]
  congr 1
  ext i j
  cases i <;> cases j <;> simp [fromBlocks]

def hyperbolicProjectiveIso : Q⊞P≅hermitianProjective a where
  hom := biprod.desc (hyperbolicDualSection p hp) (hyperbolicSection p hp)
  inv := biprod.lift (hyperbolicDualProjection p hp) (hyperbolicProjection p hp)
  hom_inv_id := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext
    · simp only [Category.assoc,biprod.inl_desc_assoc,biprod.lift_fst,Category.comp_id,biprod.inl_fst,
          hyperbolic_dual_section_projection]
    · simp only [Category.assoc,biprod.inl_desc_assoc,biprod.lift_snd,Category.comp_id,biprod.inl_snd,
          hyperbolic_dual_section_cross]
    · simp only [Category.assoc,biprod.inr_desc_assoc,biprod.lift_fst,Category.comp_id,biprod.inr_fst,
          hyperbolic_section_cross]
    · simp only [Category.assoc,biprod.inr_desc_assoc,biprod.lift_snd,Category.comp_id,biprod.inr_snd,
          hyperbolic_section_projection]
  inv_hom_id := by rw [biprod.lift_desc,hyperbolic_projective_total]

def hyperbolicTransportedPairing : projectiveDualObj (ringAdjoint R) (Q⊞P)≅Q⊞P :=
  formationAdjointIso (ringAdjoint R) (hyperbolicProjectiveIso p hp).symm ≪≫
    hermitianDegreeZeroIso a ≪≫ (hyperbolicProjectiveIso p hp).symm

theorem hyperbolicTransportedPairing_hom :
    (hyperbolicTransportedPairing p hp).hom=
      projectiveAdjoint (ringAdjoint R) (hyperbolicProjectiveIso p hp).inv≫
        (hermitianDegreeZeroIso a).hom≫(hyperbolicProjectiveIso p hp).inv := by
  rfl

theorem hyperbolicTransportedPairing_isometry :
    projectiveAdjoint (ringAdjoint R) (hyperbolicProjectiveIso p hp).hom≫
      (hyperbolicTransportedPairing p hp).hom≫(hyperbolicProjectiveIso p hp).hom=
      (hermitianDegreeZeroIso a).hom := by
  rw [hyperbolicTransportedPairing_hom]
  simp only [Category.assoc]
  rw [← Category.assoc (projectiveAdjoint _ _),← projectiveAdjoint_comp,Iso.inv_hom_id,
    projectiveAdjoint_id,Category.id_comp,Category.comp_id]

theorem hyperbolicTransportedPairing_symmetric :
    pairingTranspose (ringAdjoint R) (hyperbolicTransportedPairing p hp).hom=
      (hyperbolicTransportedPairing p hp).hom := by
  rw [hyperbolicTransportedPairing_hom,pairingTranspose_adjoint_comp,pairingTranspose_comp,hermitianTorus_symmetric,
    Category.assoc]


theorem hyperbolicTransportedPairing_fst :
    projectiveAdjoint (ringAdjoint R) (biprod.fst : Q⊞P⟶Q)≫
      (hyperbolicTransportedPairing p hp).hom≫biprod.fst=0 := by
  rw [hyperbolicTransportedPairing_hom]
  simp only [Category.assoc]
  rw [← Category.assoc (projectiveAdjoint _ _),← projectiveAdjoint_comp]
  have h : (hyperbolicProjectiveIso p hp).inv≫biprod.fst=hyperbolicDualProjection p hp := biprod.lift_fst _ _
  rw [h]
  apply Karoubi.hom_ext
  change matrixAsMorphism (fromCols 0 pᴴ)ᴴ≫matrixAsMorphism (fromBlocks 0 p pᴴ 0)≫
    matrixAsMorphism (fromCols 0 pᴴ)=matrixAsMorphism 0
  rw [matrixAsMorphism_comp,matrixAsMorphism_comp]
  simp [conjTranspose_fromCols_eq_fromRows_conjTranspose,fromCols_mul_fromBlocks,fromCols_mul_fromRows]

theorem hyperbolicTransportedPairing_snd :
    projectiveAdjoint (ringAdjoint R) (biprod.snd : Q⊞P⟶P)≫
      (hyperbolicTransportedPairing p hp).hom≫biprod.snd=0 := by
  rw [hyperbolicTransportedPairing_hom]
  simp only [Category.assoc]
  rw [← Category.assoc (projectiveAdjoint _ _),← projectiveAdjoint_comp]
  have h : (hyperbolicProjectiveIso p hp).inv≫biprod.snd=hyperbolicProjection p hp := biprod.lift_snd _ _
  rw [h]
  apply Karoubi.hom_ext
  change matrixAsMorphism (fromCols p 0)ᴴ≫matrixAsMorphism (fromBlocks 0 p pᴴ 0)≫
    matrixAsMorphism (fromCols p 0)=matrixAsMorphism 0
  rw [matrixAsMorphism_comp,matrixAsMorphism_comp]
  simp [conjTranspose_fromCols_eq_fromRows_conjTranspose,fromCols_mul_fromBlocks,fromCols_mul_fromRows]

end Novikov
