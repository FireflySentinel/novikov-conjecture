module

public import Novikov.LFormationHermitianHyperbolic

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open Matrix
open scoped Classical Matrix

namespace Novikov

open ProjectiveLFunctor AdditiveAdjoint HermitianFormData

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {R : Type*} [Ring R] [StarRing R] {ι : Type} [Fintype ι]

def idempotentProjectiveAuto (p : Matrix ι ι R) (hp : p*p=p) (F G : Matrix ι ι R)
    (hF : p*F*p=F) (hG : p*G*p=G) (hGF : G*F=p) (hFG : F*G=p) :
    idempotentProjective p hp≅idempotentProjective p hp where
  hom := ⟨matrixAsMorphism F,by
    change matrixAsMorphism p≫matrixAsMorphism F≫matrixAsMorphism p=_
    rw [matrixAsMorphism_comp,matrixAsMorphism_comp,hF]⟩
  inv := ⟨matrixAsMorphism G,by
    change matrixAsMorphism p≫matrixAsMorphism G≫matrixAsMorphism p=_
    rw [matrixAsMorphism_comp,matrixAsMorphism_comp,hG]⟩
  hom_inv_id := by
    apply Karoubi.hom_ext
    change matrixAsMorphism F≫matrixAsMorphism G=matrixAsMorphism p
    rw [matrixAsMorphism_comp,hGF]
  inv_hom_id := by
    apply Karoubi.hom_ext
    change matrixAsMorphism G≫matrixAsMorphism F=matrixAsMorphism p
    rw [matrixAsMorphism_comp,hFG]

omit [Ring R] [StarRing R] [Fintype ι] in
theorem hyperbolic_first_block (A B C D : Matrix ι ι R) :
    (fromBlocks A B C D).toBlocks₁₁=A := rfl

omit [Ring R] [StarRing R] [Fintype ι] in
theorem hyperbolic_second_block (A B C D : Matrix ι ι R) :
    (fromBlocks A B C D).toBlocks₂₂=D := rfl

variable (p : Matrix ι ι R) (hp : p*p=p)
  (U : (HermitianFormData.hyperbolic p hp).Isometry (HermitianFormData.hyperbolic p hp))
  (hF : U.forward=fromBlocks U.forward.toBlocks₁₁ 0 0 U.forward.toBlocks₂₂)
  (hG : U.backward=fromBlocks U.backward.toBlocks₁₁ 0 0 U.backward.toBlocks₂₂)

def hyperbolicMonodromyFirst
    (hF : U.forward=fromBlocks U.forward.toBlocks₁₁ 0 0 U.forward.toBlocks₂₂)
    (hG : U.backward=fromBlocks U.backward.toBlocks₁₁ 0 0 U.backward.toBlocks₂₂) : idempotentProjective p hp≅idempotentProjective p hp := by
  let F := U.forward.toBlocks₁₁
  let G := U.backward.toBlocks₁₁
  have hf : p*F*p=F := by
    have h := congrArg Matrix.toBlocks₁₁ U.forward_corner
    rw [hF] at h
    simpa only [HermitianFormData.hyperbolic,fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,
      hyperbolic_first_block] using h
  have hg : p*G*p=G := by
    have h := congrArg Matrix.toBlocks₁₁ U.backward_corner
    rw [hG] at h
    simpa only [HermitianFormData.hyperbolic,fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,
      hyperbolic_first_block] using h
  have hgf : G*F=p := by
    have h := congrArg Matrix.toBlocks₁₁ U.backward_forward
    rw [hF,hG] at h
    simpa only [HermitianFormData.hyperbolic,fromBlocks_multiply,Matrix.mul_zero,add_zero,hyperbolic_first_block] using h
  have hfg : F*G=p := by
    have h := congrArg Matrix.toBlocks₁₁ U.forward_backward
    rw [hF,hG] at h
    simpa only [HermitianFormData.hyperbolic,fromBlocks_multiply,Matrix.mul_zero,add_zero,hyperbolic_first_block] using h
  exact idempotentProjectiveAuto p hp F G hf hg hgf hfg

def hyperbolicMonodromySecond
    (hF : U.forward=fromBlocks U.forward.toBlocks₁₁ 0 0 U.forward.toBlocks₂₂)
    (hG : U.backward=fromBlocks U.backward.toBlocks₁₁ 0 0 U.backward.toBlocks₂₂) : projectiveDualObj (ringAdjoint R) (idempotentProjective p hp)≅
    projectiveDualObj (ringAdjoint R) (idempotentProjective p hp) := by
  let F := U.forward.toBlocks₂₂
  let G := U.backward.toBlocks₂₂
  have hp' : pᴴ*pᴴ=pᴴ := by rw [← conjTranspose_mul,hp]
  have hf : pᴴ*F*pᴴ=F := by
    have h := congrArg Matrix.toBlocks₂₂ U.forward_corner
    rw [hF] at h
    simpa only [HermitianFormData.hyperbolic,fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,
      hyperbolic_second_block] using h
  have hg : pᴴ*G*pᴴ=G := by
    have h := congrArg Matrix.toBlocks₂₂ U.backward_corner
    rw [hG] at h
    simpa only [HermitianFormData.hyperbolic,fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,
      hyperbolic_second_block] using h
  have hgf : G*F=pᴴ := by
    have h := congrArg Matrix.toBlocks₂₂ U.backward_forward
    rw [hF,hG] at h
    simpa only [HermitianFormData.hyperbolic,fromBlocks_multiply,Matrix.mul_zero,zero_add,hyperbolic_second_block] using h
  have hfg : F*G=pᴴ := by
    have h := congrArg Matrix.toBlocks₂₂ U.forward_backward
    rw [hF,hG] at h
    simpa only [HermitianFormData.hyperbolic,fromBlocks_multiply,Matrix.mul_zero,zero_add,hyperbolic_second_block] using h
  exact idempotentProjectiveAuto pᴴ hp' F G hf hg hgf hfg

include hF hG in
theorem hyperbolicMonodromy_intertwine :
    (biprod.mapIso (hyperbolicMonodromySecond p hp U hF hG) (hyperbolicMonodromyFirst p hp U hF hG)).hom≫
      (hyperbolicProjectiveIso p hp).hom=
      (hyperbolicProjectiveIso p hp).hom≫(hermitianProjectiveIso U).hom := by
  apply biprod.hom_ext'
  · change biprod.inl≫biprod.map _ _≫biprod.desc (hyperbolicDualSection p hp) (hyperbolicSection p hp)=
      biprod.inl≫biprod.desc (hyperbolicDualSection p hp) (hyperbolicSection p hp)≫_
    rw [biprod.inl_map_assoc,biprod.inl_desc_assoc,biprod.inl_desc]
    apply Karoubi.hom_ext
    change matrixAsMorphism U.forward.toBlocks₂₂≫matrixAsMorphism (fromRows 0 pᴴ)=
      matrixAsMorphism (fromRows 0 pᴴ)≫matrixAsMorphism U.forward
    rw [matrixAsMorphism_comp,matrixAsMorphism_comp]
    have hf : pᴴ*U.forward.toBlocks₂₂=U.forward.toBlocks₂₂ := by
      have h := congrArg Matrix.toBlocks₂₂ U.projection_forward
      rw [hF] at h
      simpa only [HermitianFormData.hyperbolic,fromBlocks_multiply,Matrix.mul_zero,zero_add,hyperbolic_second_block] using h
    have hg : U.forward.toBlocks₂₂*pᴴ=U.forward.toBlocks₂₂ := by
      have h := congrArg Matrix.toBlocks₂₂ U.forward_projection
      rw [hF] at h
      simpa only [HermitianFormData.hyperbolic,fromBlocks_multiply,Matrix.mul_zero,zero_add,hyperbolic_second_block] using h
    rw [fromRows_mul,hf,hF,fromBlocks_mul_fromRows]
    simp [hg]
  · change biprod.inr≫biprod.map _ _≫biprod.desc (hyperbolicDualSection p hp) (hyperbolicSection p hp)=
      biprod.inr≫biprod.desc (hyperbolicDualSection p hp) (hyperbolicSection p hp)≫_
    rw [biprod.inr_map_assoc,biprod.inr_desc_assoc,biprod.inr_desc]
    apply Karoubi.hom_ext
    change matrixAsMorphism U.forward.toBlocks₁₁≫matrixAsMorphism (fromRows p 0)=
      matrixAsMorphism (fromRows p 0)≫matrixAsMorphism U.forward
    rw [matrixAsMorphism_comp,matrixAsMorphism_comp]
    have hf : p*U.forward.toBlocks₁₁=U.forward.toBlocks₁₁ := by
      have h := congrArg Matrix.toBlocks₁₁ U.projection_forward
      rw [hF] at h
      simpa only [HermitianFormData.hyperbolic,fromBlocks_multiply,Matrix.mul_zero,add_zero,hyperbolic_first_block] using h
    have hg : U.forward.toBlocks₁₁*p=U.forward.toBlocks₁₁ := by
      have h := congrArg Matrix.toBlocks₁₁ U.forward_projection
      rw [hF] at h
      simpa only [HermitianFormData.hyperbolic,fromBlocks_multiply,Matrix.mul_zero,add_zero,hyperbolic_first_block] using h
    rw [fromRows_mul,hf,hF,fromBlocks_mul_fromRows]
    simp [hg]

set_option backward.isDefEq.respectTransparency false in
include hF hG in
theorem hermitianTorus_hyperbolic_block_zero (H : ProjectiveHomUniqueHalf (C:=RingFree R)) :
    hermitianTorusClass (HermitianFormData.hyperbolic p hp) U H=0 := by
  let d := ringAdjoint R
  let e := hyperbolicProjectiveIso p hp
  let J := hyperbolicTransportedPairing p hp
  let A := hyperbolicMonodromySecond p hp U hF hG
  let B := hyperbolicMonodromyFirst p hp U hF hG
  let V := biprod.mapIso A B
  let W := hermitianProjectiveIso U
  have he : V.hom≫e.hom=e.hom≫W.hom := hyperbolicMonodromy_intertwine p hp U hF hG
  have he' : e.inv≫V.hom=W.hom≫e.inv := by
    have h := congrArg (fun z=>e.inv≫z≫e.inv) he
    simpa only [Category.assoc,Iso.inv_hom_id_assoc,Iso.hom_inv_id,Category.comp_id] using h
  have hV : projectiveAdjoint d V.hom≫J.hom≫V.hom=J.hom := by
    have hJ : J.hom=projectiveAdjoint d e.inv≫(hermitianDegreeZeroIso (HermitianFormData.hyperbolic p hp)).hom≫e.inv :=
      hyperbolicTransportedPairing_hom p hp
    rw [hJ]
    simp only [Category.assoc]
    rw [← Category.assoc (projectiveAdjoint d V.hom),← projectiveAdjoint_comp,he',projectiveAdjoint_comp]
    simp only [Category.assoc]
    have hW := hermitianTorus_unitary (HermitianFormData.hyperbolic p hp) U
    simpa only [Category.assoc] using congrArg (fun z => projectiveAdjoint d e.inv≫z≫e.inv) hW
  have hS := hyperbolicTransportedPairing_symmetric p hp
  have h := torusBlock_class_zero d H A B J hS hV
    (hyperbolicTransportedPairing_fst p hp) (hyperbolicTransportedPairing_snd p hp)
  exact (torus_isometry_class d H J (hermitianDegreeZeroIso _) V W hS
    (hermitianTorus_symmetric _) hV (hermitianTorus_unitary _ _) e
    (hyperbolicTransportedPairing_isometry p hp) he).symm.trans h

end Novikov
