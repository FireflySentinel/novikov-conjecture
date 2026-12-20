module

public import Novikov.LFormationHermitianTorusPath
public import Novikov.LFormationTorusSum

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open Matrix
open scoped Classical Matrix

namespace Novikov

open ProjectiveLFunctor AdditiveAdjoint

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

universe u
variable {R : Type u} [Ring R] [StarRing R]
  {ι κ : Type} [Fintype ι] [Fintype κ]
  (a : HermitianFormData R ι) (b : HermitianFormData R κ)

theorem hermitianSum_inl_fst : hermitianSumInl a b≫hermitianSumFst a b=𝟙 _ := by
  apply Karoubi.hom_ext
  change matrixAsMorphism (fromRows a.projection 0)≫matrixAsMorphism (fromCols a.projection 0)=
    matrixAsMorphism a.projection
  rw [matrixAsMorphism_comp,fromCols_mul_fromRows,a.projection_sq,Matrix.zero_mul,add_zero]

theorem hermitianSum_inr_snd : hermitianSumInr a b≫hermitianSumSnd a b=𝟙 _ := by
  apply Karoubi.hom_ext
  change matrixAsMorphism (fromRows 0 b.projection)≫matrixAsMorphism (fromCols 0 b.projection)=
    matrixAsMorphism b.projection
  rw [matrixAsMorphism_comp,fromCols_mul_fromRows,b.projection_sq,Matrix.zero_mul,zero_add]

theorem hermitianSum_inl_snd : hermitianSumInl a b≫hermitianSumSnd a b=0 := by
  apply Karoubi.hom_ext
  change matrixAsMorphism (fromRows a.projection 0)≫matrixAsMorphism (fromCols 0 b.projection)=
    matrixAsMorphism (0 : Matrix κ ι R)
  rw [matrixAsMorphism_comp,fromCols_mul_fromRows,Matrix.zero_mul,Matrix.mul_zero,add_zero]

theorem hermitianSum_inr_fst : hermitianSumInr a b≫hermitianSumFst a b=0 := by
  apply Karoubi.hom_ext
  change matrixAsMorphism (fromRows 0 b.projection)≫matrixAsMorphism (fromCols a.projection 0)=
    matrixAsMorphism (0 : Matrix ι κ R)
  rw [matrixAsMorphism_comp,fromCols_mul_fromRows,Matrix.mul_zero,Matrix.zero_mul,add_zero]

theorem hermitianSum_total : hermitianSumFst a b≫hermitianSumInl a b+
    hermitianSumSnd a b≫hermitianSumInr a b=𝟙 _ := by
  apply Karoubi.hom_ext
  change matrixAsMorphism (fromCols a.projection 0)≫matrixAsMorphism (fromRows a.projection 0)+
    matrixAsMorphism (fromCols 0 b.projection)≫matrixAsMorphism (fromRows 0 b.projection)=
    matrixAsMorphism (fromBlocks a.projection 0 0 b.projection)
  rw [matrixAsMorphism_comp,matrixAsMorphism_comp]
  change matrixAsMorphism ((fromRows a.projection 0)*(fromCols a.projection 0)+
    (fromRows 0 b.projection)*(fromCols 0 b.projection))=_
  simp only [fromRows_mul_fromCols,a.projection_sq,b.projection_sq,Matrix.mul_zero,Matrix.zero_mul]
  congr 1
  ext i j
  cases i <;> cases j <;> simp [fromBlocks]

def hermitianSumIso : hermitianProjective a⊞hermitianProjective b≅hermitianProjective (a.orthogonalSum b) where
  hom := biprod.desc (hermitianSumInl a b) (hermitianSumInr a b)
  inv := biprod.lift (hermitianSumFst a b) (hermitianSumSnd a b)
  hom_inv_id := by
    apply biprod.hom_ext'
    · apply biprod.hom_ext
      · simp only [Category.assoc,biprod.inl_desc_assoc,biprod.lift_fst,Category.comp_id,biprod.inl_fst,
          hermitianSum_inl_fst]
      · simp only [Category.assoc,biprod.inl_desc_assoc,biprod.lift_snd,Category.comp_id,biprod.inl_snd,
          hermitianSum_inl_snd]
    · apply biprod.hom_ext
      · simp only [Category.assoc,biprod.inr_desc_assoc,biprod.lift_fst,Category.comp_id,biprod.inr_fst,
          hermitianSum_inr_fst]
      · simp only [Category.assoc,biprod.inr_desc_assoc,biprod.lift_snd,Category.comp_id,biprod.inr_snd,
          hermitianSum_inr_snd]
  inv_hom_id := by rw [biprod.lift_desc,hermitianSum_total]

set_option backward.isDefEq.respectTransparency false in
theorem hermitianSumIso_pairing :
    projectiveAdjoint (ringAdjoint R) (hermitianSumIso a b).hom≫
      (torusSumPairing (ringAdjoint R) (hermitianDegreeZeroIso a) (hermitianDegreeZeroIso b)).hom≫
      (hermitianSumIso a b).hom=(hermitianDegreeZeroIso (a.orthogonalSum b)).hom := by
  let e := hermitianSumIso a b
  rw [torusSumPairing_hom]
  have h₁ : (biprod.inl : hermitianProjective a⟶_)≫e.hom=hermitianSumInl a b := biprod.inl_desc _ _
  have h₂ : (biprod.inr : hermitianProjective b⟶_)≫e.hom=hermitianSumInr a b := biprod.inr_desc _ _
  change projectiveAdjoint (ringAdjoint R) e.hom≫
    (projectiveAdjoint (ringAdjoint R) (biprod.inl : hermitianProjective a⟶_)≫
       (hermitianDegreeZeroIso a).hom≫biprod.inl+
     projectiveAdjoint (ringAdjoint R) (biprod.inr : hermitianProjective b⟶_)≫
       (hermitianDegreeZeroIso b).hom≫biprod.inr)≫e.hom=_
  simp only [add_comp,comp_add,Category.assoc]
  rw [← Category.assoc (projectiveAdjoint (ringAdjoint R) e.hom),
    ← Category.assoc (projectiveAdjoint (ringAdjoint R) e.hom),← projectiveAdjoint_comp,← projectiveAdjoint_comp,h₁,h₂]
  apply Karoubi.hom_ext
  change matrixAsMorphism (fromRows a.projection 0)ᴴ≫matrixAsMorphism a.inverse≫
      matrixAsMorphism (fromRows a.projection 0)+
    matrixAsMorphism (fromRows 0 b.projection)ᴴ≫matrixAsMorphism b.inverse≫matrixAsMorphism (fromRows 0 b.projection)=
    matrixAsMorphism (fromBlocks a.inverse 0 0 b.inverse)
  rw [matrixAsMorphism_comp,matrixAsMorphism_comp,matrixAsMorphism_comp,matrixAsMorphism_comp]
  change matrixAsMorphism ((fromRows a.projection 0)*a.inverse*(fromRows a.projection 0)ᴴ+
    (fromRows 0 b.projection)*b.inverse*(fromRows 0 b.projection)ᴴ)=_
  simp [fromRows_mul,conjTranspose_fromRows_eq_fromCols_conjTranspose,
    a.projection_inverse,a.inverse_projection_star,b.projection_inverse,b.inverse_projection_star]
  congr 1
  ext i j
  cases i <;> cases j <;> simp [fromBlocks,fromCols,fromRows]

set_option backward.isDefEq.respectTransparency false in
theorem hermitianSumIso_intertwine (U : a.Isometry a) (V : b.Isometry b) :
    (biprod.mapIso (hermitianProjectiveIso U) (hermitianProjectiveIso V)).hom≫(hermitianSumIso a b).hom=
      (hermitianSumIso a b).hom≫(hermitianProjectiveIso (U.orthogonalSum V)).hom := by
  apply biprod.hom_ext'
  · change biprod.inl≫biprod.map (hermitianProjectiveIso U).hom (hermitianProjectiveIso V).hom≫
      biprod.desc (hermitianSumInl a b) (hermitianSumInr a b)=
      biprod.inl≫biprod.desc (hermitianSumInl a b) (hermitianSumInr a b)≫_
    rw [biprod.inl_map_assoc,biprod.inl_desc_assoc,biprod.inl_desc]
    apply Karoubi.hom_ext
    change matrixAsMorphism U.forward≫matrixAsMorphism (fromRows a.projection 0)=
      matrixAsMorphism (fromRows a.projection 0)≫matrixAsMorphism (fromBlocks U.forward 0 0 V.forward)
    rw [matrixAsMorphism_comp,matrixAsMorphism_comp]
    simp [fromRows_mul,fromBlocks_mul_fromRows,U.projection_forward,U.forward_projection]
  · change biprod.inr≫biprod.map (hermitianProjectiveIso U).hom (hermitianProjectiveIso V).hom≫
      biprod.desc (hermitianSumInl a b) (hermitianSumInr a b)=
      biprod.inr≫biprod.desc (hermitianSumInl a b) (hermitianSumInr a b)≫_
    rw [biprod.inr_map_assoc,biprod.inr_desc_assoc,biprod.inr_desc]
    apply Karoubi.hom_ext
    change matrixAsMorphism V.forward≫matrixAsMorphism (fromRows 0 b.projection)=
      matrixAsMorphism (fromRows 0 b.projection)≫matrixAsMorphism (fromBlocks U.forward 0 0 V.forward)
    rw [matrixAsMorphism_comp,matrixAsMorphism_comp]
    simp [fromRows_mul,fromBlocks_mul_fromRows,V.projection_forward,V.forward_projection]

theorem hermitianTorus_sum (U : a.Isometry a) (V : b.Isometry b)
    (H : ProjectiveHomUniqueHalf (C:=RingFree R)) :
    hermitianTorusClass (a.orthogonalSum b) (U.orthogonalSum V) H=
      hermitianTorusClass a U H+hermitianTorusClass b V H := by
  let J := hermitianDegreeZeroIso a
  let K := hermitianDegreeZeroIso b
  let W := hermitianProjectiveIso U
  let Z := hermitianProjectiveIso V
  have hJ := hermitianTorus_symmetric a
  have hK := hermitianTorus_symmetric b
  have hW := hermitianTorus_unitary a U
  have hZ := hermitianTorus_unitary b V
  have h := torus_isometry_class (ringAdjoint R) H (torusSumPairing (ringAdjoint R) J K)
    (hermitianDegreeZeroIso (a.orthogonalSum b)) (biprod.mapIso W Z)
    (hermitianProjectiveIso (U.orthogonalSum V))
    (torusSumPairing_symmetric _ J K hJ hK) (hermitianTorus_symmetric _)
    (torusSumPairing_unitary _ J K W Z hW hZ) (hermitianTorus_unitary _ _)
    (hermitianSumIso a b) (hermitianSumIso_pairing a b) (hermitianSumIso_intertwine a b U V)
  exact h.symm.trans (torusSum_class _ J K W Z hW hZ H hJ hK)

end Novikov
