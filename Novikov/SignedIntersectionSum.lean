module

public import Novikov.IntersectionWitt
public import Mathlib.LinearAlgebra.Basis.Prod

@[expose] public section

noncomputable section

open scoped Classical Matrix
open Matrix

namespace Novikov

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

variable (B : LinearMap.BilinForm ℚ V) (C : LinearMap.BilinForm ℚ W)

def signedProductForm : LinearMap.BilinForm ℚ (V × W) where
  toFun x := {
    toFun := fun y => B x.1 y.1 - C x.2 y.2
    map_add' x y := by simp only [Prod.fst_add,Prod.snd_add,map_add]; ring
    map_smul' r y := by simp [map_smul]; ring }
  map_add' x y := by apply LinearMap.ext; intro z; change B (x.1+y.1) z.1 - C (x.2+y.2) z.2 = (B x.1 z.1 - C x.2 z.2)+(B y.1 z.1 - C y.2 z.2); simp only [map_add,LinearMap.add_apply]; ring
  map_smul' r x := by apply LinearMap.ext; intro z; change B (r • x.1) z.1 - C (r • x.2) z.2 = r • (B x.1 z.1 - C x.2 z.2); simp; ring

lemma signedProductForm_apply (x y : V × W) : signedProductForm B C x y = B x.1 y.1 - C x.2 y.2 := rfl

lemma signedProductForm_nondegenerate (hB : B.Nondegenerate) (hC : C.Nondegenerate) : (signedProductForm B C).Nondegenerate := by
  constructor
  · intro x hx
    apply Prod.ext
    · apply hB.1
      intro t
      have h := hx (t,0)
      rw [signedProductForm_apply,map_zero,sub_zero] at h
      exact h
    · apply hC.1
      intro t
      have h := hx (0,t)
      rw [signedProductForm_apply,map_zero,zero_sub,neg_eq_zero] at h
      exact h
  · intro x hx
    apply Prod.ext
    · apply hB.2
      intro t
      have h := hx (t,0)
      rw [signedProductForm_apply,map_zero,LinearMap.zero_apply,sub_zero] at h
      exact h
    · apply hC.2
      intro t
      have h := hx (0,t)
      rw [signedProductForm_apply,map_zero,LinearMap.zero_apply,zero_sub,neg_eq_zero] at h
      exact h

lemma signedProductForm_symmetric (hB : B.IsSymm) (hC : C.IsSymm) : (signedProductForm B C).IsSymm := by
  constructor
  intro x y
  simp only [signedProductForm_apply]
  rw [hB.eq x.1 y.1,hC.eq x.2 y.2]

section Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

set_option backward.isDefEq.respectTransparency false in
lemma signedProductForm_gram (b : Module.Basis ι ℚ V) (c : Module.Basis κ ℚ W)
    (hB : B.Nondegenerate) (hC : C.Nondegenerate) (hBS : B.IsSymm) (hCS : C.IsSymm) :
    (hermitianDataOfBilinForm (signedProductForm B C) (b.prod c) (signedProductForm_nondegenerate B C hB hC) (signedProductForm_symmetric B C hBS hCS)).gram =
      ((hermitianDataOfBilinForm B b hB hBS).orthogonalSum (hermitianDataOfBilinForm C c hC hCS).negative).gram := by
  change LinearMap.BilinForm.toMatrix (b.prod c) (signedProductForm B C) = fromBlocks (LinearMap.BilinForm.toMatrix b B) 0 0 (-LinearMap.BilinForm.toMatrix c C)
  ext (i|i) (j|j)
  all_goals rw [LinearMap.BilinForm.toMatrix_apply,signedProductForm_apply]
  · rw [Module.Basis.prod_apply_inl_fst,Module.Basis.prod_apply_inl_fst,Module.Basis.prod_apply_inl_snd,Module.Basis.prod_apply_inl_snd,map_zero,sub_zero]
    exact (LinearMap.BilinForm.toMatrix_apply b B i j).symm
  · rw [Module.Basis.prod_apply_inl_fst,Module.Basis.prod_apply_inr_fst,Module.Basis.prod_apply_inl_snd,Module.Basis.prod_apply_inr_snd,map_zero,map_zero,LinearMap.zero_apply,sub_zero]
    rfl
  · rw [Module.Basis.prod_apply_inr_fst,Module.Basis.prod_apply_inl_fst,Module.Basis.prod_apply_inr_snd,Module.Basis.prod_apply_inl_snd,map_zero,LinearMap.zero_apply,map_zero,sub_zero]
    rfl
  · rw [Module.Basis.prod_apply_inr_fst,Module.Basis.prod_apply_inr_fst,Module.Basis.prod_apply_inr_snd,Module.Basis.prod_apply_inr_snd,map_zero,zero_sub]
    change -C (c i) (c j) = -(LinearMap.BilinForm.toMatrix c C) i j
    rw [LinearMap.BilinForm.toMatrix_apply]

set_option backward.isDefEq.respectTransparency false in
def signedProductForm_isometry (b : Module.Basis ι ℚ V) (c : Module.Basis κ ℚ W)
    (hB : B.Nondegenerate) (hC : C.Nondegenerate) (hBS : B.IsSymm) (hCS : C.IsSymm) :
    (hermitianDataOfBilinForm (signedProductForm B C) (b.prod c) (signedProductForm_nondegenerate B C hB hC) (signedProductForm_symmetric B C hBS hCS)).Isometry
      ((hermitianDataOfBilinForm B b hB hBS).orthogonalSum (hermitianDataOfBilinForm C c hC hCS).negative) where
  forward := 1
  backward := 1
  forward_corner := by simp [hermitianDataOfBilinForm,HermitianFormData.orthogonalSum,HermitianFormData.negative,fromBlocks_one]
  backward_corner := by simp [hermitianDataOfBilinForm,HermitianFormData.orthogonalSum,HermitianFormData.negative,fromBlocks_one]
  backward_forward := by simp [hermitianDataOfBilinForm]
  forward_backward := by simp [hermitianDataOfBilinForm,HermitianFormData.orthogonalSum,HermitianFormData.negative,fromBlocks_one]
  preserves_gram := by rw [conjTranspose_one,one_mul,mul_one,signedProductForm_gram]

omit [DecidableEq ι] in
lemma witt_map_negative_rationalComplex (a : HermitianFormData ℚ ι) : Witt.map rationalComplexStarHom (Witt.ofData a.negative) = - Witt.map rationalComplexStarHom (Witt.ofData a) := by
  rw [Witt.map_ofData,Witt.map_ofData]
  have h : a.negative.map rationalComplexStarHom = (a.map rationalComplexStarHom).negative := by
    apply HermitianFormData.ext'
    · rfl
    · ext i j; simp [HermitianFormData.negative,HermitianFormData.map]
    · ext i j; simp [HermitianFormData.negative,HermitianFormData.map]
  rw [h,Witt.ofData_negative]

end Matrix

end Novikov
