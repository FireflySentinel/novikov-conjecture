module

public import Novikov.TensorSignature
public import Novikov.SignedIntersectionSum

@[expose] public section

noncomputable section

open CategoryTheory LinearMap
open scoped Classical

namespace Novikov

universe u

variable {V W : Type u} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]

theorem rationalBilinSignature_isometry (B : LinearMap.BilinForm ℚ V) (C : LinearMap.BilinForm ℚ W)
    (hB : B.Nondegenerate) (hC : C.Nondegenerate) (hBS : B.IsSymm) (hCS : C.IsSymm)
    (e : V ≃ₗ[ℚ] W) (he : ∀ x y, C (e x) (e y) = B x y) :
    rationalBilinSignature B hB hBS = rationalBilinSignature C hC hCS := by
  unfold rationalBilinSignature
  rw [Witt.ofData_isometry _ _ (hermitianDataOfBilinForm_isometry B C (Module.finBasis ℚ V) (Module.finBasis ℚ W) hB hC hBS hCS e he)]

omit [FiniteDimensional ℚ V] in
lemma rationalBilinForm_neg_nondegenerate (B : LinearMap.BilinForm ℚ V) (h : B.Nondegenerate) : (-B).Nondegenerate := by
  constructor
  · intro x hx
    apply h.1
    intro y
    exact neg_eq_zero.mp (hx y)
  · intro x hx
    apply h.2
    intro y
    exact neg_eq_zero.mp (hx y)

lemma realSignInteger_neg (x : ℝ) : realSignInteger (-x) = -realSignInteger x := by
  rcases lt_trichotomy x 0 with h|h|h
  · simp [realSignInteger,h,not_lt.mpr h.le]
  · simp [h,realSignInteger]
  · simp [realSignInteger,h,not_lt.mpr h.le]

theorem rationalBilinSignature_neg (B : LinearMap.BilinForm ℚ V) (hB : B.Nondegenerate) (hS : B.IsSymm) :
    rationalBilinSignature (-B) (rationalBilinForm_neg_nondegenerate B hB) hS.neg = -rationalBilinSignature B hB hS := by
  obtain ⟨b,hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := B) (LinearMap.BilinForm.isSymm_iff.mp hS)
  have hb' : (-B).iIsOrtho b := by
    intro i j h
    change (-B) (b i) (b j)=0
    change -(B (b i) (b j))=0
    rw [hb h,neg_zero]
  rw [rationalBilinSignature_orthogonal B hB hS b hb,rationalBilinSignature_orthogonal _ _ _ b hb',←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change realSignInteger ((-(B (b i) (b i)) : ℚ) : ℝ) = _
  rw [Rat.cast_neg,realSignInteger_neg]

theorem rationalBilinSignature_signedProduct (B : LinearMap.BilinForm ℚ V) (C : LinearMap.BilinForm ℚ W)
    (hB : B.Nondegenerate) (hC : C.Nondegenerate) (hBS : B.IsSymm) (hCS : C.IsSymm) :
    rationalBilinSignature (signedProductForm B C) (signedProductForm_nondegenerate B C hB hC)
      (signedProductForm_symmetric B C hBS hCS) = rationalBilinSignature B hB hBS - rationalBilinSignature C hC hCS := by
  let b := Module.finBasis ℚ V
  let c := Module.finBasis ℚ W
  let X := hermitianDataOfBilinForm B b hB hBS
  let Y := hermitianDataOfBilinForm C c hC hCS
  let S := signedProductForm B C
  let S' := hermitianDataOfBilinForm S (b.prod c) (signedProductForm_nondegenerate B C hB hC) (signedProductForm_symmetric B C hBS hCS)
  rw [rationalBilinSignature_basis _ _ _ (b.prod c)]
  rw [←complexWittSignature_ofData,←Witt.map_ofData]
  change complexWittSignature (Witt.map rationalComplexStarHom (Witt.ofData S')) =
    complexWittSignature (Witt.map rationalComplexStarHom (Witt.ofData X)) - complexWittSignature (Witt.map rationalComplexStarHom (Witt.ofData Y))
  rw [Witt.ofData_isometry _ _ (signedProductForm_isometry B C b c hB hC hBS hCS)]
  change complexWittSignature (Witt.map rationalComplexStarHom (Witt.ofData (X.orthogonalSum Y.negative))) = _
  rw [Witt.ofData_sum,map_add,witt_map_negative_rationalComplex,map_add,map_neg]
  exact sub_eq_add_neg _ _ |>.symm

theorem rationalBilinSignature_antiIsometry_zero (B : LinearMap.BilinForm ℚ V)
    (hB : B.Nondegenerate) (hS : B.IsSymm) (e : V ≃ₗ[ℚ] V)
    (he : ∀ x y, B (e x) (e y) = -B x y) :
    rationalBilinSignature B hB hS = 0 := by
  have h := rationalBilinSignature_isometry B (-B) hB (rationalBilinForm_neg_nondegenerate B hB) hS hS.neg e (by
    intro x y
    change -(B (e x) (e y)) = B x y
    rw [he,neg_neg])
  rw [rationalBilinSignature_neg B hB hS] at h
  omega

theorem rationalBilinSignature_orthogonalProduct_zero {U : Type u} [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
    (B : LinearMap.BilinForm ℚ V) (C : LinearMap.BilinForm ℚ W) (D : LinearMap.BilinForm ℚ U)
    (hB : B.Nondegenerate) (hC : C.Nondegenerate) (hD : D.Nondegenerate)
    (hBS : B.IsSymm) (hCS : C.IsSymm) (hDS : D.IsSymm)
    (e : (V × W) ≃ₗ[ℚ] U) (he : ∀ x y, D (e x) (e y) = B x.1 y.1 + C x.2 y.2)
    (hz : rationalBilinSignature C hC hCS=0) :
    rationalBilinSignature D hD hDS = rationalBilinSignature B hB hBS := by
  have hCneg := rationalBilinForm_neg_nondegenerate C hC
  have hCSneg := hCS.neg
  have hisom := rationalBilinSignature_isometry (signedProductForm B (-C)) D
    (signedProductForm_nondegenerate B (-C) hB hCneg) hD (signedProductForm_symmetric B (-C) hBS hCSneg) hDS e
    (by intro x y; rw [he,signedProductForm_apply]; change _ = B _ _ - (-(C _ _)); abel)
  exact hisom.symm.trans (by
    rw [rationalBilinSignature_signedProduct B (-C) hB hCneg hBS hCSneg,rationalBilinSignature_neg C hC hCS,hz,neg_zero,sub_zero])

end Novikov
