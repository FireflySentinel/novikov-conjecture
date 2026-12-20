module

public import Novikov.IntersectionWitt
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

@[expose] public section

noncomputable section

open TensorProduct LinearMap
open scoped Classical TensorProduct Matrix

namespace Novikov

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]

def rationalBilinSignature (B : LinearMap.BilinForm ℚ V) (hB : B.Nondegenerate) (hS : B.IsSymm) : ℤ :=
  complexWittSignature (Witt.map rationalComplexStarHom (Witt.ofData (hermitianDataOfBilinForm B (Module.finBasis ℚ V) hB hS)))

def realSignInteger (x : ℝ) : ℤ := if 0<x then 1 else if x<0 then -1 else 0

lemma realSignInteger_mul (x y : ℝ) : realSignInteger (x*y) = realSignInteger x * realSignInteger y := by
  rcases lt_trichotomy x 0 with hx|hx|hx <;> rcases lt_trichotomy y 0 with hy|hy|hy
  · simp [realSignInteger,hx,hy,not_lt.mpr hx.le,not_lt.mpr hy.le,mul_pos_of_neg_of_neg hx hy]
  · subst y; simp [realSignInteger]
  · simp [realSignInteger,hx,hy,not_lt.mpr hx.le,mul_neg_of_neg_of_pos hx hy,not_lt.mpr (mul_neg_of_neg_of_pos hx hy).le]
  · subst x; simp [realSignInteger]
  · subst x; simp [realSignInteger]
  · subst x; simp [realSignInteger]
  · simp [realSignInteger,hx,hy,not_lt.mpr hy.le,mul_neg_of_pos_of_neg hx hy,not_lt.mpr (mul_neg_of_pos_of_neg hx hy).le]
  · subst y; simp [realSignInteger]
  · simp [realSignInteger,hx,hy,mul_pos hx hy]

lemma complexFormSignature_diagonal_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℝ) :
    complexFormSignature (complexDiagonalForm w) = ∑ i, realSignInteger (w i) := by
  rw [complexFormSignature_diagonal,Fintype.card_subtype,Fintype.card_subtype]
  unfold realSignInteger
  rw [←Finset.sum_boole (fun i => 0<w i),←Finset.sum_boole (fun i => w i<0)]
  simp only [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases lt_trichotomy (w i) 0 with h|h|h
  · simp [h,not_lt.mpr h.le]
  · simp [h]
  · simp [h,not_lt.mpr h.le]

set_option backward.isDefEq.respectTransparency false in
lemma rationalBilinSignature_basis {ι : Type*} [Fintype ι] [DecidableEq ι] (B : LinearMap.BilinForm ℚ V)
    (hB : B.Nondegenerate) (hS : B.IsSymm) (b : Module.Basis ι ℚ V) :
    rationalBilinSignature B hB hS =
      complexFormSignature ((hermitianDataOfBilinForm B b hB hS).map rationalComplexStarHom) := by
  unfold rationalBilinSignature
  rw [Witt.ofData_isometry _ _ (hermitianDataOfBilinForm_isometry B B (Module.finBasis ℚ V) b hB hB hS hS
    (LinearEquiv.refl ℚ V) (by intro x y; rfl)),Witt.map_ofData,complexWittSignature_ofData]

set_option backward.isDefEq.respectTransparency false in
lemma rationalBilinSignature_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι] (B : LinearMap.BilinForm ℚ V)
    (hB : B.Nondegenerate) (hS : B.IsSymm) (b : Module.Basis ι ℚ V) (hO : B.iIsOrtho b) :
    rationalBilinSignature B hB hS = ∑ i, realSignInteger (B (b i) (b i) : ℝ) := by
  rw [rationalBilinSignature_basis B hB hS b]
  let A := (hermitianDataOfBilinForm B b hB hS).map rationalComplexStarHom
  let D := complexDiagonalForm (fun i => (B (b i) (b i) : ℝ))
  have hg : A.gram = D.gram := by
    ext i j
    change rationalComplexStarHom ((LinearMap.BilinForm.toMatrix b B) i j) = _
    rw [LinearMap.BilinForm.toMatrix_apply]
    change (B (b i) (b j) : ℂ) = _
    by_cases hij : i=j
    · subst j
      simp [D,complexDiagonalForm,diagonalHermitianForm]
    · rw [hO hij]
      simp [D,complexDiagonalForm,diagonalHermitianForm,hij]
  have hsig := complexFormSignature_congruence A D 1 1 (by simpa using hg) (by simpa using hg.symm)
  rw [hsig,complexFormSignature_diagonal_sum]

omit [FiniteDimensional ℚ V] [FiniteDimensional ℚ W] in
lemma tensorBilinForm_orthogonal {ι κ : Type*} (B : LinearMap.BilinForm ℚ V) (C : LinearMap.BilinForm ℚ W)
    (b : Module.Basis ι ℚ V) (c : Module.Basis κ ℚ W) (hB : B.iIsOrtho b) (hC : C.iIsOrtho c) :
    LinearMap.BilinForm.iIsOrtho (B.tmul C) (b.tensorProduct c) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  change (B.tmul C) (b.tensorProduct c (i,j)) (b.tensorProduct c (k,l)) = 0
  rw [Module.Basis.tensorProduct_apply,Module.Basis.tensorProduct_apply,LinearMap.BilinForm.tensorDistrib_tmul]
  by_cases hik : i=k
  · subst k
    have hjl : j≠l := by intro he; subst l; exact h rfl
    rw [hC hjl,zero_smul]
  · rw [hB hik,smul_zero]

theorem tensorBilinForm_nondegenerate (B : LinearMap.BilinForm ℚ V) (C : LinearMap.BilinForm ℚ W)
    (hB : B.Nondegenerate) (hC : C.Nondegenerate) (hBS : B.IsSymm) (hCS : C.IsSymm) :
    (B.tmul C).Nondegenerate := by
  obtain ⟨b,hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := B) (LinearMap.BilinForm.isSymm_iff.mp hBS)
  obtain ⟨c,hc⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := C) (LinearMap.BilinForm.isSymm_iff.mp hCS)
  apply (LinearMap.BilinForm.iIsOrtho.nondegenerate_iff_not_isOrtho_basis_self _ _ (tensorBilinForm_orthogonal B C b c hb hc)).mpr
  rintro ⟨i,j⟩
  rw [Module.Basis.tensorProduct_apply,LinearMap.BilinForm.tensorDistrib_tmul]
  exact mul_ne_zero (LinearMap.BilinForm.iIsOrtho.not_isOrtho_basis_self_of_nondegenerate (v := c) hc hC j) (LinearMap.BilinForm.iIsOrtho.not_isOrtho_basis_self_of_nondegenerate (v := b) hb hB i)

theorem rationalBilinSignature_tensor (B : LinearMap.BilinForm ℚ V) (C : LinearMap.BilinForm ℚ W)
    (hB : B.Nondegenerate) (hC : C.Nondegenerate) (hBS : B.IsSymm) (hCS : C.IsSymm) :
    rationalBilinSignature (B.tmul C) (tensorBilinForm_nondegenerate B C hB hC hBS hCS) (LinearMap.BilinForm.isSymm_iff.mpr (LinearMap.IsSymm.tmul (B₁ := B) (B₂ := C) (LinearMap.BilinForm.isSymm_iff.mp hBS) (LinearMap.BilinForm.isSymm_iff.mp hCS))) =
      rationalBilinSignature B hB hBS * rationalBilinSignature C hC hCS := by
  obtain ⟨b,hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := B) (LinearMap.BilinForm.isSymm_iff.mp hBS)
  obtain ⟨c,hc⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := C) (LinearMap.BilinForm.isSymm_iff.mp hCS)
  rw [rationalBilinSignature_orthogonal B hB hBS b hb,rationalBilinSignature_orthogonal C hC hCS c hc,
    rationalBilinSignature_orthogonal _ _ _ (b.tensorProduct c) (tensorBilinForm_orthogonal B C b c hb hc)]
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Module.Basis.tensorProduct_apply,LinearMap.BilinForm.tensorDistrib_tmul,smul_eq_mul,Rat.cast_mul,realSignInteger_mul,mul_comm]

end Novikov
