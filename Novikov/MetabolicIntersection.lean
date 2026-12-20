module

public import Novikov.IntersectionWitt
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.Dual.Basis

@[expose] public section

noncomputable section

open scoped Classical Matrix
open Matrix LinearMap

namespace Novikov

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

section Lagrangian

variable (B : LinearMap.BilinForm ℚ V) (hB : B.Nondegenerate) (hS : B.IsSymm)
    (L : Submodule ℚ V) (hL : B.orthogonal L = L)

def lagrangianRestriction : V →ₗ[ℚ] Module.Dual ℚ L := L.subtype.dualMap.comp (B.toDual hB).toLinearMap

@[simp] theorem lagrangianRestriction_apply (v : V) (x : L) : lagrangianRestriction B hB L v x = B v x := rfl

theorem lagrangianRestriction_surjective : Function.Surjective (lagrangianRestriction B hB L) :=
  (LinearMap.dualMap_surjective_of_injective L.injective_subtype).comp (B.toDual hB).surjective

include hS hL in
theorem lagrangianRestriction_ker : LinearMap.ker (lagrangianRestriction B hB L) = L := by
  trans B.orthogonal L
  · ext v
    rw [LinearMap.mem_ker, LinearMap.BilinForm.mem_orthogonal_iff]
    constructor
    · intro hv x hx
      rw [hS.eq]
      exact LinearMap.congr_fun hv (⟨x,hx⟩ : L)
    · intro hv
      ext x
      rw [lagrangianRestriction_apply, hS.eq]
      exact hv x.1 x.2
  · exact hL

include hS hL in
set_option backward.isDefEq.respectTransparency false in
def lagrangianSplitting (s : Module.Dual ℚ L →ₗ[ℚ] V) (hs : Function.RightInverse s (lagrangianRestriction B hB L)) : (L × Module.Dual ℚ L) ≃ₗ[ℚ] V := by
  let f := L.subtype.coprod s
  have hf (x : L × Module.Dual ℚ L) : lagrangianRestriction B hB L (f x) = x.2 := by
    change lagrangianRestriction B hB L (x.1.1 + s x.2) = x.2
    have hx : x.1.1 ∈ LinearMap.ker (lagrangianRestriction B hB L) := by rw [lagrangianRestriction_ker B hB hS L hL]; exact x.1.2
    rw [map_add, hs, LinearMap.mem_ker.mp hx,zero_add]
  refine LinearEquiv.ofBijective f ?_
  constructor
  · intro x y h
    have h₂ : x.2 = y.2 := (hf x).symm.trans ((congrArg (lagrangianRestriction B hB L) h).trans (hf y))
    have h₁ : x.1 = y.1 := by
      apply Subtype.ext
      change x.1.1 + s x.2 = y.1.1 + s y.2 at h
      rw [h₂] at h
      exact add_right_cancel h
    exact Prod.ext h₁ h₂
  · intro v
    have hz : v - s (lagrangianRestriction B hB L v) ∈ L := by
      have hzero : v - s (lagrangianRestriction B hB L v) ∈ LinearMap.ker (lagrangianRestriction B hB L) := by rw [LinearMap.mem_ker,map_sub,hs,sub_self]
      rwa [lagrangianRestriction_ker B hB hS L hL] at hzero
    refine ⟨(⟨v - s (lagrangianRestriction B hB L v),hz⟩,lagrangianRestriction B hB L v),?_⟩
    change v - s (lagrangianRestriction B hB L v) + s (lagrangianRestriction B hB L v) = v
    abel

theorem lagrangianSplitting_apply (s : Module.Dual ℚ L →ₗ[ℚ] V) (hs : Function.RightInverse s (lagrangianRestriction B hB L))
    (x : L) (α : Module.Dual ℚ L) : lagrangianSplitting B hB hS L hL s hs (x,α) = x.1 + s α := rfl

end Lagrangian

section Form

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option backward.isDefEq.respectTransparency false in
def metabolicBlockIsometry (a : HermitianFormData ℚ (ι ⊕ ι)) (D : Matrix ι ι ℚ)
    (ha : a.projection = 1) (hg : a.gram = fromBlocks 0 1 1 D) (hD : Dᴴ = D) :
    a.Isometry (HermitianFormData.hyperbolic (1 : Matrix ι ι ℚ) (by simp)) where
  forward := fromBlocks 1 ((1/2 : ℚ) • D) 0 1
  backward := fromBlocks 1 (-(1/2 : ℚ) • D) 0 1
  forward_corner := by simp [HermitianFormData.hyperbolic,ha,fromBlocks_one]
  backward_corner := by simp [HermitianFormData.hyperbolic,ha,fromBlocks_one]
  backward_forward := by simp [ha,fromBlocks_multiply,fromBlocks_one]
  forward_backward := by simp [HermitianFormData.hyperbolic,fromBlocks_multiply,fromBlocks_one]
  preserves_gram := by
    rw [hg]
    have hDT : Dᵀ = D := by rw [←conjTranspose_eq_transpose_of_trivial]; exact hD
    simp [HermitianFormData.hyperbolic,fromBlocks_transpose,fromBlocks_multiply,hDT]
    rw [←add_smul]
    norm_num

set_option backward.isDefEq.respectTransparency false in
theorem hermitianDataOfBilinForm_metabolic (B : LinearMap.BilinForm ℚ V) (b : Module.Basis ι ℚ V)
    (hB : B.Nondegenerate) (hS : B.IsSymm) (L : Submodule ℚ V) (hL : B.orthogonal L = L) :
    Witt.ofData (hermitianDataOfBilinForm B b hB hS) = 0 := by
  let f := lagrangianRestriction B hB L
  obtain ⟨s,hs⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr (lagrangianRestriction_surjective B hB L))
  have hsr : Function.RightInverse s f := fun x => LinearMap.congr_fun hs x
  let e := lagrangianSplitting B hB hS L hL s hsr
  let l := Module.finBasis ℚ L
  let c := (l.prod l.dualBasis).map e
  have hcL (i : Fin (Module.finrank ℚ L)) : c (Sum.inl i) = (l i).1 := by
    change e (l.prod l.dualBasis (Sum.inl i)) = _
    rw [show l.prod l.dualBasis (Sum.inl i) = (l i,0) from Prod.ext (Module.Basis.prod_apply_inl_fst _ _ _) (Module.Basis.prod_apply_inl_snd _ _ _)]
    rw [lagrangianSplitting_apply,map_zero,add_zero]
  have hcR (i : Fin (Module.finrank ℚ L)) : c (Sum.inr i) = s (l.dualBasis i) := by
    change e (l.prod l.dualBasis (Sum.inr i)) = _
    rw [show l.prod l.dualBasis (Sum.inr i) = (0,l.dualBasis i) from Prod.ext (Module.Basis.prod_apply_inr_fst _ _ _) (Module.Basis.prod_apply_inr_snd _ _ _)]
    rw [lagrangianSplitting_apply]
    change 0 + _ = _
    rw [zero_add]
  let D : Matrix (Fin (Module.finrank ℚ L)) (Fin (Module.finrank ℚ L)) ℚ := fun i j => B (s (l.dualBasis i)) (s (l.dualBasis j))
  have hD : Dᴴ = D := by ext i j; rw [Matrix.conjTranspose_apply,star_trivial]; exact hS.eq _ _
  have hg : (hermitianDataOfBilinForm B c hB hS).gram = fromBlocks 0 1 1 D := by
    change LinearMap.BilinForm.toMatrix c B = fromBlocks 0 1 1 D
    ext (i|i) (j|j)
    all_goals rw [LinearMap.BilinForm.toMatrix_apply]
    · change B (c (Sum.inl i)) (c (Sum.inl j)) = 0
      rw [hcL,hcL]
      have hj : (l j).1 ∈ B.orthogonal L := by rw [hL]; exact (l j).2
      exact LinearMap.BilinForm.mem_orthogonal_iff.mp hj _ (l i).2
    · change B (c (Sum.inl i)) (c (Sum.inr j)) = (1 : Matrix _ _ ℚ) i j
      rw [hcL,hcR,hS.eq]
      change f (s (l.dualBasis j)) (l i) = _
      rw [hsr,Module.Basis.dualBasis_apply_self,Matrix.one_apply]
    · change B (c (Sum.inr i)) (c (Sum.inl j)) = (1 : Matrix _ _ ℚ) i j
      rw [hcR,hcL]
      change f (s (l.dualBasis i)) (l j) = _
      rw [hsr,Module.Basis.dualBasis_apply_self,Matrix.one_apply]
      by_cases hij : i = j
      · simp [hij]
      · simp [hij,Ne.symm hij]
    · change B (c (Sum.inr i)) (c (Sum.inr j)) = D i j
      rw [hcR,hcR]
  have hbc := Witt.ofData_isometry _ _ (hermitianDataOfBilinForm_isometry B B b c hB hB hS hS (LinearEquiv.refl ℚ V) (by intro x y; rfl))
  rw [hbc, Witt.ofData_isometry _ _ (metabolicBlockIsometry _ D rfl hg hD), Witt.ofData_hyperbolic]

end Form

end Novikov
