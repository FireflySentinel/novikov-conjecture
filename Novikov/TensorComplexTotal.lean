module

public import Novikov.VectorChainSplitting
public import Mathlib.LinearAlgebra.DirectSum.Finsupp

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex TensorProduct
open scoped Classical TensorProduct

namespace Novikov

universe u

variable (C D : ChainComplex (ModuleCat.{u} ℚ) ℕ)

abbrev tensorComplexDegree (p q : ℕ) := (C.X p) ⊗[ℚ] (D.X q)
abbrev tensorComplexTotal (n : ℕ) := ∀ p q : ℕ, PLift (p+q=n) → tensorComplexDegree C D p q

def tensorComplexLeftBoundary (p q : ℕ) : tensorComplexDegree C D (p+1) q →ₗ[ℚ] tensorComplexDegree C D p q := TensorProduct.map (C.d (p+1) p).hom LinearMap.id

def tensorComplexRightBoundary (p q : ℕ) : tensorComplexDegree C D p (q+1) →ₗ[ℚ] tensorComplexDegree C D p q := TensorProduct.map LinearMap.id (D.d (q+1) q).hom

def tensorComplexTotalBoundary (n : ℕ) : tensorComplexTotal C D (n+1) →ₗ[ℚ] tensorComplexTotal C D n where
  toFun z p q h := tensorComplexLeftBoundary C D p q (z (p+1) q ⟨by have := h.down; omega⟩) +
    (-1 : ℚ)^p • tensorComplexRightBoundary C D p q (z p (q+1) ⟨by have := h.down; omega⟩)
  map_add' a b := by funext p q h; simp only [Pi.add_apply,map_add,smul_add]; abel
  map_smul' r a := by
    funext p q h
    change tensorComplexLeftBoundary C D p q (r • a (p+1) q ⟨by have := h.down; omega⟩) +
      (-1 : ℚ)^p • tensorComplexRightBoundary C D p q (r • a p (q+1) ⟨by have := h.down; omega⟩) =
      r • (tensorComplexLeftBoundary C D p q (a (p+1) q ⟨by have := h.down; omega⟩) +
      (-1 : ℚ)^p • tensorComplexRightBoundary C D p q (a p (q+1) ⟨by have := h.down; omega⟩))
    rw [map_smul,map_smul,smul_add,smul_comm ((-1 : ℚ)^p) r]

lemma tensorComplexLeftBoundary_sq_zero (p q : ℕ) (z : tensorComplexDegree C D (p+2) q) :
    tensorComplexLeftBoundary C D p q (tensorComplexLeftBoundary C D (p+1) q z) = 0 := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => simp [ha,hb]
  | tmul x y =>
    change (C.d (p+1) p (C.d (p+2) (p+1) x)) ⊗ₜ[ℚ] y = 0
    rw [←CategoryTheory.comp_apply,HomologicalComplex.d_comp_d]
    simp

lemma tensorComplexRightBoundary_sq_zero (p q : ℕ) (z : tensorComplexDegree C D p (q+2)) :
    tensorComplexRightBoundary C D p q (tensorComplexRightBoundary C D p (q+1) z) = 0 := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => simp [ha,hb]
  | tmul x y =>
    change x ⊗ₜ[ℚ] (D.d (q+1) q (D.d (q+2) (q+1) y)) = 0
    rw [←CategoryTheory.comp_apply,HomologicalComplex.d_comp_d]
    simp

lemma tensorComplexBoundary_comm (p q : ℕ) (z : tensorComplexDegree C D (p+1) (q+1)) :
    tensorComplexLeftBoundary C D p q (tensorComplexRightBoundary C D (p+1) q z) =
      tensorComplexRightBoundary C D p q (tensorComplexLeftBoundary C D p (q+1) z) := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => simp [ha,hb]
  | tmul x y => simp [tensorComplexLeftBoundary,tensorComplexRightBoundary]

lemma tensorComplexTotalBoundary_sq_zero (n : ℕ) (z : tensorComplexTotal C D (n+2)) :
    tensorComplexTotalBoundary C D n (tensorComplexTotalBoundary C D (n+1) z) = 0 := by
  funext p q h
  change tensorComplexLeftBoundary C D p q (tensorComplexLeftBoundary C D (p+1) q (z (p+2) q ⟨by have := h.down; omega⟩) +
      (-1 : ℚ)^(p+1) • tensorComplexRightBoundary C D (p+1) q (z (p+1) (q+1) ⟨by have := h.down; omega⟩)) +
    (-1 : ℚ)^p • tensorComplexRightBoundary C D p q (tensorComplexLeftBoundary C D p (q+1) (z (p+1) (q+1) ⟨by have := h.down; omega⟩) +
      (-1 : ℚ)^p • tensorComplexRightBoundary C D p (q+1) (z p (q+2) ⟨by have := h.down; omega⟩)) = 0
  rw [map_add,map_add,map_smul,map_smul,tensorComplexLeftBoundary_sq_zero,tensorComplexRightBoundary_sq_zero,smul_zero,add_zero,zero_add,
    tensorComplexBoundary_comm,pow_succ,mul_neg_one,neg_smul,neg_add_cancel]

def tensorComplex (C D : ChainComplex (ModuleCat.{u} ℚ) ℕ) : ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of ℚ (tensorComplexTotal C D n)) (fun n => ModuleCat.ofHom (tensorComplexTotalBoundary C D n)) (by
    intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact tensorComplexTotalBoundary_sq_zero C D n)

@[simp] lemma tensorComplex_d (n : ℕ) : (tensorComplex C D).d (n+1) n = ModuleCat.ofHom (tensorComplexTotalBoundary C D n) := by simp [tensorComplex]

end Novikov
