module

public import Novikov.TensorComplexFunctor

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex TensorProduct
open scoped Classical TensorProduct

namespace Novikov

universe u

variable (C D : ChainComplex (ModuleCat.{u} ℚ) ℕ)

def tensorLeftStep (p q : ℕ) : tensorComplexDegree C D p q →ₗ[ℚ] tensorComplexDegree C D (p+1) q :=
  TensorProduct.map (chainSplitHomotopy C p) LinearMap.id

def tensorRightStep (p q : ℕ) : tensorComplexDegree C D p q →ₗ[ℚ] tensorComplexDegree C D p (q+1) :=
  TensorProduct.map LinearMap.id (chainSplitHomotopy D q)

lemma tensorLeftStep_boundary_zero (q : ℕ) (z : tensorComplexDegree C D 0 q) :
    tensorComplexLeftBoundary C D 0 q (tensorLeftStep C D 0 q z) = z - tensorComplexDegreeMap (chainProjectionEnd C) (𝟙 D) 0 q z := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]; abel
  | tmul x y =>
    change (C.d 1 0 (chainSplitHomotopy C 0 x)) ⊗ₜ[ℚ] y = x ⊗ₜ[ℚ] y - chainSplitInclusion C 0 (chainSplitProjection C 0 x) ⊗ₜ[ℚ] y
    rw [chainSplitHomotopy_contract_zero,sub_tmul]

lemma tensorLeftStep_boundary_succ (p q : ℕ) (z : tensorComplexDegree C D (p+1) q) :
    tensorComplexLeftBoundary C D (p+1) q (tensorLeftStep C D (p+1) q z) + tensorLeftStep C D p q (tensorComplexLeftBoundary C D p q z) =
      z - tensorComplexDegreeMap (chainProjectionEnd C) (𝟙 D) (p+1) q z := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add]; rw [add_add_add_comm,ha,hb]; abel
  | tmul x y =>
    change (C.d (p+2) (p+1) (chainSplitHomotopy C (p+1) x)) ⊗ₜ[ℚ] y + chainSplitHomotopy C p (C.d (p+1) p x) ⊗ₜ[ℚ] y =
      x ⊗ₜ[ℚ] y - chainSplitInclusion C (p+1) (chainSplitProjection C (p+1) x) ⊗ₜ[ℚ] y
    rw [←add_tmul,chainSplitHomotopy_contract_succ,sub_tmul]

lemma tensorRightStep_boundary_zero (p : ℕ) (z : tensorComplexDegree C D p 0) :
    tensorComplexRightBoundary C D p 0 (tensorRightStep C D p 0 z) = z - tensorComplexDegreeMap (𝟙 C) (chainProjectionEnd D) p 0 z := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]; abel
  | tmul x y =>
    change x ⊗ₜ[ℚ] (D.d 1 0 (chainSplitHomotopy D 0 y)) = x ⊗ₜ[ℚ] y - x ⊗ₜ[ℚ] chainSplitInclusion D 0 (chainSplitProjection D 0 y)
    rw [chainSplitHomotopy_contract_zero,tmul_sub]

lemma tensorRightStep_boundary_succ (p q : ℕ) (z : tensorComplexDegree C D p (q+1)) :
    tensorComplexRightBoundary C D p (q+1) (tensorRightStep C D p (q+1) z) + tensorRightStep C D p q (tensorComplexRightBoundary C D p q z) =
      z - tensorComplexDegreeMap (𝟙 C) (chainProjectionEnd D) p (q+1) z := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add]; rw [add_add_add_comm,ha,hb]; abel
  | tmul x y =>
    change x ⊗ₜ[ℚ] (D.d (q+2) (q+1) (chainSplitHomotopy D (q+1) y)) + x ⊗ₜ[ℚ] chainSplitHomotopy D q (D.d (q+1) q y) =
      x ⊗ₜ[ℚ] y - x ⊗ₜ[ℚ] chainSplitInclusion D (q+1) (chainSplitProjection D (q+1) y)
    rw [←tmul_add,chainSplitHomotopy_contract_succ,tmul_sub]

lemma tensorLeftStep_comm_rightBoundary (p q : ℕ) (z : tensorComplexDegree C D p (q+1)) :
    tensorComplexRightBoundary C D (p+1) q (tensorLeftStep C D p (q+1) z) = tensorLeftStep C D p q (tensorComplexRightBoundary C D p q z) := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => simp [ha,hb]
  | tmul x y => rfl

lemma tensorRightStep_comm_leftBoundary (p q : ℕ) (z : tensorComplexDegree C D (p+1) q) :
    tensorComplexLeftBoundary C D p (q+1) (tensorRightStep C D (p+1) q z) = tensorRightStep C D p q (tensorComplexLeftBoundary C D p q z) := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => simp [ha,hb]
  | tmul x y => rfl

def tensorLeftHomotopyTotal (n : ℕ) : tensorComplexTotal C D n →ₗ[ℚ] tensorComplexTotal C D (n+1) where
  toFun z p q h := by
    cases p with
    | zero => exact 0
    | succ p => exact tensorLeftStep C D p q (z p q ⟨by have := h.down; omega⟩)
  map_add' a b := by funext p q h; cases p <;> simp [Pi.add_apply]
  map_smul' r a := by funext p q h; cases p <;> simp [Pi.smul_apply]

def tensorRightHomotopyTotal (n : ℕ) : tensorComplexTotal C D n →ₗ[ℚ] tensorComplexTotal C D (n+1) where
  toFun z p q h := by
    cases q with
    | zero => exact 0
    | succ q => exact (-1 : ℚ)^p • tensorRightStep C D p q (z p q ⟨by have := h.down; omega⟩)
  map_add' a b := by funext p q h; cases q <;> simp [Pi.add_apply,smul_add]
  map_smul' r a := by
    funext p q h
    cases q with
    | zero => simp
    | succ q =>
      change (-1 : ℚ)^p • tensorRightStep C D p q (r • a p q ⟨by have := h.down; omega⟩) = r • ((-1 : ℚ)^p • tensorRightStep C D p q (a p q ⟨by have := h.down; omega⟩))
      rw [map_smul,smul_comm ((-1 : ℚ)^p) r]

lemma tensorLeftHomotopyTotal_zero (n q : ℕ) (z : tensorComplexTotal C D n) (h : PLift (0+q=n+1)) : tensorLeftHomotopyTotal C D n z 0 q h = 0 := rfl
lemma tensorLeftHomotopyTotal_succ (n p q : ℕ) (z : tensorComplexTotal C D n) (h : PLift (p+1+q=n+1)) :
    tensorLeftHomotopyTotal C D n z (p+1) q h = tensorLeftStep C D p q (z p q ⟨by have := h.down; omega⟩) := rfl
lemma tensorRightHomotopyTotal_zero (n p : ℕ) (z : tensorComplexTotal C D n) (h : PLift (p+0=n+1)) : tensorRightHomotopyTotal C D n z p 0 h = 0 := rfl
lemma tensorRightHomotopyTotal_succ (n p q : ℕ) (z : tensorComplexTotal C D n) (h : PLift (p+(q+1)=n+1)) :
    tensorRightHomotopyTotal C D n z p (q+1) h = (-1 : ℚ)^p • tensorRightStep C D p q (z p q ⟨by have := h.down; omega⟩) := rfl

lemma tensorLeftHomotopyTotal_boundary_zero (z : tensorComplexTotal C D 0) :
    tensorComplexTotalBoundary C D 0 (tensorLeftHomotopyTotal C D 0 z) = z - tensorComplexTotalMap (chainProjectionEnd C) (𝟙 D) 0 z := by
  funext p q h
  have hp : p=0 := by have := h.down; omega
  have hq : q=0 := by have := h.down; omega
  subst p q
  change tensorComplexLeftBoundary C D 0 0 (tensorLeftStep C D 0 0 (z 0 0 ⟨rfl⟩)) + (-1 : ℚ)^0 • tensorComplexRightBoundary C D 0 0 0 = _
  rw [map_zero,smul_zero,add_zero]
  exact tensorLeftStep_boundary_zero C D 0 _

lemma tensorLeftHomotopyTotal_boundary_succ (n : ℕ) (z : tensorComplexTotal C D (n+1)) :
    tensorComplexTotalBoundary C D (n+1) (tensorLeftHomotopyTotal C D (n+1) z) + tensorLeftHomotopyTotal C D n (tensorComplexTotalBoundary C D n z) =
      z - tensorComplexTotalMap (chainProjectionEnd C) (𝟙 D) (n+1) z := by
  funext p q h
  cases p with
  | zero =>
    change tensorComplexLeftBoundary C D 0 q (tensorLeftStep C D 0 q (z 0 q h)) + (-1 : ℚ)^0 • tensorComplexRightBoundary C D 0 q 0 + 0 = _
    rw [map_zero,smul_zero,add_zero,add_zero]
    exact tensorLeftStep_boundary_zero C D q _
  | succ p =>
    change tensorComplexLeftBoundary C D (p+1) q (tensorLeftStep C D (p+1) q (z (p+1) q h)) +
      (-1 : ℚ)^(p+1) • tensorComplexRightBoundary C D (p+1) q (tensorLeftStep C D p (q+1) (z p (q+1) ⟨by have := h.down; omega⟩)) +
        tensorLeftStep C D p q (tensorComplexLeftBoundary C D p q (z (p+1) q h) + (-1 : ℚ)^p • tensorComplexRightBoundary C D p q (z p (q+1) ⟨by have := h.down; omega⟩)) = _
    rw [map_add,map_smul,tensorLeftStep_comm_rightBoundary,pow_succ,mul_neg_one,neg_smul]
    calc
      _ = tensorComplexLeftBoundary C D (p+1) q (tensorLeftStep C D (p+1) q (z (p+1) q h)) + tensorLeftStep C D p q (tensorComplexLeftBoundary C D p q (z (p+1) q h)) := by abel
      _ = _ := tensorLeftStep_boundary_succ C D p q _

lemma tensorRightHomotopyTotal_boundary_zero (z : tensorComplexTotal C D 0) :
    tensorComplexTotalBoundary C D 0 (tensorRightHomotopyTotal C D 0 z) = z - tensorComplexTotalMap (𝟙 C) (chainProjectionEnd D) 0 z := by
  funext p q h
  have hp : p=0 := by have := h.down; omega
  have hq : q=0 := by have := h.down; omega
  subst p q
  change tensorComplexLeftBoundary C D 0 0 0 + (-1 : ℚ)^0 • tensorComplexRightBoundary C D 0 0 ((-1 : ℚ)^0 • tensorRightStep C D 0 0 (z 0 0 ⟨rfl⟩)) = _
  rw [map_zero,pow_zero,one_smul,one_smul,zero_add]
  exact tensorRightStep_boundary_zero C D 0 _

lemma tensorRightHomotopyTotal_boundary_succ (n : ℕ) (z : tensorComplexTotal C D (n+1)) :
    tensorComplexTotalBoundary C D (n+1) (tensorRightHomotopyTotal C D (n+1) z) + tensorRightHomotopyTotal C D n (tensorComplexTotalBoundary C D n z) =
      z - tensorComplexTotalMap (𝟙 C) (chainProjectionEnd D) (n+1) z := by
  funext p q h
  cases q with
  | zero =>
    change tensorComplexLeftBoundary C D p 0 0 + (-1 : ℚ)^p • tensorComplexRightBoundary C D p 0 ((-1 : ℚ)^p • tensorRightStep C D p 0 (z p 0 h)) + 0 = _
    rw [map_zero,map_smul,smul_smul,←mul_pow]
    norm_num
    exact tensorRightStep_boundary_zero C D p _
  | succ q =>
    change tensorComplexLeftBoundary C D p (q+1) ((-1 : ℚ)^(p+1) • tensorRightStep C D (p+1) q (z (p+1) q ⟨by have := h.down; omega⟩)) +
      (-1 : ℚ)^p • tensorComplexRightBoundary C D p (q+1) ((-1 : ℚ)^p • tensorRightStep C D p (q+1) (z p (q+1) h)) +
      (-1 : ℚ)^p • tensorRightStep C D p q (tensorComplexLeftBoundary C D p q (z (p+1) q ⟨by have := h.down; omega⟩) + (-1 : ℚ)^p • tensorComplexRightBoundary C D p q (z p (q+1) h)) = _
    rw [map_smul,map_smul,map_add,map_smul,smul_add,tensorRightStep_comm_leftBoundary,pow_succ,mul_neg_one,neg_smul,smul_smul,smul_smul,←mul_pow]
    norm_num
    calc
      _ = tensorComplexRightBoundary C D p (q+1) (tensorRightStep C D p (q+1) (z p (q+1) h)) + tensorRightStep C D p q (tensorComplexRightBoundary C D p q (z p (q+1) h)) := by abel
      _ = _ := tensorRightStep_boundary_succ C D p q _

set_option backward.isDefEq.respectTransparency false in
def tensorLeftProjectionHomotopy : Homotopy (𝟙 (tensorComplex C D)) (tensorComplexMap (chainProjectionEnd C) (𝟙 D)) :=
  chainHomotopyFromSuccessors _ _ (fun n => ModuleCat.ofHom (tensorLeftHomotopyTotal C D n)) (by
    intro x
    rw [tensorComplex_d]
    exact tensorLeftHomotopyTotal_boundary_zero C D x) (by
    intro n x
    rw [tensorComplex_d,tensorComplex_d]
    exact tensorLeftHomotopyTotal_boundary_succ C D n x)

set_option backward.isDefEq.respectTransparency false in
def tensorRightProjectionHomotopy : Homotopy (𝟙 (tensorComplex C D)) (tensorComplexMap (𝟙 C) (chainProjectionEnd D)) :=
  chainHomotopyFromSuccessors _ _ (fun n => ModuleCat.ofHom (tensorRightHomotopyTotal C D n)) (by
    intro x
    rw [tensorComplex_d]
    exact tensorRightHomotopyTotal_boundary_zero C D x) (by
    intro n x
    rw [tensorComplex_d,tensorComplex_d]
    exact tensorRightHomotopyTotal_boundary_succ C D n x)

end Novikov
