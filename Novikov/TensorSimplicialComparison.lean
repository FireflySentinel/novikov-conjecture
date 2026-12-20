module

public import Novikov.TensorComplexHomotopy
public import Novikov.SimplicialPureCross

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex TensorProduct
open scoped Classical Simplicial TensorProduct

namespace Novikov

universe u

variable (S T : SSet.{u})

def tensorSimplicialTotalEquiv (n : ℕ) : tensorComplexTotal (freeSimplicialComplex S) (freeSimplicialComplex T) n ≃ₗ[ℚ] tensorTotal S T n where
  toFun z p q h := tensorPairTensorEquiv S T p q (z p q h)
  invFun z p q h := (tensorPairTensorEquiv S T p q).symm (z p q h)
  left_inv z := by funext p q h; exact (tensorPairTensorEquiv S T p q).symm_apply_apply _
  right_inv z := by funext p q h; exact (tensorPairTensorEquiv S T p q).apply_symm_apply _
  map_add' a b := by funext p q h; exact map_add _ _ _
  map_smul' r a := by funext p q h; exact map_smul (tensorPairTensorEquiv S T p q) r (a p q h)

set_option backward.isDefEq.respectTransparency false in
lemma tensorPairTensorEquiv_leftBoundary (p q : ℕ) (z : tensorComplexDegree (freeSimplicialComplex S) (freeSimplicialComplex T) (p+1) q) :
    tensorPairTensorEquiv S T p q (tensorComplexLeftBoundary (freeSimplicialComplex S) (freeSimplicialComplex T) p q z) = tensorLeftBoundary S T p q (tensorPairTensorEquiv S T (p+1) q z) := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul x y =>
    change tensorPureChain S T p q ((freeSimplicialComplex S).d (p+1) p x) y = tensorLeftBoundary S T p q (tensorPureChain S T (p+1) q x y)
    rw [freeSimplicialComplex_d]
    exact (tensorPureChain_leftBoundary S T p q x y).symm

set_option backward.isDefEq.respectTransparency false in
lemma tensorPairTensorEquiv_rightBoundary (p q : ℕ) (z : tensorComplexDegree (freeSimplicialComplex S) (freeSimplicialComplex T) p (q+1)) :
    tensorPairTensorEquiv S T p q (tensorComplexRightBoundary (freeSimplicialComplex S) (freeSimplicialComplex T) p q z) = tensorRightBoundary S T p q (tensorPairTensorEquiv S T p (q+1) z) := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul x y =>
    change tensorPureChain S T p q x ((freeSimplicialComplex T).d (q+1) q y) = tensorRightBoundary S T p q (tensorPureChain S T p (q+1) x y)
    rw [freeSimplicialComplex_d]
    exact (tensorPureChain_rightBoundary S T p q x y).symm

set_option backward.isDefEq.respectTransparency false in
lemma tensorSimplicialTotalEquiv_boundary (n : ℕ) (z : tensorComplexTotal (freeSimplicialComplex S) (freeSimplicialComplex T) (n+1)) :
    tensorSimplicialTotalEquiv S T n (tensorComplexTotalBoundary (freeSimplicialComplex S) (freeSimplicialComplex T) n z) =
      tensorTotalBoundary S T n (tensorSimplicialTotalEquiv S T (n+1) z) := by
  funext p q h
  change tensorPairTensorEquiv S T p q (tensorComplexLeftBoundary _ _ p q (z (p+1) q ⟨by have := h.down; omega⟩) +
    (-1 : ℚ)^p • tensorComplexRightBoundary _ _ p q (z p (q+1) ⟨by have := h.down; omega⟩)) = _
  rw [map_add,map_smul,tensorPairTensorEquiv_leftBoundary,tensorPairTensorEquiv_rightBoundary]
  rfl

set_option backward.isDefEq.respectTransparency false in
def tensorSimplicialComparison : tensorComplex (freeSimplicialComplex S) (freeSimplicialComplex T) ≅ tensorTotalComplex S T :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (tensorSimplicialTotalEquiv S T n).toModuleIso) (by
    intro i j h
    have hi : i=j+1 := h.symm
    subst i
    rw [tensorComplex_d,tensorTotalComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact fun z => (tensorSimplicialTotalEquiv_boundary S T j z).symm)

end Novikov
