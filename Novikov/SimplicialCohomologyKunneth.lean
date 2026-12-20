module

public import Novikov.SimplicialKunneth
public import Mathlib.LinearAlgebra.Contraction

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex TensorProduct
open scoped Classical Simplicial TensorProduct

namespace Novikov

universe u

variable (A : ℕ → ℕ → Type u) [∀ p q, AddCommGroup (A p q)] [∀ p q, Module ℚ (A p q)]

abbrev gradedBidegreeTotal (n : ℕ) := ∀ p q : ℕ, PLift (p+q=n) → A p q

def gradedBidegreeFiniteEquiv (n : ℕ) :
    gradedBidegreeTotal A n ≃ₗ[ℚ] (∀ i : Fin (n+1), A i.val (n-i.val)) where
  toFun a i := a i.val (n-i.val) ⟨by omega⟩
  invFun a p q h :=
    let i : Fin (n+1) := ⟨p,by have := h.down; omega⟩
    cast (congrArg (A p) (show n-p=q from by have := h.down; omega)) (a i)
  left_inv a := by
    funext p q h
    have hq : q=n-p := by have := h.down; omega
    subst q
    rfl
  right_inv a := by
    funext i
    rfl
  map_add' a b := rfl
  map_smul' r a := rfl

def gradedBidegreeInsert (n p q : ℕ) (h : p+q=n) : A p q →ₗ[ℚ] gradedBidegreeTotal A n := by
  have hq : q=n-p := by omega
  subst q
  exact (gradedBidegreeFiniteEquiv A n).symm.toLinearMap.comp
    (LinearMap.single ℚ (fun i : Fin (n+1) => A i.val (n-i.val)) ⟨p,by omega⟩)

lemma gradedBidegreeInsert_same (n p q : ℕ) (h : p+q=n) (a : A p q) :
    gradedBidegreeInsert A n p q h a p q ⟨h⟩ = a := by
  have hq : q=n-p := by omega
  subst q
  simp [gradedBidegreeInsert,gradedBidegreeFiniteEquiv]

lemma gradedBidegreeInsert_off (n p q i j : ℕ) (h : p+q=n) (h' : i+j=n) (hp : p≠i) (a : A p q) :
    gradedBidegreeInsert A n p q h a i j ⟨h'⟩ = 0 := by
  have hq : q=n-p := by omega
  have hj : j=n-i := by omega
  subst q j
  have hi : (⟨i,by omega⟩ : Fin (n+1)) ≠ ⟨p,by omega⟩ := by
    intro e
    exact hp (congrArg Fin.val e).symm
  simp [gradedBidegreeInsert,gradedBidegreeFiniteEquiv,Pi.single_eq_of_ne hi]

def gradedBidegreeDualEquiv (n : ℕ) :
    gradedBidegreeTotal (fun p q => Module.Dual ℚ (A p q)) n ≃ₗ[ℚ] Module.Dual ℚ (gradedBidegreeTotal A n) :=
  (gradedBidegreeFiniteEquiv (fun p q => Module.Dual ℚ (A p q)) n).trans
    ((LinearMap.lsum ℚ (fun i : Fin (n+1) => A i.val (n-i.val)) ℚ).trans
      (gradedBidegreeFiniteEquiv A n).dualMap)

lemma gradedBidegreeDualEquiv_insert (n p q : ℕ) (h : p+q=n)
    (a : gradedBidegreeTotal (fun p q => Module.Dual ℚ (A p q)) n) (x : A p q) :
    gradedBidegreeDualEquiv A n a (gradedBidegreeInsert A n p q h x) = a p q ⟨h⟩ x := by
  have hq : q=n-p := by omega
  subst q
  unfold gradedBidegreeDualEquiv gradedBidegreeInsert
  simp only [LinearEquiv.trans_apply,LinearEquiv.dualMap_apply,
    LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply,LinearMap.coe_single]
  rw [LinearMap.lsum_piSingle]
  rfl

variable (S T : SSet.{u})

abbrev simplicialFreeCohomology (S : SSet.{u}) (p : ℕ) := Module.Dual ℚ ((freeSimplicialComplex S).homology p)

abbrev simplicialCohomologyTensorTotal (n : ℕ) := gradedBidegreeTotal
  (fun p q => simplicialFreeCohomology S p ⊗[ℚ] simplicialFreeCohomology T q) n

def simplicialCohomologyKunnethEquiv [∀ p, FiniteDimensional ℚ ((freeSimplicialComplex S).homology p)]
    [∀ q, FiniteDimensional ℚ ((freeSimplicialComplex T).homology q)] (n : ℕ) :
    simplicialCohomologyTensorTotal S T n ≃ₗ[ℚ] simplicialFreeCohomology (simplicialProduct S T) n :=
  (LinearEquiv.piCongrRight (fun p => LinearEquiv.piCongrRight (fun q => LinearEquiv.piCongrRight
    (fun _ : PLift (p+q=n) => TensorProduct.dualDistribEquiv ℚ ((freeSimplicialComplex S).homology p)
      ((freeSimplicialComplex T).homology q))))).trans
    ((gradedBidegreeDualEquiv (fun p q => ((freeSimplicialComplex S).homology p) ⊗[ℚ] ((freeSimplicialComplex T).homology q)) n).trans
      (simplicialKunnethEquiv S T n).dualMap)

set_option backward.isDefEq.respectTransparency false in
lemma simplicialKunnethEquiv_pureClass_insert (n p q : ℕ) (h : p+q=n)
    (a : LinearMap.ker (chainDegreeShortComplex (freeSimplicialComplex S) p).g.hom)
    (b : LinearMap.ker (chainDegreeShortComplex (freeSimplicialComplex T) q).g.hom) :
    let z : LinearMap.ker (chainDegreeShortComplex (tensorTotalComplex S T) n).g.hom := ⟨tensorTotalInsert S T p q n h (tensorPureChain S T p q a.1 b.1),tensorPureCycle_closed a.1 b.1 a.2 b.2 n h⟩
    simplicialKunnethEquiv S T n (chainClass (freeSimplicialComplex (simplicialProduct S T)) n (simplicialCrossCycle S T n z)) =
      gradedBidegreeInsert (fun i j => ((freeSimplicialComplex S).homology i) ⊗[ℚ] ((freeSimplicialComplex T).homology j)) n p q h
        (chainClass (freeSimplicialComplex S) p a ⊗ₜ[ℚ] chainClass (freeSimplicialComplex T) q b) := by
  dsimp only
  funext i j h'
  by_cases hp : p=i
  · have hq : q=j := by have := h'.down; omega
    subst i j
    rw [simplicialKunnethEquiv_pureClass,gradedBidegreeInsert_same]
  · rw [simplicialKunnethEquiv_pureClass_off S T p q n i j h h'.down hp,gradedBidegreeInsert_off _ _ _ _ _ _ _ h'.down hp]

set_option backward.isDefEq.respectTransparency false in
theorem simplicialCohomologyKunnethEquiv_eval_pure [∀ p, FiniteDimensional ℚ ((freeSimplicialComplex S).homology p)]
    [∀ q, FiniteDimensional ℚ ((freeSimplicialComplex T).homology q)] (n p q : ℕ) (h : p+q=n)
    (φ : simplicialCohomologyTensorTotal S T n)
    (a : LinearMap.ker (chainDegreeShortComplex (freeSimplicialComplex S) p).g.hom)
    (b : LinearMap.ker (chainDegreeShortComplex (freeSimplicialComplex T) q).g.hom) :
    let z : LinearMap.ker (chainDegreeShortComplex (tensorTotalComplex S T) n).g.hom := ⟨tensorTotalInsert S T p q n h (tensorPureChain S T p q a.1 b.1),tensorPureCycle_closed a.1 b.1 a.2 b.2 n h⟩
    simplicialCohomologyKunnethEquiv S T n φ
      (chainClass (freeSimplicialComplex (simplicialProduct S T)) n (simplicialCrossCycle S T n z)) =
      TensorProduct.dualDistribEquiv ℚ ((freeSimplicialComplex S).homology p) ((freeSimplicialComplex T).homology q)
        (φ p q ⟨h⟩) (chainClass (freeSimplicialComplex S) p a ⊗ₜ[ℚ] chainClass (freeSimplicialComplex T) q b) := by
  dsimp only
  unfold simplicialCohomologyKunnethEquiv
  simp only [LinearEquiv.trans_apply,LinearEquiv.dualMap_apply]
  rw [simplicialKunnethEquiv_pureClass_insert,gradedBidegreeDualEquiv_insert]
  rfl

end Novikov
