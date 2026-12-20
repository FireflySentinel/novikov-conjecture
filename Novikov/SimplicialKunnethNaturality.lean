module

public import Novikov.SimplicialCohomologyKunneth

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex TensorProduct
open scoped Classical Simplicial TensorProduct

namespace Novikov

universe u

variable {S T S' T' : SSet.{u}}

lemma tensorPureChain_map (f : S ⟶ S') (g : T ⟶ T') (p q : ℕ)
    (a : freeSimplicialChain S p) (b : freeSimplicialChain T q) :
    tensorPairMap f g p q (tensorPureChain S T p q a b) =
      tensorPureChain S' T' p q (freeSimplicialMap f p a) (freeSimplicialMap g q b) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [tensorPureChain]
  | add a c ha hc => simp only [tensorPureChain,add_tmul,map_add] at *; rw [ha,hc]
  | single x r =>
    induction b using Finsupp.induction_linear with
    | zero => simp [tensorPureChain]
    | add b c hb hc => simp only [tensorPureChain,tmul_add,map_add] at *; rw [hb,hc]
    | single y s => rw [tensorPureChain_single,tensorPairMap_single,freeSimplicialMap_single,freeSimplicialMap_single,tensorPureChain_single]

abbrev simplicialCycles (S : SSet.{u}) (p : ℕ) := LinearMap.ker (chainDegreeShortComplex (freeSimplicialComplex S) p).g.hom

def simplicialCycleMap (f : S ⟶ S') (p : ℕ) : simplicialCycles S p →ₗ[ℚ] simplicialCycles S' p :=
  shortComplexCycleMap ((shortComplexFunctor' _ _ (p+1) p (p-1)).map (freeSimplicialComplexMap f))

def simplicialPureCrossClass (n p q : ℕ) (h : p+q=n) (a : simplicialCycles S p) (b : simplicialCycles T q) :
    (freeSimplicialComplex (simplicialProduct S T)).homology n :=
  chainClass (freeSimplicialComplex (simplicialProduct S T)) n (simplicialCrossCycle S T n
    ⟨tensorTotalInsert S T p q n h (tensorPureChain S T p q a.1 b.1),tensorPureCycle_closed a.1 b.1 a.2 b.2 n h⟩)

lemma simplicialKunneth_pure (n p q : ℕ) (h : p+q=n) (a : simplicialCycles S p) (b : simplicialCycles T q) :
    simplicialKunnethEquiv S T n (simplicialPureCrossClass n p q h a b) =
      gradedBidegreeInsert (fun i j => ((freeSimplicialComplex S).homology i) ⊗[ℚ] ((freeSimplicialComplex T).homology j)) n p q h
        (chainClass (freeSimplicialComplex S) p a ⊗ₜ[ℚ] chainClass (freeSimplicialComplex T) q b) :=
  simplicialKunnethEquiv_pureClass_insert S T n p q h a b

set_option backward.isDefEq.respectTransparency false in
theorem simplicialPureCrossClass_natural (f : S ⟶ S') (g : T ⟶ T') (n p q : ℕ) (h : p+q=n)
    (a : simplicialCycles S p) (b : simplicialCycles T q) :
    HomologicalComplex.homologyMap (freeSimplicialComplexMap (simplicialProductMap f g)) n (simplicialPureCrossClass n p q h a b) =
      simplicialPureCrossClass n p q h (simplicialCycleMap f p a) (simplicialCycleMap g q b) := by
  unfold simplicialPureCrossClass
  rw [chainClass_natural]
  congr 1
  apply Subtype.ext
  change freeSimplicialMap (simplicialProductMap f g) n
    (simplicialCrossProduct S T n (tensorTotalInsert S T p q n h (tensorPureChain S T p q a.1 b.1))) =
    simplicialCrossProduct S' T' n (tensorTotalInsert S' T' p q n h (tensorPureChain S' T' p q (freeSimplicialMap f p a.1) (freeSimplicialMap g q b.1)))
  rw [simplicialCrossProduct_natural,tensorTotalInsert_natural,tensorPureChain_map]

def simplicialHomologyTensorTotalMap (f : S ⟶ S') (g : T ⟶ T') (n : ℕ) :
    simplicialHomologyTensorTotal S T n →ₗ[ℚ] simplicialHomologyTensorTotal S' T' n where
  toFun z p q h := TensorProduct.map (HomologicalComplex.homologyMap (freeSimplicialComplexMap f) p).hom
    (HomologicalComplex.homologyMap (freeSimplicialComplexMap g) q).hom (z p q h)
  map_add' a b := by
    funext p q h
    exact map_add (TensorProduct.map (HomologicalComplex.homologyMap (freeSimplicialComplexMap f) p).hom (HomologicalComplex.homologyMap (freeSimplicialComplexMap g) q).hom) (a p q h) (b p q h)
  map_smul' r a := by
    funext p q h
    exact map_smul (TensorProduct.map (HomologicalComplex.homologyMap (freeSimplicialComplexMap f) p).hom (HomologicalComplex.homologyMap (freeSimplicialComplexMap g) q).hom) r (a p q h)

lemma simplicialHomologyTensorTotalMap_insert (f : S ⟶ S') (g : T ⟶ T') (n p q : ℕ) (h : p+q=n)
    (x : ((freeSimplicialComplex S).homology p) ⊗[ℚ] ((freeSimplicialComplex T).homology q)) :
    simplicialHomologyTensorTotalMap f g n (gradedBidegreeInsert (fun i j => ((freeSimplicialComplex S).homology i) ⊗[ℚ] ((freeSimplicialComplex T).homology j)) n p q h x) =
      gradedBidegreeInsert (fun i j => ((freeSimplicialComplex S').homology i) ⊗[ℚ] ((freeSimplicialComplex T').homology j)) n p q h
        (TensorProduct.map (HomologicalComplex.homologyMap (freeSimplicialComplexMap f) p).hom
          (HomologicalComplex.homologyMap (freeSimplicialComplexMap g) q).hom x) := by
  funext i j h'
  by_cases hp : p=i
  · have hq : q=j := by have := h'.down; omega
    subst i j
    change TensorProduct.map (HomologicalComplex.homologyMap (freeSimplicialComplexMap f) p).hom (HomologicalComplex.homologyMap (freeSimplicialComplexMap g) q).hom (gradedBidegreeInsert (fun i j => ((freeSimplicialComplex S).homology i) ⊗[ℚ] ((freeSimplicialComplex T).homology j)) n p q h x p q ⟨h⟩) = _
    rw [gradedBidegreeInsert_same,gradedBidegreeInsert_same]
  · change TensorProduct.map (HomologicalComplex.homologyMap (freeSimplicialComplexMap f) i).hom (HomologicalComplex.homologyMap (freeSimplicialComplexMap g) j).hom (gradedBidegreeInsert (fun i j => ((freeSimplicialComplex S).homology i) ⊗[ℚ] ((freeSimplicialComplex T).homology j)) n p q h x i j ⟨h'.down⟩) = _
    rw [gradedBidegreeInsert_off _ _ _ _ _ _ _ h'.down hp,gradedBidegreeInsert_off _ _ _ _ _ _ _ h'.down hp,map_zero]

lemma gradedBidegreeTotal_sum (A : ℕ → ℕ → Type u) [∀ p q, AddCommGroup (A p q)] [∀ p q, Module ℚ (A p q)]
    (n : ℕ) (x : gradedBidegreeTotal A n) :
    (∑ i : Fin (n+1), gradedBidegreeInsert A n i.val (n-i.val) (by omega) (x i.val (n-i.val) ⟨by omega⟩)) = x := by
  apply (gradedBidegreeFiniteEquiv A n).injective
  rw [map_sum]
  change (∑ i : Fin (n+1), (gradedBidegreeFiniteEquiv A n) (gradedBidegreeInsert A n i.val (n-i.val) (by omega) (x i.val (n-i.val) ⟨by omega⟩))) = _
  unfold gradedBidegreeInsert
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply,LinearMap.coe_single]
  exact LinearMap.sum_single_apply _ ((gradedBidegreeFiniteEquiv A n) x)

set_option backward.isDefEq.respectTransparency false in
theorem simplicialPureCrossClass_induction (n : ℕ)
    (P : (freeSimplicialComplex (simplicialProduct S T)).homology n → Prop)
    (h0 : P 0) (ha : ∀ a b, P a → P b → P (a+b))
    (hp : ∀ p q h (a : simplicialCycles S p) (b : simplicialCycles T q), P (simplicialPureCrossClass n p q h a b))
    (z : (freeSimplicialComplex (simplicialProduct S T)).homology n) : P z := by
  let E := simplicialKunnethEquiv S T n
  let F := fun i j => ((freeSimplicialComplex S).homology i) ⊗[ℚ] ((freeSimplicialComplex T).homology j)
  have hterm (p q : ℕ) (h : p+q=n) (x : F p q) : P (E.symm (gradedBidegreeInsert F n p q h x)) := by
    induction x using TensorProduct.inductionOn with
    | tmul x y =>
      obtain ⟨a,ha'⟩ := chainClass_surjective (freeSimplicialComplex S) p x
      obtain ⟨b,hb'⟩ := chainClass_surjective (freeSimplicialComplex T) q y
      rw [←ha',←hb']
      have he := simplicialKunneth_pure n p q h a b
      change E _ = gradedBidegreeInsert F n p q h _ at he
      rw [←he,LinearEquiv.symm_apply_apply]
      exact hp _ _ _ a b
    | add x y hx hy =>
      rw [map_add,map_add]
      exact ha _ _ hx hy
  let x := E z
  let v : Fin (n+1) → (freeSimplicialComplex (simplicialProduct S T)).homology n := fun i =>
    E.symm (gradedBidegreeInsert F n i.val (n-i.val) (by omega) (x i.val (n-i.val) ⟨by omega⟩))
  have hv (s : Finset (Fin (n+1))) : P (∑ i ∈ s,v i) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact h0
    | insert i s hi ih => rw [Finset.sum_insert hi]; exact ha _ _ (hterm _ _ _ _) ih
  have hs := gradedBidegreeTotal_sum F n x
  have he : (∑ i, v i) = z := by
    change (∑ i, E.symm _) = _
    rw [←map_sum,hs]
    exact E.symm_apply_apply z
  exact he ▸ hv Finset.univ

set_option backward.isDefEq.respectTransparency false in
theorem simplicialKunnethEquiv_natural (f : S ⟶ S') (g : T ⟶ T') (n : ℕ)
    (z : (freeSimplicialComplex (simplicialProduct S T)).homology n) :
    simplicialKunnethEquiv S' T' n (HomologicalComplex.homologyMap (freeSimplicialComplexMap (simplicialProductMap f g)) n z) =
      simplicialHomologyTensorTotalMap f g n (simplicialKunnethEquiv S T n z) := by
  apply simplicialPureCrossClass_induction n (fun z =>
    simplicialKunnethEquiv S' T' n (HomologicalComplex.homologyMap (freeSimplicialComplexMap (simplicialProductMap f g)) n z) =
      simplicialHomologyTensorTotalMap f g n (simplicialKunnethEquiv S T n z))
  · change simplicialKunnethEquiv S' T' n ((HomologicalComplex.homologyMap (freeSimplicialComplexMap (simplicialProductMap f g)) n).hom 0) = _
    simp
  · intro a b ha hb
    change simplicialKunnethEquiv S' T' n ((HomologicalComplex.homologyMap (freeSimplicialComplexMap (simplicialProductMap f g)) n).hom (a+b)) = _
    rw [map_add,map_add,map_add,map_add]
    exact congrArg₂ (·+·) ha hb
  · intro p q h a b
    rw [simplicialPureCrossClass_natural,simplicialKunneth_pure,simplicialKunneth_pure,simplicialHomologyTensorTotalMap_insert,TensorProduct.map_tmul]
    unfold simplicialCycleMap
    rw [←chainClass_natural,←chainClass_natural]

end Novikov
