module

public import Novikov.SimplicialKunnethNaturality
public import Novikov.EuclideanLocalHomology

@[expose] public section

noncomputable section

open CategoryTheory Opposite HomologicalComplex TensorProduct
open scoped Classical Simplicial TensorProduct

namespace Novikov

universe u

abbrev topologicalProduct (X Y : TopCat.{u}) := TopCat.of (X × Y)

def topologicalProductFst (X Y : TopCat.{u}) : topologicalProduct X Y ⟶ X :=
  TopCat.ofHom ContinuousMap.fst

def topologicalProductSnd (X Y : TopCat.{u}) : topologicalProduct X Y ⟶ Y :=
  TopCat.ofHom ContinuousMap.snd

set_option backward.isDefEq.respectTransparency false in
def singularProductEquiv (X Y : TopCat.{u}) (n : SimplexCategoryᵒᵖ) :
    (TopCat.toSSet.obj (topologicalProduct X Y)).obj n ≃
      (simplicialProduct (TopCat.toSSet.obj X) (TopCat.toSSet.obj Y)).obj n where
  toFun a := ⟨(TopCat.toSSet.map (topologicalProductFst X Y)).app n a,
    (TopCat.toSSet.map (topologicalProductSnd X Y)).app n a⟩
  invFun a := ULift.up (TopCat.ofHom (a.1.down.hom.prodMk a.2.down.hom))
  left_inv a := by
    apply ULift.ext
    apply ConcreteCategory.hom_ext
    intro t
    rfl
  right_inv a := by
    apply Prod.ext
    · apply ULift.ext
      apply ConcreteCategory.hom_ext
      intro t
      rfl
    · apply ULift.ext
      apply ConcreteCategory.hom_ext
      intro t
      rfl

set_option backward.isDefEq.respectTransparency false in
def singularProductIso (X Y : TopCat.{u}) :
    TopCat.toSSet.obj (topologicalProduct X Y) ≅ simplicialProduct (TopCat.toSSet.obj X) (TopCat.toSSet.obj Y) :=
  NatIso.ofComponents (fun n => (singularProductEquiv X Y n).toIso) (by
    intro i j f
    apply ConcreteCategory.hom_ext
    intro a
    apply Prod.ext
    · exact ConcreteCategory.congr_hom ((TopCat.toSSet.map (topologicalProductFst X Y)).naturality f) a
    · exact ConcreteCategory.congr_hom ((TopCat.toSSet.map (topologicalProductSnd X Y)).naturality f) a)

set_option backward.isDefEq.respectTransparency false in
def freeSingularProductIso (X Y : TopCat.{u}) :
    freeSimplicialComplex (TopCat.toSSet.obj (topologicalProduct X Y)) ≅
      freeSimplicialComplex (simplicialProduct (TopCat.toSSet.obj X) (TopCat.toSSet.obj Y)) where
  hom := freeSimplicialComplexMap (singularProductIso X Y).hom
  inv := freeSimplicialComplexMap (singularProductIso X Y).inv
  hom_inv_id := by
    ext n : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change freeSimplicialMap (singularProductIso X Y).inv n (freeSimplicialMap (singularProductIso X Y).hom n a) = a
    rw [←freeSimplicialMap_comp,Iso.hom_inv_id]
    rw [freeSimplicialMap_eq_mapDomain]
    exact Finsupp.mapDomain_id
  inv_hom_id := by
    ext n : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change freeSimplicialMap (singularProductIso X Y).hom n (freeSimplicialMap (singularProductIso X Y).inv n a) = a
    rw [←freeSimplicialMap_comp,Iso.inv_hom_id]
    rw [freeSimplicialMap_eq_mapDomain]
    exact Finsupp.mapDomain_id

abbrev singularHomologyTensorTotal (X Y : TopCat.{u}) (n : ℕ) :=
  gradedBidegreeTotal (fun p q => rationalHomology X p ⊗[ℚ] rationalHomology Y q) n

def singularKunnethEquiv (X Y : TopCat.{u}) (n : ℕ) :
    rationalHomology (topologicalProduct X Y) n ≃ₗ[ℚ] singularHomologyTensorTotal X Y n :=
  (freeSingularHomologyIso (topologicalProduct X Y) n).symm.toLinearEquiv.trans
    (((homologyFunctor (ModuleCat.{u} ℚ) (ComplexShape.down ℕ) n).mapIso (freeSingularProductIso X Y)).toLinearEquiv.trans
      ((simplicialKunnethEquiv (TopCat.toSSet.obj X) (TopCat.toSSet.obj Y) n).trans
        (LinearEquiv.piCongrRight (fun p => LinearEquiv.piCongrRight (fun q => LinearEquiv.piCongrRight
          (fun _ : PLift (p+q=n) => TensorProduct.congr (freeSingularHomologyIso X p).toLinearEquiv
            (freeSingularHomologyIso Y q).toLinearEquiv))))))

def singularPureCrossClass (X Y : TopCat.{u}) (n p q : ℕ) (h : p+q=n)
    (a : simplicialCycles (TopCat.toSSet.obj X) p) (b : simplicialCycles (TopCat.toSSet.obj Y) q) :
    rationalHomology (topologicalProduct X Y) n :=
  (freeSingularHomologyIso (topologicalProduct X Y) n).hom
    (HomologicalComplex.homologyMap (freeSingularProductIso X Y).inv n (simplicialPureCrossClass n p q h a b))

set_option backward.isDefEq.respectTransparency false in
lemma singularKunnethEquiv_pure (X Y : TopCat.{u}) (n p q : ℕ) (h : p+q=n)
    (a : simplicialCycles (TopCat.toSSet.obj X) p) (b : simplicialCycles (TopCat.toSSet.obj Y) q) :
    singularKunnethEquiv X Y n (singularPureCrossClass X Y n p q h a b) =
      gradedBidegreeInsert (fun i j => rationalHomology X i ⊗[ℚ] rationalHomology Y j) n p q h
        ((freeSingularHomologyIso X p).hom (chainClass _ p a) ⊗ₜ[ℚ] (freeSingularHomologyIso Y q).hom (chainClass _ q b)) := by
  let E := freeSingularProductIso X Y
  let F := (homologyFunctor (ModuleCat.{u} ℚ) (ComplexShape.down ℕ) n).mapIso E
  let M := LinearEquiv.piCongrRight (fun p => LinearEquiv.piCongrRight (fun q => LinearEquiv.piCongrRight
    (fun _ : PLift (p+q=n) => TensorProduct.congr (freeSingularHomologyIso X p).toLinearEquiv (freeSingularHomologyIso Y q).toLinearEquiv)))
  unfold singularKunnethEquiv singularPureCrossClass
  simp only [LinearEquiv.trans_apply]
  change M ((simplicialKunnethEquiv _ _ n)
    (F.toLinearEquiv ((freeSingularHomologyIso (topologicalProduct X Y) n).toLinearEquiv.symm
      ((freeSingularHomologyIso (topologicalProduct X Y) n).toLinearEquiv (F.toLinearEquiv.symm (simplicialPureCrossClass n p q h a b)))))) = _
  rw [LinearEquiv.symm_apply_apply,LinearEquiv.apply_symm_apply,simplicialKunneth_pure]
  funext i j h'
  by_cases hp : p=i
  · have hq : q=j := by have := h'.down; omega
    subst i j
    change TensorProduct.congr (freeSingularHomologyIso X p).toLinearEquiv (freeSingularHomologyIso Y q).toLinearEquiv
      (gradedBidegreeInsert (fun i j => ((freeSimplicialComplex (TopCat.toSSet.obj X)).homology i) ⊗[ℚ] ((freeSimplicialComplex (TopCat.toSSet.obj Y)).homology j)) n p q h (chainClass _ p a ⊗ₜ[ℚ] chainClass _ q b) p q ⟨h⟩) = _
    rw [gradedBidegreeInsert_same,gradedBidegreeInsert_same,TensorProduct.congr_tmul]
    rfl
  · change TensorProduct.congr (freeSingularHomologyIso X i).toLinearEquiv (freeSingularHomologyIso Y j).toLinearEquiv
      (gradedBidegreeInsert (fun i j => ((freeSimplicialComplex (TopCat.toSSet.obj X)).homology i) ⊗[ℚ] ((freeSimplicialComplex (TopCat.toSSet.obj Y)).homology j)) n p q h (chainClass _ p a ⊗ₜ[ℚ] chainClass _ q b) i j ⟨h'.down⟩) = _
    rw [gradedBidegreeInsert_off _ _ _ _ _ _ _ h'.down hp,gradedBidegreeInsert_off _ _ _ _ _ _ _ h'.down hp,map_zero]

set_option backward.isDefEq.respectTransparency false in
theorem singularPureCrossClass_induction (X Y : TopCat.{u}) (n : ℕ)
    (P : rationalHomology (topologicalProduct X Y) n → Prop)
    (h0 : P 0) (ha : ∀ a b, P a → P b → P (a+b))
    (hp : ∀ p q h (a : simplicialCycles (TopCat.toSSet.obj X) p) (b : simplicialCycles (TopCat.toSSet.obj Y) q),
      P (singularPureCrossClass X Y n p q h a b))
    (z : rationalHomology (topologicalProduct X Y) n) : P z := by
  let e := ((homologyFunctor (ModuleCat.{u} ℚ) (ComplexShape.down ℕ) n).mapIso (freeSingularProductIso X Y).symm).toLinearEquiv.trans
    (freeSingularHomologyIso (topologicalProduct X Y) n).toLinearEquiv
  obtain ⟨w,rfl⟩ := e.surjective z
  apply simplicialPureCrossClass_induction n (fun a => P (e a))
  · rw [map_zero]
    exact h0
  · intro a b ha' hb'
    rw [map_add]
    exact ha _ _ ha' hb'
  · exact hp

end Novikov
