module

public import Novikov.SingularProductKunneth
public import Novikov.SimplicialCohomologyCross
public import Novikov.RelativeBoundaryCap
public import Novikov.CupGradedCommutative

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex TensorProduct
open scoped Classical Simplicial TensorProduct

namespace Novikov

universe u

variable (X Y : TopCat.{u})

abbrev singularCohomologyTensorTotal (n : ℕ) := gradedBidegreeTotal
  (fun p q => rationalCohomology X p ⊗[ℚ] rationalCohomology Y q) n

def singularCohomologyKunnethEquiv [∀ p, FiniteDimensional ℚ (rationalHomology X p)]
    [∀ q, FiniteDimensional ℚ (rationalHomology Y q)] (n : ℕ) :
    singularCohomologyTensorTotal X Y n ≃ₗ[ℚ] rationalCohomology (topologicalProduct X Y) n :=
  (LinearEquiv.piCongrRight (fun p => LinearEquiv.piCongrRight (fun q => LinearEquiv.piCongrRight
    (fun _ : PLift (p+q=n) => TensorProduct.dualDistribEquiv ℚ (rationalHomology X p) (rationalHomology Y q))))).trans
    ((gradedBidegreeDualEquiv (fun p q => rationalHomology X p ⊗[ℚ] rationalHomology Y q) n).trans
      (singularKunnethEquiv X Y n).dualMap)

def rationalCrossProduct (p q : ℕ) (a : rationalCohomology X p) (b : rationalCohomology Y q) :
    rationalCohomology (topologicalProduct X Y) (p+q) :=
  rationalCupProduct (topologicalProduct X Y) p q (p+q) rfl
    (rationalCohomologyMap (topologicalProductFst X Y) p a)
    (rationalCohomologyMap (topologicalProductSnd X Y) q b)

lemma simplicialFreeEval_of_values (S : SSet.{u}) (n : ℕ) (φ : Module.Dual ℚ ((S.chainComplex rationalCoefficient.{u}).X n))
    (a : freeSimplicialChain S n) :
    simplicialFreeEval (simplicialCochainValues S n φ) a = φ (freeToSimpChain S n a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | single x r =>
    rw [simplicialFreeEval_single,freeToSimpChain_single]
    unfold simplicialCochainValues
    have hr : ULift.up r = r • (ULift.up 1 : ULift.{u} ℚ) := by ext; simp
    rw [hr,map_smul,map_smul]
    rfl

lemma simplicialFreeEval_precompose {S T : SSet.{u}} (f : S ⟶ T) (n : ℕ) (φ : simplicialCochains T n)
    (a : freeSimplicialChain S n) :
    simplicialFreeEval (fun x => φ (f.app _ x)) a = simplicialFreeEval φ (freeSimplicialMap f n a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single x r => rw [simplicialFreeEval_single,freeSimplicialMap_single,simplicialFreeEval_single]

set_option backward.isDefEq.respectTransparency false in
lemma simplicialFreeCohomologyClass_of_rationalCocycle (n : ℕ) (φ : rationalCocycle X n) :
    simplicialFreeCohomologyClass (simplicialCochainValues (TopCat.toSSet.obj X) n φ.1) =
      (freeSingularHomologyIso X n).toLinearEquiv.dualMap (rationalCohomologyClass X n φ) := by
  apply LinearMap.ext
  intro z
  obtain ⟨z,rfl⟩ := chainClass_surjective (freeSimplicialComplex (TopCat.toSSet.obj X)) n z
  rw [simplicialFreeCohomologyClass_eval _ (rationalCocycle_values_closed X n φ),simplicialFreeEval_of_values,LinearEquiv.dualMap_apply]
  exact (rationalCohomologyClass_eval_freeClass X n φ z).symm

set_option backward.isDefEq.respectTransparency false in
lemma rationalCrossProduct_values (p q : ℕ) (φ : rationalCocycle X p) (ψ : rationalCocycle Y q) :
    simplicialCochainValues (TopCat.toSSet.obj (topologicalProduct X Y)) (p+q)
      (rationalCupCocyclesAt (topologicalProduct X Y) p q (p+q) rfl
        (rationalCocyclePullback (topologicalProductFst X Y) p φ)
        (rationalCocyclePullback (topologicalProductSnd X Y) q ψ)).1 =
      fun x => simplicialCrossCochain (simplicialCochainValues (TopCat.toSSet.obj X) p φ.1)
        (simplicialCochainValues (TopCat.toSSet.obj Y) q ψ.1)
          ((singularProductIso X Y).hom.app _ x) := by
  unfold rationalCupCocyclesAt rationalCupCochainsAt
  simp only [simplicialCochainValues_ofValues]
  funext x
  change simplicialCochainValues _ _ ((rationalCochainPullback (topologicalProductFst X Y)).f p φ.1) _ *
    simplicialCochainValues _ _ ((rationalCochainPullback (topologicalProductSnd X Y)).f q ψ.1) _ = _
  rw [simplicialCochainValues_pullback,simplicialCochainValues_pullback]
  unfold simplicialCrossCochain
  change simplicialCochainValues (TopCat.toSSet.obj X) p φ.1 ((TopCat.toSSet.map (topologicalProductFst X Y)).app _ (simplexRestriction _ 0 p (p+q) (by omega) x)) *
    simplicialCochainValues (TopCat.toSSet.obj Y) q ψ.1 ((TopCat.toSSet.map (topologicalProductSnd X Y)).app _ (simplexRestriction _ p q (p+q) (by omega) x)) = _
  rw [simplexRestriction_map,simplexRestriction_map]
  rfl

set_option backward.isDefEq.respectTransparency false in
lemma rationalCrossProduct_eval_crossClass (p q i j : ℕ) (h : i+j=p+q)
    (φ : rationalCocycle X p) (ψ : rationalCocycle Y q)
    (a : simplicialCycles (TopCat.toSSet.obj X) i) (b : simplicialCycles (TopCat.toSSet.obj Y) j) :
    rationalCrossProduct X Y p q (rationalCohomologyClass X p φ) (rationalCohomologyClass Y q ψ)
      (singularPureCrossClass X Y (p+q) i j h a b) =
      simplicialFreeCohomologyClass
        (simplicialCrossCochain (simplicialCochainValues (TopCat.toSSet.obj X) p φ.1)
          (simplicialCochainValues (TopCat.toSSet.obj Y) q ψ.1))
        (simplicialPureCrossClass (p+q) i j h a b) := by
  let P := topologicalProduct X Y
  let S := TopCat.toSSet.obj X
  let T := TopCat.toSSet.obj Y
  let E := freeSingularProductIso X Y
  let c := rationalCupCocyclesAt P p q (p+q) rfl (rationalCocyclePullback (topologicalProductFst X Y) p φ) (rationalCocyclePullback (topologicalProductSnd X Y) q ψ)
  let w := simplicialCrossCycle S T (p+q)
    ⟨tensorTotalInsert S T i j (p+q) h (tensorPureChain S T i j a.1 b.1),tensorPureCycle_closed a.1 b.1 a.2 b.2 (p+q) h⟩
  let v := simplicialCrossCochain (simplicialCochainValues S p φ.1) (simplicialCochainValues T q ψ.1)
  have hc : simplicialCoboundary v=0 := simplicialCrossCochain_cocycle _ _
    (rationalCocycle_values_closed X p φ) (rationalCocycle_values_closed Y q ψ)
  unfold rationalCrossProduct
  rw [←rationalCohomologyClass_pullback,←rationalCohomologyClass_pullback,rationalCupProduct_classes]
  change rationalCohomologyClass P (p+q) c ((freeSingularHomologyIso P (p+q)).hom
    (HomologicalComplex.homologyMap E.inv (p+q) (chainClass _ _ w))) = simplicialFreeCohomologyClass v (chainClass _ _ w)
  rw [chainClass_natural,rationalCohomologyClass_eval_freeClass,simplicialFreeCohomologyClass_eval _ hc]
  change (show Module.Dual ℚ (((TopCat.toSSet.obj P).chainComplex rationalCoefficient).X (p+q)) from c.1)
    (freeToSimpChain _ _ (freeSimplicialMap (singularProductIso X Y).inv (p+q) w.1)) = _
  rw [←simplicialFreeEval_of_values]
  unfold c P
  rw [rationalCrossProduct_values]
  rw [simplicialFreeEval_precompose]
  change simplicialFreeEval v (freeSimplicialMap (singularProductIso X Y).hom (p+q)
    (freeSimplicialMap (singularProductIso X Y).inv (p+q) w.1)) = simplicialFreeEval v w.1
  rw [←freeSimplicialMap_comp,Iso.inv_hom_id,freeSimplicialMap_eq_mapDomain]
  congr 1
  exact Finsupp.mapDomain_id

set_option backward.isDefEq.respectTransparency false in
theorem rationalCrossProduct_eval_pure (p q : ℕ)
    (α : rationalCohomology X p) (β : rationalCohomology Y q)
    (a : simplicialCycles (TopCat.toSSet.obj X) p) (b : simplicialCycles (TopCat.toSSet.obj Y) q) :
    rationalCrossProduct X Y p q α β (singularPureCrossClass X Y (p+q) p q rfl a b) =
      α ((freeSingularHomologyIso X p).hom (chainClass _ p a)) *
        β ((freeSingularHomologyIso Y q).hom (chainClass _ q b)) := by
  obtain ⟨φ,rfl⟩ := rationalCohomologyClass_surjective X p α
  obtain ⟨ψ,rfl⟩ := rationalCohomologyClass_surjective Y q β
  rw [rationalCrossProduct_eval_crossClass,simplicialFreeCohomologyClass_cross_eval _ _
      (rationalCocycle_values_closed X p φ) (rationalCocycle_values_closed Y q ψ),
    simplicialFreeCohomologyClass_of_rationalCocycle,simplicialFreeCohomologyClass_of_rationalCocycle]
  rfl

theorem rationalCrossProduct_eval_pure_off (p q i j : ℕ) (h : i+j=p+q) (hi : i≠p)
    (α : rationalCohomology X p) (β : rationalCohomology Y q)
    (a : simplicialCycles (TopCat.toSSet.obj X) i) (b : simplicialCycles (TopCat.toSSet.obj Y) j) :
    rationalCrossProduct X Y p q α β (singularPureCrossClass X Y (p+q) i j h a b) = 0 := by
  obtain ⟨φ,rfl⟩ := rationalCohomologyClass_surjective X p α
  obtain ⟨ψ,rfl⟩ := rationalCohomologyClass_surjective Y q β
  rw [rationalCrossProduct_eval_crossClass]
  exact simplicialFreeCohomologyClass_cross_eval_off h hi _ _
      (rationalCocycle_values_closed X p φ) (rationalCocycle_values_closed Y q ψ) a b

set_option backward.isDefEq.respectTransparency false in
lemma singularCohomologyKunnethEquiv_eval_pure [∀ p, FiniteDimensional ℚ (rationalHomology X p)]
    [∀ q, FiniteDimensional ℚ (rationalHomology Y q)] (n p q : ℕ) (h : p+q=n)
    (φ : singularCohomologyTensorTotal X Y n)
    (a : simplicialCycles (TopCat.toSSet.obj X) p) (b : simplicialCycles (TopCat.toSSet.obj Y) q) :
    singularCohomologyKunnethEquiv X Y n φ (singularPureCrossClass X Y n p q h a b) =
      TensorProduct.dualDistribEquiv ℚ (rationalHomology X p) (rationalHomology Y q)
        (φ p q ⟨h⟩)
        ((freeSingularHomologyIso X p).hom (chainClass _ p a) ⊗ₜ[ℚ] (freeSingularHomologyIso Y q).hom (chainClass _ q b)) := by
  unfold singularCohomologyKunnethEquiv
  simp only [LinearEquiv.trans_apply,LinearEquiv.dualMap_apply]
  rw [singularKunnethEquiv_pure,gradedBidegreeDualEquiv_insert]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem singularCohomologyKunnethEquiv_cross [∀ p, FiniteDimensional ℚ (rationalHomology X p)]
    [∀ q, FiniteDimensional ℚ (rationalHomology Y q)] (p q : ℕ)
    (α : rationalCohomology X p) (β : rationalCohomology Y q) :
    singularCohomologyKunnethEquiv X Y (p+q)
      (gradedBidegreeInsert (fun i j => rationalCohomology X i ⊗[ℚ] rationalCohomology Y j) (p+q) p q rfl (α ⊗ₜ[ℚ] β)) =
      rationalCrossProduct X Y p q α β := by
  let F := fun i j => rationalCohomology X i ⊗[ℚ] rationalCohomology Y j
  let w := gradedBidegreeInsert F (p+q) p q rfl (α ⊗ₜ[ℚ] β)
  let L := singularCohomologyKunnethEquiv X Y (p+q) w
  let R := rationalCrossProduct X Y p q α β
  apply LinearMap.ext
  intro x
  change L x=R x
  apply singularPureCrossClass_induction X Y (p+q) (fun x => L x=R x)
  · simp
  · intro a b ha hb
    rw [map_add,map_add,ha,hb]
  · intro i j h a b
    change singularCohomologyKunnethEquiv X Y (p+q) w (singularPureCrossClass X Y (p+q) i j h a b) = R _
    rw [singularCohomologyKunnethEquiv_eval_pure]
    by_cases hi : p=i
    · have hj : q=j := by omega
      subst i j
      unfold w
      rw [gradedBidegreeInsert_same,TensorProduct.dualDistribEquiv_tmul_tmul]
      change _ = rationalCrossProduct X Y p q α β (singularPureCrossClass X Y (p+q) p q rfl a b)
      rw [rationalCrossProduct_eval_pure,mul_comm]
    · unfold w
      rw [gradedBidegreeInsert_off F _ _ _ _ _ rfl h hi,map_zero,LinearMap.zero_apply]
      exact (rationalCrossProduct_eval_pure_off X Y p q i j h (Ne.symm hi) α β a b).symm


end Novikov
