module

public import Novikov.ChainClassNaturality
public import Novikov.SimplicialFreeChains

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Classical Simplicial

namespace Novikov

universe u

def ClosedOrientedManifold.fundamentalFreeCycle {n : ℕ} (M : ClosedOrientedManifold.{u} n) :
    freeSimplicialChain (TopCat.toSSet.obj M.space) n :=
  simpChainToFree _ n (rationalHomologyRepresentative M.space n M.rationalFundamentalClass).val

theorem ClosedOrientedManifold.fundamentalFreeCycle_cycle {n : ℕ} (M : ClosedOrientedManifold.{u} n)
    (k : ℕ) (h : n=k+1) : freeSimplicialBoundary _ k
      (cast (congrArg (freeSimplicialChain (TopCat.toSSet.obj M.space)) h) M.fundamentalFreeCycle)=0 := by
  subst n
  unfold ClosedOrientedManifold.fundamentalFreeCycle
  let S := TopCat.toSSet.obj M.space
  let z := rationalHomologyRepresentative M.space (k+1) M.rationalFundamentalClass
  have hz : ((rationalSingularChainFunctor.obj M.space).d (k+1) k) z.val=0 :=
    LinearMap.mem_ker.mp z.property
  apply (simpChainFreeIso S k).toLinearEquiv.symm.injective
  change freeToSimpChain S k (freeSimplicialBoundary S k (simpChainToFree S (k+1) z.val)) = freeToSimpChain S k 0
  rw [freeToSimpChain_boundary,map_zero]
  have he := ConcreteCategory.congr_hom (simpChainFreeIso S (k+1)).hom_inv_id z.val
  change freeToSimpChain S (k+1) (simpChainToFree S (k+1) z.val)=z.val at he
  rw [he]
  exact hz

theorem ClosedOrientedManifold.fundamentalFreeCycle_natural {n : ℕ}
    (M M' : ClosedOrientedManifold.{u} n) (ψ : ContinuousMap.HomotopyEquiv M'.space M.space)
    (hψ : OrientationPreserving M M' ψ) :
    ∃ b : freeSimplicialChain (TopCat.toSSet.obj M.space) (n+1),
      freeSimplicialBoundary _ n b =
        M.fundamentalFreeCycle - freeSimplicialMap (TopCat.toSSet.map (TopCat.ofHom ψ.toFun)) n M'.fundamentalFreeCycle := by
  let X := M.space
  let Y := M'.space
  let a : Y ⟶ X := TopCat.ofHom ψ.toFun
  let S := TopCat.toSSet.obj X
  let T := TopCat.toSSet.obj Y
  let z := rationalHomologyRepresentative X n M.rationalFundamentalClass
  let w := rationalHomologyRepresentative Y n M'.rationalFundamentalClass
  let F := rationalSingularChainFunctor.map a
  let W := shortComplexCycleMap ((HomologicalComplex.shortComplexFunctor' _ _ (n+1) n (n-1)).map F) w
  have hz : chainClass (rationalSingularChainFunctor.obj X) n z = M.rationalFundamentalClass :=
    rationalHomologyClass_representative X n _
  have hw : chainClass (rationalSingularChainFunctor.obj Y) n w = M'.rationalFundamentalClass :=
    rationalHomologyClass_representative Y n _
  have h := chainClass_natural F n w
  change rationalHomologyMap a n (chainClass (rationalSingularChainFunctor.obj Y) n w) =
    chainClass (rationalSingularChainFunctor.obj X) n W at h
  rw [hw,M.orientationPreserving_rational M' ψ hψ,← hz] at h
  obtain ⟨c,hc⟩ := (chainClass_eq_iff_boundary (rationalSingularChainFunctor.obj X) n z W).mp h
  refine ⟨simpChainToFree S (n+1) c,?_⟩
  have he : freeSimplicialBoundary S n (simpChainToFree S (n+1) c) =
      simpChainToFree S n ((rationalSingularChainFunctor.obj X).d (n+1) n c) := by
    apply (simpChainFreeIso S n).toLinearEquiv.symm.injective
    change freeToSimpChain S n (freeSimplicialBoundary S n (simpChainToFree S (n+1) c)) =
      freeToSimpChain S n (simpChainToFree S n ((rationalSingularChainFunctor.obj X).d (n+1) n c))
    rw [freeToSimpChain_boundary]
    have inv (m : ℕ) (x : (rationalSingularChainFunctor.obj X).X m) :
        freeToSimpChain S m (simpChainToFree S m x)=x :=
      ConcreteCategory.congr_hom (simpChainFreeIso S m).hom_inv_id x
    rw [inv,inv]
    rfl
  rw [he,hc,map_sub]
  change simpChainToFree S n z.val - simpChainToFree S n (F.f n w.val) =
    simpChainToFree S n z.val - freeSimplicialMap (TopCat.toSSet.map a) n (simpChainToFree T n w.val)
  congr 1
  have hn := ConcreteCategory.congr_hom (congrArg (fun e => e.f n)
    (simpChainFreeComplexIso_natural (TopCat.toSSet.map a))) w.val
  exact hn

def ClosedOrientedManifold.fundamentalFreeCycleData {n : ℕ} (M : ClosedOrientedManifold.{u} n) :
    LinearMap.ker (chainDegreeShortComplex (freeSimplicialComplex (TopCat.toSSet.obj M.space)) n).g.hom :=
  shortComplexCycleMap ((HomologicalComplex.shortComplexFunctor' _ _ (n+1) n (n-1)).map
    (simpChainFreeComplexIso (TopCat.toSSet.obj M.space)).hom)
    (rationalHomologyRepresentative M.space n M.rationalFundamentalClass)

@[simp] theorem ClosedOrientedManifold.fundamentalFreeCycleData_val {n : ℕ} (M : ClosedOrientedManifold.{u} n) :
    M.fundamentalFreeCycleData.val=M.fundamentalFreeCycle := rfl

theorem ClosedOrientedManifold.fundamentalFreeCycle_class {n : ℕ} (M : ClosedOrientedManifold.{u} n) :
    chainClass (freeSimplicialComplex (TopCat.toSSet.obj M.space)) n M.fundamentalFreeCycleData =
      HomologicalComplex.homologyMap (simpChainFreeComplexIso (TopCat.toSSet.obj M.space)).hom n M.rationalFundamentalClass := by
  have h := chainClass_natural (simpChainFreeComplexIso (TopCat.toSSet.obj M.space)).hom n
    (rationalHomologyRepresentative M.space n M.rationalFundamentalClass)
  have hz : chainClass (rationalSingularChainFunctor.obj M.space) n
      (rationalHomologyRepresentative M.space n M.rationalFundamentalClass)=M.rationalFundamentalClass :=
    rationalHomologyClass_representative _ _ _
  exact (congrArg (HomologicalComplex.homologyMap (simpChainFreeComplexIso (TopCat.toSSet.obj M.space)).hom n) hz).symm.trans h |>.symm

end Novikov
