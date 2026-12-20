module

public import Novikov.ProductSignatureModel
public import Novikov.ProductFundamentalPairing
public import Novikov.TensorSignature

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Simplicial Classical

namespace Novikov

section DualBasis

variable {d : ℕ} (N : ClosedOrientedManifold.{0} d)

def dualHomologyBasis {κ : Type*} [Finite κ] (n : ℕ) (Ψ : Module.Basis κ ℚ (rationalCohomology N.space n)) :
    Module.Basis κ ℚ ((freeSimplicialComplex (TopCat.toSSet.obj N.space)).homology n) := by
  let := N.rationalHomology_finiteDimensional n
  exact (Ψ.dualBasis.map (Module.evalEquiv ℚ (rationalHomology N.space n)).symm).map
    (freeSingularHomologyIso N.space n).toLinearEquiv.symm

theorem dualHomologyBasis_coord {κ : Type*} [Finite κ] (n : ℕ)
    (Ψ : Module.Basis κ ℚ (rationalCohomology N.space n)) (j : κ)
    (y : (freeSimplicialComplex (TopCat.toSSet.obj N.space)).homology n) :
    (dualHomologyBasis N n Ψ).coord j y = Ψ j ((freeSingularHomologyIso N.space n).hom y) := by
  let := N.rationalHomology_finiteDimensional n
  have h : (dualHomologyBasis N n Ψ).coord j =
      (show Module.Dual ℚ (rationalHomology N.space n) from Ψ j) ∘ₗ
        (freeSingularHomologyIso N.space n).toLinearEquiv.toLinearMap := by
    refine (dualHomologyBasis N n Ψ).ext fun k => ?_
    have e : (freeSingularHomologyIso N.space n).toLinearEquiv (dualHomologyBasis N n Ψ k) =
        (Module.evalEquiv ℚ (rationalHomology N.space n)).symm (Ψ.dualBasis k) := by
      simp only [dualHomologyBasis,Module.Basis.map_apply,LinearEquiv.apply_symm_apply]
    change (dualHomologyBasis N n Ψ).coord j (dualHomologyBasis N n Ψ k) =
      (show Module.Dual ℚ (rationalHomology N.space n) from Ψ j)
        ((freeSingularHomologyIso N.space n).toLinearEquiv (dualHomologyBasis N n Ψ k))
    rw [e,Module.apply_evalEquiv_symm_apply,Module.Basis.coord_apply,Module.Basis.repr_self,
      Module.Basis.dualBasis_apply,Module.Basis.repr_self,Finsupp.single_apply,Finsupp.single_apply]
    simp only [eq_comm]
  exact LinearMap.congr_fun h y

variable {ι : Type} [Fintype ι] (deg : ι → ℕ)
  (Ψ : ∀ n, Module.Basis {i : ι // deg i=n} ℚ (rationalCohomology N.space n))

def cohomologyChainBasis : ChainHomologyBasis (TopCat.toSSet.obj N.space) ι :=
  chainHomologyBasisOf (TopCat.toSSet.obj N.space) deg (fun n => dualHomologyBasis N n (Ψ n))

def coordCocycle (i : ι) (n : ℕ) : rationalCocycle N.space n :=
  ⟨(show Module.Dual ℚ ((rationalSingularChains N.space).X n) from
      (cohomologyChainBasis N deg Ψ).coord i n ∘ₗ (simpChainToFree (TopCat.toSSet.obj N.space) n).hom), by
    refine LinearMap.mem_ker.mpr ?_
    apply LinearMap.ext
    intro a
    change (cohomologyChainBasis N deg Ψ).coord i n (simpChainToFree (TopCat.toSSet.obj N.space) n
      ((rationalSingularChains N.space).d (n+1) n a))=0
    have ha : freeToSimpChain (TopCat.toSSet.obj N.space) (n+1)
        (simpChainToFree (TopCat.toSSet.obj N.space) (n+1) a)=a :=
      ConcreteCategory.congr_hom (simpChainFreeIso (TopCat.toSSet.obj N.space) (n+1)).hom_inv_id a
    have hd : (rationalSingularChains N.space).d (n+1) n a =
        freeToSimpChain (TopCat.toSSet.obj N.space) n (freeSimplicialBoundary (TopCat.toSSet.obj N.space) n
          (simpChainToFree (TopCat.toSSet.obj N.space) (n+1) a)) := by
      have h := (freeToSimpChain_boundary (TopCat.toSSet.obj N.space) n
        (simpChainToFree (TopCat.toSSet.obj N.space) (n+1) a)).symm
      rw [ha] at h
      exact h
    have hb (c : freeSimplicialChain (TopCat.toSSet.obj N.space) n) :
        simpChainToFree (TopCat.toSSet.obj N.space) n (freeToSimpChain (TopCat.toSSet.obj N.space) n c)=c :=
      ConcreteCategory.congr_hom (simpChainFreeIso (TopCat.toSSet.obj N.space) n).inv_hom_id c
    refine (congrArg (fun y => (cohomologyChainBasis N deg Ψ).coord i n
      (simpChainToFree (TopCat.toSSet.obj N.space) n y)) hd).trans ?_
    refine (congrArg ((cohomologyChainBasis N deg Ψ).coord i n) (hb _)).trans ?_
    exact (cohomologyChainBasis N deg Ψ).coord_boundary i n _⟩

theorem coordCocycle_freeToSimp (i : ι) (n : ℕ)
    (c : freeSimplicialChain (TopCat.toSSet.obj N.space) n) :
    (show Module.Dual ℚ ((rationalSingularChains N.space).X n) from (coordCocycle N deg Ψ i n).1)
      (freeToSimpChain (TopCat.toSSet.obj N.space) n c) = (cohomologyChainBasis N deg Ψ).coord i n c :=
  congrArg ((cohomologyChainBasis N deg Ψ).coord i n)
    (ConcreteCategory.congr_hom (simpChainFreeIso (TopCat.toSSet.obj N.space) n).inv_hom_id c)

theorem coordCocycle_class (i : ι) :
    rationalCohomologyClass N.space (deg i) (coordCocycle N deg Ψ i (deg i)) = Ψ (deg i) ⟨i,rfl⟩ := by
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := (freeSingularHomologyIso N.space (deg i)).toLinearEquiv.surjective y
  obtain ⟨z,rfl⟩ := chainClass_surjective (freeSimplicialComplex (TopCat.toSSet.obj N.space)) (deg i) x
  refine (rationalCohomologyClass_eval_freeClass N.space (deg i) (coordCocycle N deg Ψ i (deg i)) z).trans ?_
  refine (coordCocycle_freeToSimp N deg Ψ i (deg i) z.1).trans ?_
  exact (chainHomologyBasisOf_coord (TopCat.toSSet.obj N.space) deg
    (fun n => dualHomologyBasis N n (Ψ n)) i z).trans (dualHomologyBasis_coord N (deg i) (Ψ (deg i)) ⟨i,rfl⟩ _)

theorem cupChainEval_coord (i j : ι) (h : deg i+deg j=d) :
    cupChainEval (TopCat.toSSet.obj N.space) (deg i) (deg j)
        ((cohomologyChainBasis N deg Ψ).coord i (deg i)) ((cohomologyChainBasis N deg Ψ).coord j (deg j))
        d N.fundamentalFreeCycle =
      rationalManifoldPairing N (deg i) (deg j) h (Ψ (deg i) ⟨i,rfl⟩) (Ψ (deg j) ⟨j,rfl⟩) := by
  let a := coordCocycle N deg Ψ i (deg i)
  let b := coordCocycle N deg Ψ j (deg j)
  let c := rationalCupCocyclesAt N.space (deg i) (deg j) d h a b
  have hlin : ((show Module.Dual ℚ ((rationalSingularChains N.space).X d) from c.1) ∘ₗ
        (freeToSimpChain (TopCat.toSSet.obj N.space) d).hom) =
      cupChainEval (TopCat.toSSet.obj N.space) (deg i) (deg j)
        ((cohomologyChainBasis N deg Ψ).coord i (deg i)) ((cohomologyChainBasis N deg Ψ).coord j (deg j)) d := by
    apply Finsupp.lhom_ext'
    intro x
    apply LinearMap.ext_ring
    change (show Module.Dual ℚ ((rationalSingularChains N.space).X d) from c.1)
        (freeToSimpChain (TopCat.toSSet.obj N.space) d (Finsupp.single x 1)) =
      cupChainEval (TopCat.toSSet.obj N.space) (deg i) (deg j) _ _ d (Finsupp.single x 1)
    rw [cupChainEval_single _ _ _ _ _ _ h,freeToSimpChain_single]
    have hv (k : ι) (n : ℕ) (y : (TopCat.toSSet.obj N.space) _⦋n⦌) :
        simplicialCochainValues (TopCat.toSSet.obj N.space) n (coordCocycle N deg Ψ k n).1 y =
          (cohomologyChainBasis N deg Ψ).coord k n (Finsupp.single y 1) := by
      have e := coordCocycle_freeToSimp N deg Ψ k n (Finsupp.single y 1)
      rw [freeToSimpChain_single] at e
      exact e
    have hc := congrFun (simplicialCochainValues_ofValues (TopCat.toSSet.obj N.space) d (fun x =>
      simplicialCochainValues (TopCat.toSSet.obj N.space) (deg i) a.1
          (simplexRestriction (TopCat.toSSet.obj N.space) 0 (deg i) d (by omega) x) *
        simplicialCochainValues (TopCat.toSSet.obj N.space) (deg j) b.1
          (simplexRestriction (TopCat.toSSet.obj N.space) (deg i) (deg j) d (by omega) x))) x
    refine hc.trans ?_
    exact congrArg₂ (·*·) (hv i (deg i) _) (hv j (deg j) _)
  rw [←hlin,rationalManifoldPairing_apply,←coordCocycle_class N deg Ψ i,←coordCocycle_class N deg Ψ j,
    rationalCupProduct_classes,←freeSingularHomologyIso_fundamental N]
  exact (rationalCohomologyClass_eval_freeClass N.space d c N.fundamentalFreeCycleData).symm

end DualBasis

end Novikov
