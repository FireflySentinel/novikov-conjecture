module

public import Novikov.UniversalChern
public import Novikov.SimplicialCrossCochain

@[expose] public section

noncomputable section

namespace Novikov

open CategoryTheory HomologicalComplex
open scoped Simplicial

theorem simplicialCochainOfValues_eval_freeToSimpChain (S : SSet.{0}) (n : ℕ) (c : simplicialCochains S n)
    (z : freeSimplicialChain S n) : simplicialCochainOfValues S n c (freeToSimpChain S n z)=simplicialFreeEval c z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add,ha,hb]
  | single x r =>
    rw [freeToSimpChain_single,simplicialFreeEval_single]
    have he := congrFun (simplicialCochainValues_ofValues S n c) x
    change simplicialCochainOfValues S n c (S.ιChainComplex x (R:=rationalCoefficient) (ULift.up 1))=c x at he
    have hs : (ULift.up r : ULift.{0} ℚ)=r • ULift.up 1 := by ext; simp
    rw [hs,map_smul,map_smul,he]
    rfl

theorem simplicialFreeEval_pullback {S T : SSet.{0}} (f : S⟶T) (n : ℕ) (c : simplicialCochains T n) (z : freeSimplicialChain S n) :
    simplicialFreeEval c (freeSimplicialMap f n z)=simplicialFreeEval (fun p : S _⦋n⦌ => c (f.app _ p)) z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add,ha,hb]
  | single x r => rw [freeSimplicialMap_single,simplicialFreeEval_single,simplicialFreeEval_single]

theorem simplicialCohomologyClassFromCochain_eval (S : SSet.{0}) (n : ℕ) (c : simplicialCochains S n)
    (hc : simplicialCoboundary c=0) (z : LinearMap.ker (chainDegreeShortComplex (S.chainComplex rationalCoefficient) n).g.hom) :
    simplicialCohomologyClassFromCochain S n c hc (chainClass _ n z)=simplicialCochainOfValues S n c z.val := by
  let C := S.chainComplex rationalCoefficient
  let D := chainDegreeShortComplex C n
  let e := chainDegreeHomologyIso C n
  let φ : LinearMap.ker D.f.hom.dualMap := ⟨simplicialCochainOfValues S n c,by
    apply LinearMap.mem_ker.mpr
    change (C.d (n+1) n).hom.dualMap (simplicialCochainOfValues S n c)=0
    apply simplicialCochainValues_injective S (n+1)
    rw [simplicialCochainValues_coboundary,simplicialCochainValues_ofValues,hc]
    rfl⟩
  have he : e.hom (chainClass C n z)=shortComplexHomologyClass D z :=
    ConcreteCategory.congr_hom e.inv_hom_id (shortComplexHomologyClass D z)
  unfold simplicialCohomologyClassFromCochain
  change dualHomologyEquiv D (shortComplexHomologyClass (dualShortComplex D) φ)
    (e.hom (chainClass C n z))=simplicialCochainOfValues S n c z.val
  rw [he]
  exact dualHomologyEquiv_on_class D φ z

theorem simplicialCohomologyClassFromCochain_eval_free (S : SSet.{0}) (n : ℕ) (c : simplicialCochains S n)
    (hc : simplicialCoboundary c=0) (z : LinearMap.ker (chainDegreeShortComplex (freeSimplicialComplex S) n).g.hom) :
    simplicialCohomologyClassFromCochain S n c hc (homologyMap (simpChainFreeComplexIso S).inv n (chainClass _ n z))=
      simplicialFreeEval c z.val := by
  rw [chainClass_natural,simplicialCohomologyClassFromCochain_eval]
  change simplicialCochainOfValues S n c (freeToSimpChain S n z.val)=_
  exact simplicialCochainOfValues_eval_freeToSimpChain S n c z.val

theorem firstChernSimplicialClass_eval_free (z : LinearMap.ker (chainDegreeShortComplex
    (freeSimplicialComplex (additiveBarSimplicialSet RealCircle)) 2).g.hom) :
    firstChernSimplicialClass (homologyMap (simpChainFreeComplexIso (additiveBarSimplicialSet RealCircle)).inv 2 (chainClass _ 2 z))=
      simplicialFreeEval firstChernCochain z.val :=
  simplicialCohomologyClassFromCochain_eval_free _ _ _ firstChernCochain_cocycle z

end Novikov
