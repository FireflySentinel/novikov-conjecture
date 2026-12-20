module

public import Novikov.RelativeCapProduct

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex
open scoped Classical Simplicial BigOperators Topology

namespace Novikov

universe u

set_option backward.isDefEq.respectTransparency false in
lemma rationalCupCochains_leibniz (X : TopCat.{u}) (p q : ℕ)
    (ψ : (rationalCochainComplex X).X p) (φ : (rationalCochainComplex X).X q) :
    (rationalCochainComplex X).d (p+q) (p+q+1) (rationalCupCochains X p q ψ φ) =
      rationalCupCochainsAt X (p+1) q (p+q+1) (by omega) ((rationalCochainComplex X).d p (p+1) ψ) φ +
      (-1 : ℚ)^p • rationalCupCochainsAt X p (q+1) (p+q+1) (by omega) ψ ((rationalCochainComplex X).d q (q+1) φ) := by
  let S := TopCat.toSSet.obj X
  apply simplicialCochainValues_injective S (p+q+1)
  change simplicialCochainValues S (p+q+1)
      (((S.chainComplex rationalCoefficient.{u}).d (p+q+1) (p+q)).hom.dualMap (simplicialCochainOfValues S (p+q) _)) =
    fun x => simplicialCochainValues S (p+q+1) (simplicialCochainOfValues S (p+q+1) _) x +
      (-1 : ℚ)^p * simplicialCochainValues S (p+q+1) (simplicialCochainOfValues S (p+q+1) _) x
  rw [simplicialCochainValues_coboundary,simplicialCochainValues_ofValues,simplicialCochainValues_ofValues,simplicialCochainValues_ofValues]
  funext x
  rw [simplicialCup_leibniz]
  change _ = simplicialCochainValues S (p+1) (((S.chainComplex rationalCoefficient.{u}).d (p+1) p).hom.dualMap ψ) _ * _ +
    (-1 : ℚ)^p * (_ * simplicialCochainValues S (q+1) (((S.chainComplex rationalCoefficient.{u}).d (q+1) q).hom.dualMap φ) _)
  rw [simplicialCochainValues_coboundary,simplicialCochainValues_coboundary]
  ring

set_option backward.isDefEq.respectTransparency false in
theorem freeSingularCap_leibniz (X : TopCat.{u}) (p q : ℕ) (φ : (rationalCochainComplex X).X q)
    (z : freeSimplicialChain (TopCat.toSSet.obj X) (p+q+1)) :
    freeSingularCapAt X p q (p+q) rfl φ (freeSimplicialBoundary (TopCat.toSSet.obj X) (p+q) z) =
      freeSimplicialBoundary (TopCat.toSSet.obj X) p (freeSingularCapAt X (p+1) q (p+q+1) (by omega) φ z) +
      (-1 : ℚ)^p • freeSingularCapAt X p (q+1) (p+q+1) (by omega) ((rationalCochainComplex X).d q (q+1) φ) z := by
  have hinj : Function.Injective (freeToSimpChain (TopCat.toSSet.obj X) p) :=
    (simpChainFreeIso (TopCat.toSSet.obj X) p).symm.toLinearEquiv.injective
  apply hinj
  apply (Module.eval_apply_injective ℚ)
  ext ψ
  change (rationalCochainComplex X).X p at ψ
  rw [map_add,map_smul,map_add,map_smul,freeToSimpChain_boundary]
  change ψ (freeToSimpChain (TopCat.toSSet.obj X) p (freeSingularCapAt X p q (p+q) rfl φ (freeSimplicialBoundary (TopCat.toSSet.obj X) (p+q) z))) =
    ((rationalCochainComplex X).d p (p+1) ψ) (freeToSimpChain (TopCat.toSSet.obj X) (p+1) (freeSingularCapAt X (p+1) q (p+q+1) (by omega) φ z)) +
      (-1 : ℚ)^p • ψ (freeToSimpChain (TopCat.toSSet.obj X) p (freeSingularCapAt X p (q+1) (p+q+1) (by omega) ((rationalCochainComplex X).d q (q+1) φ) z))
  rw [freeSingularCapAt_pairing X p q (p+q) rfl φ ψ,freeSingularCapAt_pairing X (p+1) q (p+q+1) (by omega) φ,
    freeSingularCapAt_pairing X p (q+1) (p+q+1) (by omega) _ ψ,freeToSimpChain_boundary]
  exact congrArg (fun f : (rationalCochainComplex X).X (p+q+1) => f (freeToSimpChain (TopCat.toSSet.obj X) (p+q+1) z))
    (rationalCupCochains_leibniz X p q ψ φ)

end Novikov
