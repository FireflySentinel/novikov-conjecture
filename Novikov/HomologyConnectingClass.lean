module

public import Novikov.ChainClassNaturality
public import Novikov.CohomologyConnectingClass

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex
open scoped Classical

namespace Novikov

universe u

set_option backward.isDefEq.respectTransparency false in
lemma chainClass_liftCycles (C : ChainComplex (ModuleCat.{u} ℚ) ℕ) (n : ℕ)
    (a : LinearMap.ker (chainDegreeShortComplex C n).g.hom) (j : ℕ) (hj : (ComplexShape.down ℕ).next n = j) (ha : rationalLine a.1 ≫ C.d n j = 0) :
    chainClass C n a = (C.liftCycles (rationalLine a.1) j hj ha ≫ C.homologyπ n) (ULift.up 1) := by
  let T := chainDegreeShortComplex C n
  let e := C.isoSc' (c := ComplexShape.down ℕ) (n+1) n (n-1) (by simp) (by cases n <;> simp)
  let eH := chainDegreeHomologyIso C n
  let l := C.liftCycles (rationalLine a.1) j hj ha
  apply eH.toLinearEquiv.injective
  change eH.hom (eH.inv (shortComplexHomologyClass T a)) = eH.hom ((l ≫ C.homologyπ n) (ULift.up 1))
  rw [show eH.hom (eH.inv (shortComplexHomologyClass T a)) = shortComplexHomologyClass T a from ConcreteCategory.congr_hom eH.inv_hom_id _]
  have hn := ShortComplex.homologyπ_naturality e.hom
  change C.homologyπ n ≫ eH.hom = ShortComplex.cyclesMap e.hom ≫ T.homologyπ at hn
  change shortComplexHomologyClass T a = ((l ≫ C.homologyπ n) ≫ eH.hom) (ULift.up 1)
  rw [Category.assoc,hn]
  have hc : (ShortComplex.cyclesMap e.hom) (l (ULift.up 1)) = T.moduleCatCyclesIso.inv a := by
    apply (ModuleCat.mono_iff_injective T.iCycles).mp inferInstance
    have he := C.cyclesIsoSc'_hom_iCycles (n+1) n (n-1) (by simp) (by cases n <;> simp)
    have ht := ConcreteCategory.congr_hom he (l (ULift.up 1))
    have hl := ConcreteCategory.congr_hom (C.liftCycles_i (rationalLine a.1) j hj ha) (ULift.up 1)
    change T.iCycles ((ShortComplex.cyclesMap e.hom) (l (ULift.up 1))) = C.iCycles n (l (ULift.up 1)) at ht
    change C.iCycles n (l (ULift.up 1)) = rationalLine a.1 (ULift.up 1) at hl
    rw [ht,hl,rationalLine_apply_one]
    exact (ConcreteCategory.congr_hom T.moduleCatCyclesIso_inv_iCycles a).symm
  change shortComplexHomologyClass T a = T.homologyπ (ShortComplex.cyclesMap e.hom (l (ULift.up 1)))
  rw [hc]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem homologyConnecting_on_classes (S : ShortComplex (ChainComplex (ModuleCat.{u} ℚ) ℕ)) (hS : S.ShortExact) (n : ℕ)
    (a : LinearMap.ker (chainDegreeShortComplex S.X₃ (n+1)).g.hom) (b : S.X₂.X (n+1))
    (c : LinearMap.ker (chainDegreeShortComplex S.X₁ n).g.hom)
    (hb : S.g.f (n+1) b = a.1) (hc : S.f.f n c.1 = S.X₂.d (n+1) n b) :
    hS.δ (n+1) n (by simp) (chainClass S.X₃ (n+1) a) = chainClass S.X₁ n c := by
  have ha₀ : S.X₃.d (n+1) n a.1 = 0 := LinearMap.mem_ker.mp a.2
  have ha : rationalLine a.1 ≫ S.X₃.d (n+1) n = 0 :=
    (rationalLine_comp (V := S.X₃.X (n+1)) a.1 (S.X₃.d (n+1) n)).trans ((congrArg (rationalLine (V := S.X₃.X n)) ha₀).trans (rationalLine_zero _))
  have hc₀ : S.X₁.d n (n-1) c.1 = 0 := LinearMap.mem_ker.mp c.2
  have hc' : rationalLine c.1 ≫ S.X₁.d n (n-1) = 0 :=
    (rationalLine_comp (V := S.X₁.X n) c.1 (S.X₁.d n (n-1))).trans ((congrArg (rationalLine (V := S.X₁.X (n-1))) hc₀).trans (rationalLine_zero _))
  have h₂ : rationalLine b ≫ S.g.f (n+1) = rationalLine a.1 := by rw [rationalLine_comp,hb]
  have h₁ : rationalLine c.1 ≫ S.f.f n = rationalLine b ≫ S.X₂.d (n+1) n :=
    (rationalLine_comp (V := S.X₁.X n) c.1 (S.f.f n)).trans
      ((congrArg (rationalLine (V := S.X₂.X n)) hc).trans (rationalLine_comp b (S.X₂.d (n+1) n)).symm)
  rw [chainClass_liftCycles _ _ _ n (by simp) ha,chainClass_liftCycles _ _ _ (n-1) (by cases n <;> simp) hc']
  have he := hS.δ_eq (n+1) n (by simp) (rationalLine a.1) ha (rationalLine b) h₂ (rationalLine c.1) h₁ (n-1) (by cases n <;> simp)
  exact ConcreteCategory.congr_hom he (ULift.up 1)

end Novikov
