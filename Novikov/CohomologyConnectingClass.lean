module

public import Novikov.CompactSupportDirected
public import Mathlib.Algebra.Homology.HomologySequence

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex
open scoped Classical

namespace Novikov

universe u

def rationalLine {V : ModuleCat.{u} ℚ} (v : V) : rationalCoefficient.{u} ⟶ V :=
  ModuleCat.ofHom ((LinearMap.toSpanSingleton ℚ V v).comp ULift.moduleEquiv.toLinearMap)

lemma rationalLine_apply_one {V : ModuleCat.{u} ℚ} (v : V) : rationalLine v (ULift.up 1) = v := by
  change (1 : ℚ) • v = v
  rw [one_smul]

lemma rationalLine_comp {V W : ModuleCat.{u} ℚ} (v : V) (f : V ⟶ W) : rationalLine v ≫ f = rationalLine (f v) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  change f (t.down • v) = t.down • f v
  rw [map_smul]

lemma rationalLine_zero (V : ModuleCat.{u} ℚ) : rationalLine (V := V) 0 = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  exact smul_zero _

set_option backward.isDefEq.respectTransparency false in
lemma cochainClass_liftCycles (C : CochainComplex (ModuleCat.{u} ℚ) ℕ) (n : ℕ)
    (a : LinearMap.ker (cochainDegreeShortComplex C n).g.hom) (ha : rationalLine a.1 ≫ C.d n (n+1) = 0) :
    cochainClass C n a = (C.liftCycles (rationalLine a.1) (n+1) (by simp) ha ≫ C.homologyπ n) (ULift.up 1) := by
  let T := cochainDegreeShortComplex C n
  let e := C.isoSc' (c := ComplexShape.up ℕ) (n-1) n (n+1) (by cases n <;> simp) (by simp)
  let eH := cochainDegreeHomologyIso C n
  let l := C.liftCycles (rationalLine a.1) (n+1) (by simp) ha
  apply eH.toLinearEquiv.injective
  change eH.hom (eH.inv (shortComplexHomologyClass T a)) = eH.hom ((l ≫ C.homologyπ n) (ULift.up 1))
  rw [show eH.hom (eH.inv (shortComplexHomologyClass T a)) = shortComplexHomologyClass T a from ConcreteCategory.congr_hom eH.inv_hom_id _]
  have hn := ShortComplex.homologyπ_naturality e.hom
  change C.homologyπ n ≫ eH.hom = ShortComplex.cyclesMap e.hom ≫ T.homologyπ at hn
  change shortComplexHomologyClass T a = ((l ≫ C.homologyπ n) ≫ eH.hom) (ULift.up 1)
  rw [Category.assoc,hn]
  have hc : (ShortComplex.cyclesMap e.hom) (l (ULift.up 1)) = T.moduleCatCyclesIso.inv a := by
    apply (ModuleCat.mono_iff_injective T.iCycles).mp inferInstance
    have he := C.cyclesIsoSc'_hom_iCycles (n-1) n (n+1) (by cases n <;> simp) (by simp)
    have ht := ConcreteCategory.congr_hom he (l (ULift.up 1))
    have hl := ConcreteCategory.congr_hom (C.liftCycles_i (rationalLine a.1) (n+1) (by simp) ha) (ULift.up 1)
    change T.iCycles ((ShortComplex.cyclesMap e.hom) (l (ULift.up 1))) = C.iCycles n (l (ULift.up 1)) at ht
    change C.iCycles n (l (ULift.up 1)) = rationalLine a.1 (ULift.up 1) at hl
    rw [ht,hl,rationalLine_apply_one]
    exact (ConcreteCategory.congr_hom T.moduleCatCyclesIso_inv_iCycles a).symm
  change shortComplexHomologyClass T a = T.homologyπ (ShortComplex.cyclesMap e.hom (l (ULift.up 1)))
  rw [hc]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem cohomologyConnecting_on_classes (S : ShortComplex (CochainComplex (ModuleCat.{u} ℚ) ℕ)) (hS : S.ShortExact) (n : ℕ)
    (a : LinearMap.ker (cochainDegreeShortComplex S.X₃ n).g.hom) (b : S.X₂.X n)
    (c : LinearMap.ker (cochainDegreeShortComplex S.X₁ (n+1)).g.hom)
    (hb : S.g.f n b = a.1) (hc : S.f.f (n+1) c.1 = S.X₂.d n (n+1) b) :
    hS.δ n (n+1) (by simp) (cochainClass S.X₃ n a) = cochainClass S.X₁ (n+1) c := by
  have ha₀ : S.X₃.d n (n+1) a.1 = 0 := LinearMap.mem_ker.mp a.2
  have ha : rationalLine a.1 ≫ S.X₃.d n (n+1) = 0 :=
    (rationalLine_comp (V := S.X₃.X n) a.1 (S.X₃.d n (n+1))).trans ((congrArg (rationalLine (V := S.X₃.X (n+1))) ha₀).trans (rationalLine_zero _))
  have hc₀ : S.X₁.d (n+1) (n+1+1) c.1 = 0 := LinearMap.mem_ker.mp c.2
  have hc' : rationalLine c.1 ≫ S.X₁.d (n+1) (n+1+1) = 0 :=
    (rationalLine_comp (V := S.X₁.X (n+1)) c.1 (S.X₁.d (n+1) (n+1+1))).trans ((congrArg (rationalLine (V := S.X₁.X (n+1+1))) hc₀).trans (rationalLine_zero _))
  have h₂ : rationalLine b ≫ S.g.f n = rationalLine a.1 := by rw [rationalLine_comp,hb]
  have h₁ : rationalLine c.1 ≫ S.f.f (n+1) = rationalLine b ≫ S.X₂.d n (n+1) :=
    (rationalLine_comp (V := S.X₁.X (n+1)) c.1 (S.f.f (n+1))).trans
      ((congrArg (rationalLine (V := S.X₂.X (n+1))) hc).trans (rationalLine_comp b (S.X₂.d n (n+1))).symm)
  rw [cochainClass_liftCycles _ _ _ ha,cochainClass_liftCycles _ _ _ hc']
  have he := hS.δ_eq n (n+1) (by simp) (rationalLine a.1) ha (rationalLine b) h₂ (rationalLine c.1) h₁ (n+1+1) (by simp)
  exact ConcreteCategory.congr_hom he (ULift.up 1)

end Novikov
