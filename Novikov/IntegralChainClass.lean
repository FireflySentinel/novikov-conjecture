module

public import NovikovDefinitions.HigherSignature

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex
open scoped Classical Simplicial

namespace Novikov

universe u

variable {R : Type u} [CommRing R]

attribute [local implicit_reducible] ShortComplex.moduleCatMk ShortComplex.moduleCatLeftHomologyData

def integralShortComplexHomologyClass (S : ShortComplex (ModuleCat.{u} R)) :
    LinearMap.ker S.g.hom →ₗ[R] S.homology :=
  S.moduleCatHomologyIso.inv.hom.comp (LinearMap.range S.moduleCatToCycles).mkQ

theorem integralShortComplexHomologyClass_surjective (S : ShortComplex (ModuleCat.{u} R)) :
    Function.Surjective (integralShortComplexHomologyClass S) :=
  S.moduleCatHomologyIso.toLinearEquiv.symm.surjective.comp (Submodule.mkQ_surjective _)

set_option backward.isDefEq.respectTransparency false in
def integralShortComplexCycleMap {S T : ShortComplex (ModuleCat.{u} R)} (f : S ⟶ T) :
    LinearMap.ker S.g.hom →ₗ[R] LinearMap.ker T.g.hom :=
  f.τ₂.hom.restrict (fun z hz => by
    change T.g.hom (f.τ₂.hom z) = 0
    have hf := ConcreteCategory.congr_hom f.comm₂₃ z
    change T.g.hom (f.τ₂.hom z) = f.τ₃.hom (S.g.hom z) at hf
    rw [LinearMap.mem_ker.mp hz, map_zero] at hf
    exact hf)

set_option backward.isDefEq.respectTransparency false in
lemma integralShortComplexCyclesIso_natural {S T : ShortComplex (ModuleCat.{u} R)} (f : S ⟶ T) :
    S.moduleCatCyclesIso.inv ≫ cyclesMap f = ModuleCat.ofHom (integralShortComplexCycleMap f) ≫ T.moduleCatCyclesIso.inv := by
  rw [← cancel_mono T.iCycles]
  simp only [Category.assoc, ShortComplex.cyclesMap_i, moduleCatCyclesIso_inv_iCycles_assoc,
    moduleCatCyclesIso_inv_iCycles]
  rfl

set_option backward.isDefEq.respectTransparency false in
lemma integralShortComplexHomologyClass_natural {S T : ShortComplex (ModuleCat.{u} R)} (f : S ⟶ T)
    (z : LinearMap.ker S.g.hom) :
    (homologyMap f).hom (integralShortComplexHomologyClass S z) = integralShortComplexHomologyClass T (integralShortComplexCycleMap f z) := by
  have h : S.moduleCatCyclesIso.inv ≫ S.homologyπ ≫ homologyMap f =
      ModuleCat.ofHom (integralShortComplexCycleMap f) ≫ T.moduleCatCyclesIso.inv ≫ T.homologyπ := by
    rw [ShortComplex.homologyπ_naturality, ← Category.assoc, integralShortComplexCyclesIso_natural, Category.assoc]
  exact ConcreteCategory.congr_hom h z

abbrev integralChainDegreeShortComplex (C : ChainComplex (ModuleCat.{u} R) ℕ) (n : ℕ) := C.sc' (n+1) n (n-1)

def integralChainDegreeHomologyIso (C : ChainComplex (ModuleCat.{u} R) ℕ) (n : ℕ) : C.homology n ≅ (integralChainDegreeShortComplex C n).homology :=
  ShortComplex.homologyMapIso (C.isoSc' (c := ComplexShape.down ℕ) (n+1) n (n-1) (by simp) (by cases n <;> simp))

def integralChainClass (C : ChainComplex (ModuleCat.{u} R) ℕ) (n : ℕ) : LinearMap.ker (integralChainDegreeShortComplex C n).g.hom →ₗ[R] C.homology n :=
  (integralChainDegreeHomologyIso C n).inv.hom.comp (integralShortComplexHomologyClass (integralChainDegreeShortComplex C n))

theorem integralChainClass_surjective (C : ChainComplex (ModuleCat.{u} R) ℕ) (n : ℕ) : Function.Surjective (integralChainClass C n) :=
  (integralChainDegreeHomologyIso C n).symm.toLinearEquiv.surjective.comp (integralShortComplexHomologyClass_surjective _)

set_option backward.isDefEq.respectTransparency false in
lemma integralChainClass_natural {C D : ChainComplex (ModuleCat.{u} R) ℕ} (f : C ⟶ D) (n : ℕ)
    (z : LinearMap.ker (integralChainDegreeShortComplex C n).g.hom) :
    HomologicalComplex.homologyMap f n (integralChainClass C n z) =
      integralChainClass D n (integralShortComplexCycleMap ((shortComplexFunctor' _ _ (n+1) n (n-1)).map f) z) := by
  apply (integralChainDegreeHomologyIso D n).toLinearEquiv.injective
  have h := (natIsoSc' (ModuleCat.{u} R) (ComplexShape.down ℕ) (n+1) n (n-1) (by simp) (by cases n <;> simp)).hom.naturality f
  have hnat := congrArg ((ShortComplex.homologyFunctor (ModuleCat.{u} R)).map) h
  simp only [Functor.map_comp] at hnat
  have he := ConcreteCategory.congr_hom hnat (integralChainClass C n z)
  change (integralChainDegreeHomologyIso D n).hom (HomologicalComplex.homologyMap f n (integralChainClass C n z)) =
    (ShortComplex.homologyMap ((shortComplexFunctor' _ _ (n+1) n (n-1)).map f)) ((integralChainDegreeHomologyIso C n).hom (integralChainClass C n z)) at he
  have hc (E : ChainComplex (ModuleCat.{u} R) ℕ) (a : LinearMap.ker (integralChainDegreeShortComplex E n).g.hom) :
      (integralChainDegreeHomologyIso E n).hom (integralChainClass E n a) = integralShortComplexHomologyClass (integralChainDegreeShortComplex E n) a :=
    ConcreteCategory.congr_hom (integralChainDegreeHomologyIso E n).inv_hom_id _
  rw [hc,integralShortComplexHomologyClass_natural] at he
  change _ = (integralChainDegreeHomologyIso D n).hom (integralChainClass D n _)
  rw [hc]
  exact he


end Novikov
