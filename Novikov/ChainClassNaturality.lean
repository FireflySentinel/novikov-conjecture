module

public import Novikov.RelativeDegreeZeroCap

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex
open scoped Classical Simplicial Topology

namespace Novikov

universe u

abbrev chainDegreeShortComplex (C : ChainComplex (ModuleCat.{u} ℚ) ℕ) (n : ℕ) := C.sc' (n+1) n (n-1)

def chainDegreeHomologyIso (C : ChainComplex (ModuleCat.{u} ℚ) ℕ) (n : ℕ) : C.homology n ≅ (chainDegreeShortComplex C n).homology :=
  ShortComplex.homologyMapIso (C.isoSc' (c := ComplexShape.down ℕ) (n+1) n (n-1) (by simp) (by cases n <;> simp))

def chainClass (C : ChainComplex (ModuleCat.{u} ℚ) ℕ) (n : ℕ) : LinearMap.ker (chainDegreeShortComplex C n).g.hom →ₗ[ℚ] C.homology n :=
  (chainDegreeHomologyIso C n).inv.hom.comp (shortComplexHomologyClass (chainDegreeShortComplex C n))

theorem chainClass_surjective (C : ChainComplex (ModuleCat.{u} ℚ) ℕ) (n : ℕ) : Function.Surjective (chainClass C n) :=
  (chainDegreeHomologyIso C n).symm.toLinearEquiv.surjective.comp (shortComplexHomologyClass_surjective _)

set_option backward.isDefEq.respectTransparency false in
lemma chainClass_zero_iff_boundary (C : ChainComplex (ModuleCat.{u} ℚ) ℕ) (n : ℕ) (z : LinearMap.ker (chainDegreeShortComplex C n).g.hom) :
    chainClass C n z = 0 ↔ ∃ c : C.X (n+1), C.d (n+1) n c = z.1 := by
  change (chainDegreeHomologyIso C n).symm.toLinearEquiv (shortComplexHomologyClass (chainDegreeShortComplex C n) z) = 0 ↔ _
  rw [←map_zero (chainDegreeHomologyIso C n).symm.toLinearEquiv,(chainDegreeHomologyIso C n).symm.toLinearEquiv.injective.eq_iff]
  exact shortComplexHomologyClass_zero_iff_boundary (chainDegreeShortComplex C n) z

set_option backward.isDefEq.respectTransparency false in
lemma chainClass_eq_iff_boundary (C : ChainComplex (ModuleCat.{u} ℚ) ℕ) (n : ℕ) (z w : LinearMap.ker (chainDegreeShortComplex C n).g.hom) :
    chainClass C n z = chainClass C n w ↔ ∃ c : C.X (n+1), C.d (n+1) n c = z.1-w.1 := by
  rw [←sub_eq_zero,←map_sub,chainClass_zero_iff_boundary]
  rfl

set_option backward.isDefEq.respectTransparency false in
lemma chainClass_natural {C D : ChainComplex (ModuleCat.{u} ℚ) ℕ} (f : C ⟶ D) (n : ℕ)
    (z : LinearMap.ker (chainDegreeShortComplex C n).g.hom) :
    HomologicalComplex.homologyMap f n (chainClass C n z) =
      chainClass D n (shortComplexCycleMap ((shortComplexFunctor' _ _ (n+1) n (n-1)).map f) z) := by
  apply (chainDegreeHomologyIso D n).toLinearEquiv.injective
  have h := (natIsoSc' (ModuleCat.{u} ℚ) (ComplexShape.down ℕ) (n+1) n (n-1) (by simp) (by cases n <;> simp)).hom.naturality f
  have hnat := congrArg ((ShortComplex.homologyFunctor (ModuleCat.{u} ℚ)).map) h
  simp only [Functor.map_comp] at hnat
  have he := ConcreteCategory.congr_hom hnat (chainClass C n z)
  change (chainDegreeHomologyIso D n).hom (HomologicalComplex.homologyMap f n (chainClass C n z)) =
    (ShortComplex.homologyMap ((shortComplexFunctor' _ _ (n+1) n (n-1)).map f)) ((chainDegreeHomologyIso C n).hom (chainClass C n z)) at he
  have hc (E : ChainComplex (ModuleCat.{u} ℚ) ℕ) (a : LinearMap.ker (chainDegreeShortComplex E n).g.hom) :
      (chainDegreeHomologyIso E n).hom (chainClass E n a) = shortComplexHomologyClass (chainDegreeShortComplex E n) a :=
    ConcreteCategory.congr_hom (chainDegreeHomologyIso E n).inv_hom_id _
  rw [hc,shortComplexHomologyClass_natural] at he
  change _ = (chainDegreeHomologyIso D n).hom (chainClass D n _)
  rw [hc]
  exact he

end Novikov
