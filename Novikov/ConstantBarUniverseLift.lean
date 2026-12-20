module

public import Novikov.AugmentationScalarCoefficients
public import Novikov.RelativeAssemblyComplexification
public import Novikov.ModuleBarUniverseLift

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicTopology HomologicalComplex Opposite
open scoped Classical Simplicial DirectSum

namespace Novikov

section ConstantBarLift

variable {C : Type} [Category C] (V : ModuleCat.{0} ℚ)

abbrev largeRationalModule (V : ModuleCat.{0} ℚ) :=
  (ModuleCat.uliftFunctor.{1,0} ℚ).obj V

def constantBarLiftHomologyEquiv (p : ℕ) :
    ((moduleBarComplex.{0,1} ((Functor.const C).obj (largeRationalModule V))).homology p : Type 1)
      ≃ₗ[ℚ] ((moduleBarComplex.{0,0} ((Functor.const C).obj V)).homology p : Type) := by
  let F := (Functor.const C).obj V
  let A := moduleBarComplex.{0,0} F
  let B := (rationalModuleUniverseLift.mapHomologicalComplex (ComplexShape.down ℕ)).obj A
  let e := moduleBarLiftComplexIso F ≪≫
    moduleBarComplexCoefficientIso (Functor.constComp C V rationalModuleUniverseLift)
  let h : B.homology p ≅ rationalModuleUniverseLift.obj (A.homology p) :=
    (A.sc p).mapHomologyIso rationalModuleUniverseLift
  let liftBack : (rationalModuleUniverseLift.obj (A.homology p) : Type 1) ≃ₗ[ℚ] (A.homology p : Type) :=
    ULift.moduleEquiv
  exact (((homologyFunctor (ModuleCat.{1} ℚ) (ComplexShape.down ℕ) p).mapIso e.symm ≪≫ h).toLinearEquiv).trans
    liftBack

end ConstantBarLift

variable (G : Type) [Group G]

def augmentationModuleEvenLiftIso (k : ℤ) :
    augmentationModule G (2*k) ≅ largeRationalModule rationalCoefficient.{0} :=
  (((augmentationModuleEvenEquiv G k).trans ULift.moduleEquiv.symm).trans
    ULift.moduleEquiv.symm).toModuleIso

def trivialOrbitEvenAugmentationHomologyEquiv (k : ℤ) (p : ℕ) :
    ((moduleBarComplex.{0,1} ((Functor.const (Orbit.TrivialOrbits G).FullSubcategory).obj
      (augmentationModule G (2*k)))).homology p : Type 1) ≃ₗ[ℚ]
      rationalHomology (classifyingSpace G) p :=
  ((homologyFunctor _ _ p).mapIso
    (moduleBarComplexCoefficientIso ((Functor.const _).mapIso (augmentationModuleEvenLiftIso G k)))).toLinearEquiv.trans
    ((constantBarLiftHomologyEquiv rationalCoefficient.{0} p).trans
      (trivialOrbitRationalBarHomologyIso G p).toLinearEquiv)

def trivialEvenFamilyLHomologyEquiv (k : ℤ) (p : ℕ) :
    (rationalFamilyLHomology (Orbit.TrivialOrbits G) (2*k) p : Type 1) ≃ₗ[ℚ]
      rationalHomology (classifyingSpace G) p :=
  ((homologyFunctor _ _ p).mapIso
    (moduleBarComplexCoefficientIso (trivialRationalAugmentationIso G (2*k)))).toLinearEquiv.trans
    (trivialOrbitEvenAugmentationHomologyEquiv G k p)

theorem trivialOddFamilyLHomologySubsingleton (q : ℤ) (h : Odd q) (p : ℕ) :
    Subsingleton (rationalFamilyLHomology (Orbit.TrivialOrbits G) q p : Type 1) := by
  let A := familyBarComplex (Orbit.TrivialOrbits G) q
  have hn : CategoryTheory.Limits.IsZero (A.sc p).X₂ := by
    change CategoryTheory.Limits.IsZero (A.X p)
    let : Subsingleton (A.X p : Type 1) := oddFamilyBarSubsingleton (P:=Orbit.TrivialOrbits G)
      (fun K hK => by change K.subgroup = ⊥ at hK; rw [hK]; infer_instance) q h p
    exact ModuleCat.isZero_of_subsingleton _
  exact ModuleCat.subsingleton_of_isZero (ShortComplex.isZero_homology_of_isZero_X₂ (A.sc p) hn)

abbrev TrivialFamilyLRow (j : ℤ) (p : ℕ) :=
  (rationalFamilyLHomology (Orbit.TrivialOrbits G) (j-p) p : Type 1)

theorem trivialFamilyLRowOdd (j : ℤ) (p : ℕ) (h : p ∉ periodicDegrees 2 j) :
    Subsingleton (TrivialFamilyLRow G j p) := by
  apply trivialOddFamilyLHomologySubsingleton
  rcases Int.even_or_odd (j-p) with hq | hq
  · obtain ⟨k,hk⟩ := hq
    exact (h ⟨k, by omega⟩).elim
  · exact hq

def trivialFamilyLRowEvenEquiv (j : ℤ) (p : periodicDegrees 2 j) :
    TrivialFamilyLRow G j p.val ≃ₗ[ℚ] rationalHomology (classifyingSpace G) p.val :=
  let k := p.property.choose
  let e : 2*k = j - (p.val : ℤ) := by
    have hh := p.property.choose_spec
    omega
  cast (congrArg (fun q : ℤ =>
    (rationalFamilyLHomology (Orbit.TrivialOrbits G) q p.val : Type 1) ≃ₗ[ℚ]
      rationalHomology (classifyingSpace G) p.val) e) (trivialEvenFamilyLHomologyEquiv G k p.val)

def trivialFamilyLRestrictEven (j : ℤ) :
    (⨁ p, TrivialFamilyLRow G j p) →ₗ[ℚ] ⨁ p : periodicDegrees 2 j, TrivialFamilyLRow G j p.val where
  toFun := DFinsupp.subtypeDomain (· ∈ periodicDegrees 2 j)
  map_add' a b := DFinsupp.subtypeDomain_add a b
  map_smul' r a := by ext p; rfl

theorem trivialFamilyLRestrictEven_bijective (j : ℤ) :
    Function.Bijective (trivialFamilyLRestrictEven G j) := by
  constructor
  · intro a b h
    ext p
    by_cases hp : p ∈ periodicDegrees 2 j
    · exact congrArg (fun z : ⨁ p : periodicDegrees 2 j, TrivialFamilyLRow G j p.val => z ⟨p,hp⟩) h
    · exact @Subsingleton.elim _ (trivialFamilyLRowOdd G j p hp) _ _
  · intro y
    induction y using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | add y z hy hz =>
      obtain ⟨a,ha⟩ := hy
      obtain ⟨b,hb⟩ := hz
      exact ⟨a+b, by rw [map_add,ha,hb]⟩
    | of p y =>
      refine ⟨DirectSum.of (TrivialFamilyLRow G j) p.val y, ?_⟩
      ext q
      change DirectSum.of (TrivialFamilyLRow G j) p.val y q.val =
        DirectSum.of (fun p : periodicDegrees 2 j => TrivialFamilyLRow G j p.val) p y q
      by_cases h : q = p
      · subst q
        simp
      · have h' : q.val ≠ p.val := fun h' => h (Subtype.ext h')
        rw [DirectSum.of_eq_of_ne _ _ _ h', DirectSum.of_eq_of_ne _ _ _ h]

def trivialFamilyLTwoPeriodicEquiv (j : ℤ) :
    (⨁ p, TrivialFamilyLRow G j p) ≃ₗ[ℚ] rationalPeriodicHomology (classifyingSpace G) 2 j :=
  (LinearEquiv.ofBijective (trivialFamilyLRestrictEven G j)
    (trivialFamilyLRestrictEven_bijective G j)).trans
      (DirectSum.congrLinearEquiv (trivialFamilyLRowEvenEquiv G j))

end Novikov
