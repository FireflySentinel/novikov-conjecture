module

public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.Module.ULift
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Topology.CWComplex.Classical.Basic
public import Mathlib.Topology.DiscreteSubset
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.SetTheory.Cardinal.Free
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologicalComplexKernels
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

@[expose] public section

noncomputable section

namespace Novikov

open CategoryTheory AlgebraicTopology

universe u

def classifyingSpace (G : Type u) [Group G] : TopCat.{u} :=
  SSet.toTop.obj (nerve (SingleObj G))

def classifyingSpaceMap {G K : Type u} [Group G] [Group K] (f : G →* K) :
    classifyingSpace G ⟶ classifyingSpace K :=
  SSet.toTop.map (nerveMap ((SingleObj.mapHom G K) f))

def rationalSingularChains (X : TopCat.{u}) : ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  ((singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj (ModuleCat.of ℚ (ULift.{u} ℚ))).obj X

abbrev rationalHomology (X : TopCat.{u}) (n : ℕ) : ModuleCat.{u} ℚ :=
  ((singularHomologyFunctor (ModuleCat.{u} ℚ) n).obj (ModuleCat.of ℚ (ULift.{u} ℚ))).obj X

def rationalHomologyMap {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) :
    rationalHomology X n →ₗ[ℚ] rationalHomology Y n :=
  (((singularHomologyFunctor (ModuleCat.{u} ℚ) n).obj (ModuleCat.of ℚ (ULift.{u} ℚ))).map f).hom

abbrev rationalCohomology (X : TopCat.{u}) (n : ℕ) : Type u :=
  Module.Dual ℚ (rationalHomology X n)

def rationalCohomologyMap {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) :
    rationalCohomology Y n →ₗ[ℚ] rationalCohomology X n :=
  (rationalHomologyMap f n).dualMap

section DualHomology

open ShortComplex

variable (S : ShortComplex (ModuleCat.{u} ℚ))

attribute [local implicit_reducible] ShortComplex.moduleCatMk ShortComplex.moduleCatLeftHomologyData

abbrev dualShortComplex : ShortComplex (ModuleCat.{u} ℚ) :=
  ShortComplex.moduleCatMk S.g.hom.dualMap S.f.hom.dualMap (by
    ext φ a
    change φ (S.g (S.f a)) = 0
    rw [S.moduleCat_zero_apply, map_zero])

def cycleEvaluation : LinearMap.ker S.f.hom.dualMap →ₗ[ℚ]
    Module.Dual ℚ S.moduleCatLeftHomologyData.H where
  toFun φ := (LinearMap.range S.moduleCatToCycles).liftQ
    (φ.1.comp (LinearMap.ker S.g.hom).subtype) (by
      rintro _ ⟨a, rfl⟩
      change φ.1 (S.f a) = 0
      exact LinearMap.congr_fun (LinearMap.mem_ker.mp φ.2) a)
  map_add' φ ψ := by
    apply Submodule.linearMap_qext
    ext z
    rfl
  map_smul' a φ := by
    apply Submodule.linearMap_qext
    ext z
    rfl

def cohomologyEvaluation : (dualShortComplex S).moduleCatLeftHomologyData.H →ₗ[ℚ]
    Module.Dual ℚ S.moduleCatLeftHomologyData.H :=
  (LinearMap.range (dualShortComplex S).moduleCatToCycles).liftQ
    (cycleEvaluation S) (by
      rintro _ ⟨φ, rfl⟩
      apply LinearMap.mem_ker.mpr
      ext z
      induction z using Submodule.Quotient.induction_on with
      | H z =>
        change (show Module.Dual ℚ S.X₃ from φ) (S.g z.1) = 0
        rw [LinearMap.mem_ker.mp z.2, map_zero])

def dualHomologyEquiv : (dualShortComplex S).homology ≃ₗ[ℚ] Module.Dual ℚ S.homology :=
  (dualShortComplex S).moduleCatHomologyIso.toLinearEquiv.trans
    ((LinearEquiv.ofBijective (cohomologyEvaluation S) (by
      constructor
      · intro a b hab
        induction a using Submodule.Quotient.induction_on with
        | H φ =>
          induction b using Submodule.Quotient.induction_on with
          | H ψ =>
            rw [Submodule.Quotient.eq]
            have hv : (φ - ψ).1 ∈ (LinearMap.ker S.g.hom).dualAnnihilator := by
              rw [Submodule.mem_dualAnnihilator]
              intro z hz
              change (show Module.Dual ℚ S.X₂ from φ.1) z -
                (show Module.Dual ℚ S.X₂ from ψ.1) z = 0
              exact sub_eq_zero.mpr (LinearMap.congr_fun hab (Submodule.Quotient.mk ⟨z, hz⟩))
            rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hv
            obtain ⟨η, hη⟩ := hv
            exact ⟨η, Subtype.ext hη⟩
      · intro α
        let φ : Module.Dual ℚ S.X₂ := Subspace.dualLift (LinearMap.ker S.g.hom)
          (α.comp (LinearMap.range S.moduleCatToCycles).mkQ)
        have hφ : φ ∈ LinearMap.ker S.f.hom.dualMap := by
          apply LinearMap.mem_ker.mpr
          ext a
          change φ (S.f a) = 0
          dsimp only [φ]
          rw [Subspace.dualLift_of_mem (show S.f a ∈ LinearMap.ker S.g.hom by simp [S.moduleCat_zero_apply])]
          change α (Submodule.Quotient.mk (S.moduleCatToCycles a)) = 0
          rw [(Submodule.Quotient.mk_eq_zero _).2 (S.moduleCatToCycles.mem_range_self a), map_zero]
        refine ⟨Submodule.Quotient.mk ⟨φ, hφ⟩, ?_⟩
        ext z
        induction z using Submodule.Quotient.induction_on with
        | H z =>
          change φ z.1 = α (Submodule.Quotient.mk z)
          exact Subspace.dualLift_of_subtype z)).trans
      S.moduleCatHomologyIso.toLinearEquiv.dualMap)

end DualHomology

abbrev rationalCochainComplex (X : TopCat.{u}) : CochainComplex (ModuleCat.{u} ℚ) ℕ where
  X n := ModuleCat.of ℚ (Module.Dual ℚ ((rationalSingularChains X).X n))
  d i j := ModuleCat.ofHom ((rationalSingularChains X).d j i).hom.dualMap
  shape i j := by
    intro h
    ext φ a
    have hz := (rationalSingularChains X).shape j i (by simpa using h)
    rw [hz]
    simp
  d_comp_d' i j k h1 h2 := by
    rw [← ModuleCat.ofHom_comp, LinearMap.dualMap_comp_dualMap, ← ModuleCat.hom_comp]
    simp only [HomologicalComplex.d_comp_d, ModuleCat.hom_zero]
    ext φ a
    simp

def rationalCohomologyEquiv (X : TopCat.{u}) (n : ℕ) :
    (rationalCochainComplex X).homology n ≃ₗ[ℚ] rationalCohomology X n := by
  have hprev : (ComplexShape.up ℕ).prev n = (ComplexShape.down ℕ).next n := by cases n <;> simp
  have hnext : (ComplexShape.up ℕ).next n = (ComplexShape.down ℕ).prev n := by simp
  exact (ShortComplex.homologyMapIso ((rationalCochainComplex X).isoSc'
    (c := ComplexShape.up ℕ) _ _ _ hprev hnext)).toLinearEquiv.trans
      (dualHomologyEquiv ((rationalSingularChains X).sc n))

section PeriodicHomology

open scoped DirectSum

def periodicDegrees (p : ℕ) (d : ℤ) : Set ℕ := {n | ∃ k : ℤ, (n : ℤ) = d - p * k}

abbrev rationalPeriodicHomology (X : TopCat.{u}) (p : ℕ) (d : ℤ) : Type u :=
  ⨁ n : periodicDegrees p d, rationalHomology X n.1

def rationalPeriodicHomologyMap {X Y : TopCat.{u}} (f : X ⟶ Y) (p : ℕ) (d : ℤ) :
    rationalPeriodicHomology X p d →ₗ[ℚ] rationalPeriodicHomology Y p d :=
  DirectSum.lmap (fun n => rationalHomologyMap f n.1)

end PeriodicHomology

section Orientation

open Limits

abbrev integralSingularChainFunctor : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℤ) ℕ :=
  TopCat.toSSet ⋙ (SSet.chainComplexFunctor (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))

abbrev integralHomology (X : TopCat.{u}) (n : ℕ) : ModuleCat.{u} ℤ :=
  ((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj X

def integralHomologyMap {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) :
    integralHomology X n →ₗ[ℤ] integralHomology Y n :=
  (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map f).hom

def puncturedSpaceInclusion (X : TopCat.{u}) (x : X) :
    TopCat.of ({x}ᶜ : Set X) ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

def localIntegralChainComplex (X : TopCat.{u}) (x : X) : ChainComplex (ModuleCat.{u} ℤ) ℕ :=
  cokernel (integralSingularChainFunctor.map (puncturedSpaceInclusion X x))

abbrev localIntegralHomology (X : TopCat.{u}) (x : X) (n : ℕ) : ModuleCat.{u} ℤ :=
  (localIntegralChainComplex X x).homology n

def localIntegralHomologyMap (X : TopCat.{u}) (x : X) (n : ℕ) :
    integralHomology X n →ₗ[ℤ] localIntegralHomology X x n :=
  (HomologicalComplex.homologyMap (cokernel.π
    (integralSingularChainFunctor.map (puncturedSpaceInclusion X x))) n).hom

structure ClosedOrientedManifold (d : ℕ) where
  space : TopCat.{u}
  hausdorff : T2Space space
  compact : CompactSpace space
  secondCountable : SecondCountableTopology space
  charts : ChartedSpace (Fin d → ℝ) space
  fundamentalClass : integralHomology space d
  localOrientation : ∀ x : space, ∃ e : localIntegralHomology space x d ≃ₗ[ℤ] ℤ,
    e (localIntegralHomologyMap space x d fundamentalClass) = 1

def OrientationPreserving {d : ℕ} (M M' : ClosedOrientedManifold.{u} d)
    (ψ : ContinuousMap.HomotopyEquiv M'.space M.space) : Prop :=
  integralHomologyMap (TopCat.ofHom ψ.toFun) d M'.fundamentalClass = M.fundamentalClass

abbrev rationalScalarRestriction : ModuleCat.{u} ℚ ⥤ ModuleCat.{u} ℤ :=
  ModuleCat.restrictScalars (Int.castRingHom ℚ)

abbrev integralCoefficient : ModuleCat.{u} ℤ := ModuleCat.of ℤ (ULift.{u} ℤ)

abbrev rationalCoefficient : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)

def integralToRationalCoefficient : integralCoefficient.{u} ⟶
    rationalScalarRestriction.obj rationalCoefficient.{u} :=
  ModuleCat.ofHom (X := integralCoefficient.{u}) (Y := rationalScalarRestriction.obj rationalCoefficient.{u})
    ((LinearMap.toSpanSingleton ℤ _ (ULift.up (1 : ℚ))).comp ULift.moduleEquiv.toLinearMap)

abbrev rationalSingularChainFunctor : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  TopCat.toSSet ⋙ (SSet.chainComplexFunctor (ModuleCat.{u} ℚ)).obj rationalCoefficient.{u}

open scoped Simplicial

set_option backward.isDefEq.respectTransparency false in
def integralToRationalChainDegree (X : TopCat.{u}) (n : ℕ) :
    (integralSingularChainFunctor.obj X).X n ⟶
      rationalScalarRestriction.obj ((rationalSingularChainFunctor.obj X).X n) :=
  Sigma.desc (fun x : (TopCat.toSSet.obj X) _⦋n⦌ =>
    integralToRationalCoefficient ≫ rationalScalarRestriction.map
      ((TopCat.toSSet.obj X).ιChainComplex x (R := rationalCoefficient.{u})))

set_option backward.isDefEq.respectTransparency false in
def integralToRationalChainMap (X : TopCat.{u}) :
    integralSingularChainFunctor.obj X ⟶
      (rationalScalarRestriction.mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (rationalSingularChainFunctor.obj X) where
  f := integralToRationalChainDegree X
  comm' i j hij := by
    have ι_integralToRationalChainDegree (n : ℕ)
        (x : (TopCat.toSSet.obj X) _⦋n⦌) :
        (TopCat.toSSet.obj X).ιChainComplex x (R := integralCoefficient.{u}) ≫
          integralToRationalChainDegree X n = integralToRationalCoefficient ≫
          rationalScalarRestriction.map ((TopCat.toSSet.obj X).ιChainComplex x (R := rationalCoefficient.{u})) := by
      exact Sigma.ι_comp_desc _ _
    obtain rfl : i = j + 1 := by simpa [eq_comm] using hij
    apply SSet.chainComplex_hom_ext
    intro x
    rw [← Category.assoc, ι_integralToRationalChainDegree, Category.assoc]
    change _ ≫ _ ≫ rationalScalarRestriction.map ((rationalSingularChainFunctor.obj X).d (j+1) j) = _
    rw [← Functor.map_comp]
    let S := TopCat.toSSet.obj X
    change integralToRationalCoefficient ≫ rationalScalarRestriction.map
      (S.ιChainComplex x (R := rationalCoefficient.{u}) ≫ (S.chainComplex rationalCoefficient.{u}).d (j+1) j) =
      S.ιChainComplex x (R := integralCoefficient.{u}) ≫
        (S.chainComplex integralCoefficient.{u}).d (j+1) j ≫ integralToRationalChainDegree X j
    rw [SSet.ιChainComplex_d, Functor.map_sum]
    simp_rw [Functor.map_zsmul, Preadditive.comp_sum, Preadditive.comp_zsmul]
    rw [SSet.ιChainComplex_d_assoc, Preadditive.sum_comp]
    simp only [Preadditive.zsmul_comp]
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    exact (ι_integralToRationalChainDegree j (S.δ k x)).symm

set_option backward.isDefEq.respectTransparency false in
def integralToRationalHomology (X : TopCat.{u}) (n : ℕ) :
    integralHomology X n ⟶ rationalScalarRestriction.obj (rationalHomology X n) :=
  HomologicalComplex.homologyMap (integralToRationalChainMap X) n ≫
    (((rationalSingularChainFunctor.obj X).sc n).mapHomologyIso rationalScalarRestriction).hom

def ClosedOrientedManifold.rationalFundamentalClass {d : ℕ} (M : ClosedOrientedManifold.{u} d) :
    rationalHomology M.space d := integralToRationalHomology M.space d M.fundamentalClass

def higherSignatureZero {d : ℕ} {G : Type u} [Group G] (M : ClosedOrientedManifold.{u} d)
    (f : M.space ⟶ classifyingSpace G) (x : rationalCohomology (classifyingSpace G) d) : ℚ :=
  x (rationalHomologyMap f d M.rationalFundamentalClass)

end Orientation

section CupProduct

open scoped Simplicial
open Opposite SimplexCategory

def simplexInterval (a l n : ℕ) (h : a + l ≤ n) : ⦋l⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.mkHom
    { toFun := fun i => ⟨a + i.val, by omega⟩
      monotone' := fun i j hij => by change a + i.val ≤ a + j.val; omega }

def simplexRestriction (S : SSet.{u}) (a l n : ℕ) (h : a+l ≤ n) : S _⦋n⦌ → S _⦋l⦌ :=
  fun x => S.map (simplexInterval a l n h).op x

abbrev simplicialCochains (S : SSet.{u}) (n : ℕ) : Type u := S _⦋n⦌ → ℚ

def simplicialCoboundary {S : SSet.{u}} {n : ℕ} (c : simplicialCochains S n) :
    simplicialCochains S (n+1) :=
  fun x => ∑ i : Fin (n+2), (-1 : ℚ)^i.val * c (S.δ i x)

def simplicialCup {S : SSet.{u}} {p q : ℕ} (c : simplicialCochains S p) (d : simplicialCochains S q) :
    simplicialCochains S (p+q) := fun x =>
  c (simplexRestriction S 0 p (p+q) (by omega) x) *
    d (simplexRestriction S p q (p+q) (by omega) x)

open Limits

def simplicialCochainValues (S : SSet.{u}) (n : ℕ)
    (φ : Module.Dual ℚ ((S.chainComplex rationalCoefficient.{u}).X n)) :
    simplicialCochains S n := fun x => φ ((S.ιChainComplex x (R := rationalCoefficient.{u})) (ULift.up 1))

def simplicialCochainLift (S : SSet.{u}) (n : ℕ) (c : simplicialCochains S n) :
    (S.chainComplex rationalCoefficient.{u}).X n ⟶ rationalCoefficient.{u} :=
  Sigma.desc fun x : S _⦋n⦌ => ModuleCat.ofHom (X := rationalCoefficient.{u}) (Y := rationalCoefficient.{u})
    ((LinearMap.toSpanSingleton ℚ _ (ULift.up (c x))).comp ULift.moduleEquiv.toLinearMap)

def simplicialCochainOfValues (S : SSet.{u}) (n : ℕ) (c : simplicialCochains S n) :
    Module.Dual ℚ ((S.chainComplex rationalCoefficient.{u}).X n) :=
  ULift.moduleEquiv.toLinearMap.comp (simplicialCochainLift S n c).hom

def rationalCupCochains (X : TopCat.{u}) (p q : ℕ)
    (c : (rationalCochainComplex X).X p) (d : (rationalCochainComplex X).X q) :
    (rationalCochainComplex X).X (p+q) :=
  simplicialCochainOfValues (TopCat.toSSet.obj X) (p+q)
    (simplicialCup (simplicialCochainValues (TopCat.toSSet.obj X) p c)
      (simplicialCochainValues (TopCat.toSSet.obj X) q d))

def rationalCupCochainsAt (X : TopCat.{u}) (p q r : ℕ) (h : p+q = r)
    (c : (rationalCochainComplex X).X p) (d : (rationalCochainComplex X).X q) :
    (rationalCochainComplex X).X r :=
  let S := TopCat.toSSet.obj X
  simplicialCochainOfValues S r (fun x =>
    (simplicialCochainValues S p c) (simplexRestriction S 0 p r (by omega) x) *
    (simplicialCochainValues S q d) (simplexRestriction S p q r (by omega) x))

open ShortComplex

attribute [local implicit_reducible] HomologicalComplex.shortComplexFunctor ShortComplex.moduleCatLeftHomologyData

abbrev rationalDegreeShortComplex (X : TopCat.{u}) (n : ℕ) : ShortComplex (ModuleCat.{u} ℚ) :=
  (rationalCochainComplex X).sc' (n-1) n (n+1)

abbrev rationalCocycle (X : TopCat.{u}) (n : ℕ) : Type u :=
  LinearMap.ker (rationalDegreeShortComplex X n).g.hom

def rationalCohomologyClassEquiv (X : TopCat.{u}) (n : ℕ) :
    (rationalDegreeShortComplex X n).moduleCatLeftHomologyData.H ≃ₗ[ℚ] rationalCohomology X n :=
  (rationalDegreeShortComplex X n).moduleCatHomologyIso.toLinearEquiv.symm.trans
    ((ShortComplex.homologyMapIso ((rationalCochainComplex X).isoSc'
      (c := ComplexShape.up ℕ) (n-1) n (n+1) (by cases n <;> simp) (by simp)).symm).toLinearEquiv.trans
        (rationalCohomologyEquiv X n))

def rationalCohomologyClass (X : TopCat.{u}) (n : ℕ) : rationalCocycle X n →ₗ[ℚ] rationalCohomology X n :=
  (rationalCohomologyClassEquiv X n).toLinearMap.comp
    (LinearMap.range (rationalDegreeShortComplex X n).moduleCatToCycles).mkQ

set_option backward.isDefEq.respectTransparency false in
def rationalCupCocycles (X : TopCat.{u}) (p q : ℕ) (c : rationalCocycle X p) (d : rationalCocycle X q) :
    rationalCocycle X (p+q) :=
  ⟨rationalCupCochains X p q c.1 d.1, by
    have simplexInterval_comp_face_before (a l n : ℕ) (h : a+l ≤ n)
        (i : Fin (n+2)) (hi : i.val ≤ a) :
        simplexInterval a l n h ≫ SimplexCategory.δ i =
          simplexInterval (a+1) l (n+1) (by omega) := by
      apply SimplexCategory.Hom.ext
      ext k
      change Fin (l+1) at k
      change (i.succAbove ⟨a+k.val, by omega⟩).val = a+1+k.val
      rw [Fin.succAbove_of_le_castSucc]
      · simp; omega
      · change i.val ≤ a + k.val
        omega
    have simplexInterval_comp_face_after (a l n : ℕ) (h : a+l ≤ n)
        (i : Fin (n+2)) (hi : a+l < i.val) :
        simplexInterval a l n h ≫ SimplexCategory.δ i = simplexInterval a l (n+1) (by omega) := by
      apply SimplexCategory.Hom.ext
      ext k
      change Fin (l+1) at k
      change (i.succAbove ⟨a+k.val, by omega⟩).val = a+k.val
      rw [Fin.succAbove_of_castSucc_lt]
      · rfl
      · change a + k.val < i.val
        omega
    have simplexInterval_comp_face_within (a l n : ℕ) (h : a+l ≤ n)
        (k : Fin (l+2)) :
        simplexInterval a l n h ≫ SimplexCategory.δ ⟨a+k.val, by omega⟩ =
          SimplexCategory.δ k ≫ simplexInterval a (l+1) (n+1) (by omega) := by
      apply SimplexCategory.Hom.ext
      ext j
      change Fin (l+1) at j
      change ((⟨a+k.val, by omega⟩ : Fin (n+2)).succAbove ⟨a+j.val, by omega⟩).val = a + (k.succAbove j).val
      simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
      split_ifs <;> simp_all; omega
    have simplexRestriction_face_before (S : SSet.{u}) (a l n : ℕ) (h : a+l ≤ n)
        (i : Fin (n+2)) (hi : i.val ≤ a) (x : S _⦋n+1⦌) :
        simplexRestriction S a l n h (S.δ i x) =
          simplexRestriction S (a+1) l (n+1) (by omega) x := by
      unfold simplexRestriction
      change S.map (simplexInterval a l n h).op (S.map (SimplexCategory.δ i).op x) = _
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
        simplexInterval_comp_face_before a l n h i hi]
    have simplexRestriction_face_after (S : SSet.{u}) (a l n : ℕ) (h : a+l ≤ n)
        (i : Fin (n+2)) (hi : a+l < i.val) (x : S _⦋n+1⦌) :
        simplexRestriction S a l n h (S.δ i x) =
          simplexRestriction S a l (n+1) (by omega) x := by
      unfold simplexRestriction
      change S.map (simplexInterval a l n h).op (S.map (SimplexCategory.δ i).op x) = _
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
        simplexInterval_comp_face_after a l n h i hi]
    have simplexRestriction_face_within (S : SSet.{u}) (a l n : ℕ) (h : a+l ≤ n)
        (k : Fin (l+2)) (x : S _⦋n+1⦌) :
        simplexRestriction S a l n h (S.δ ⟨a+k.val, by omega⟩ x) =
          S.δ k (simplexRestriction S a (l+1) (n+1) (by omega) x) := by
      unfold simplexRestriction
      change S.map (simplexInterval a l n h).op (S.map (SimplexCategory.δ ⟨a+k.val, by omega⟩).op x) =
        S.map (SimplexCategory.δ k).op (S.map (simplexInterval a (l+1) (n+1) (by omega)).op x)
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
        ← Functor.map_comp, ← op_comp, ← op_comp, simplexInterval_comp_face_within a l n h k]
    have faceLast_comp_interval (a l n : ℕ) (h : a+l+1 ≤ n) :
        SimplexCategory.δ (Fin.last (l+1)) ≫ simplexInterval a (l+1) n (by omega) =
          simplexInterval a l n (by omega) := by
      apply SimplexCategory.Hom.ext
      ext j
      change Fin (l+1) at j
      change a + ((Fin.last (l+1)).succAbove j).val = a+j.val
      rw [Fin.succAbove_of_castSucc_lt]
      · rfl
      · change j.val < l+1
        omega
    have faceFirst_comp_interval (a l n : ℕ) (h : a+l+1 ≤ n) :
        SimplexCategory.δ (0 : Fin (l+2)) ≫ simplexInterval a (l+1) n (by omega) =
          simplexInterval (a+1) l n (by omega) := by
      apply SimplexCategory.Hom.ext
      ext j
      change Fin (l+1) at j
      change a + ((0 : Fin (l+2)).succAbove j).val = a+1+j.val
      rw [Fin.succAbove_of_le_castSucc]
      · simp; omega
      · simp
    have faceLast_restriction (S : SSet.{u}) (a l n : ℕ) (h : a+l+1 ≤ n) (x : S _⦋n⦌) :
        S.δ (Fin.last (l+1)) (simplexRestriction S a (l+1) n (by omega) x) =
          simplexRestriction S a l n (by omega) x := by
      unfold simplexRestriction
      change S.map (SimplexCategory.δ (Fin.last (l+1))).op
        (S.map (simplexInterval a (l+1) n (by omega)).op x) = _
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, faceLast_comp_interval]
    have faceFirst_restriction (S : SSet.{u}) (a l n : ℕ) (h : a+l+1 ≤ n) (x : S _⦋n⦌) :
        S.δ (0 : Fin (l+2)) (simplexRestriction S a (l+1) n (by omega) x) =
          simplexRestriction S (a+1) l n (by omega) x := by
      unfold simplexRestriction
      change S.map (SimplexCategory.δ (0 : Fin (l+2))).op
        (S.map (simplexInterval a (l+1) n (by omega)).op x) = _
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, faceFirst_comp_interval]
    have split_fin_sum (m n : ℕ) (f : Fin (m+n+2) → ℚ) :
        (∑ i, f i) = (∑ i : Fin (m+1), f ⟨i.val, i.isLt.trans_le (Nat.le_trans (Nat.succ_le_succ (Nat.le_add_right m n)) (Nat.le_succ (m+n+1)))⟩) +
          ∑ i : Fin (n+1), f ⟨m+1+i.val, (Nat.add_lt_add_left i.isLt (m+1)).trans_le (le_of_eq (add_add_add_comm m 1 n 1))⟩ := by
      have h : m+n+2 = (m+1)+(n+1) := by omega
      calc
        _ = ∑ i : Fin ((m+1)+(n+1)), f (Fin.cast h.symm i) :=
          Fintype.sum_equiv (Fin.castOrderIso h).toEquiv _ _ (fun i => by simp)
        _ = _ := by rw [Fin.sum_univ_add]; rfl
    have simplicialCup_leibniz {S : SSet.{u}} {p q : ℕ}
        (c : simplicialCochains S p) (d : simplicialCochains S q) (x : S _⦋p+q+1⦌) :
        simplicialCoboundary (simplicialCup c d) x =
          simplicialCoboundary c (simplexRestriction S 0 (p+1) (p+q+1) (by omega) x) *
            d (simplexRestriction S (p+1) q (p+q+1) (by omega) x) +
          (-1 : ℚ)^p * c (simplexRestriction S 0 p (p+q+1) (by omega) x) *
            simplicialCoboundary d (simplexRestriction S p (q+1) (p+q+1) (by omega) x) := by
      let F := simplexRestriction S 0 (p+1) (p+q+1) (by omega) x
      let B := simplexRestriction S (p+1) q (p+q+1) (by omega) x
      let F' := simplexRestriction S 0 p (p+q+1) (by omega) x
      let B' := simplexRestriction S p (q+1) (p+q+1) (by omega) x
      change _ = simplicialCoboundary c F * d B + (-1 : ℚ)^p * c F' * simplicialCoboundary d B'
      unfold simplicialCoboundary simplicialCup
      rw [split_fin_sum p q]
      have hA : (∑ i : Fin (p+1), (-1 : ℚ)^i.val *
          (c (simplexRestriction S 0 p (p+q) (by omega) (S.δ ⟨i.val, by omega⟩ x)) *
           d (simplexRestriction S p q (p+q) (by omega) (S.δ ⟨i.val, by omega⟩ x)))) =
            (∑ i : Fin (p+1), (-1 : ℚ)^i.val * c (S.δ i.castSucc F)) * d B := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        have hfront := simplexRestriction_face_within S 0 p (p+q) (by omega) i.castSucc x
        simp only [zero_add, Fin.val_castSucc] at hfront
        rw [hfront, simplexRestriction_face_before S p q (p+q) (by omega)
          ⟨i.val, by omega⟩ (by change i.val ≤ p; omega) x]
        dsimp only [F,B]
        ring
      have hD : (∑ i : Fin (q+1), (-1 : ℚ)^(p+1+i.val) *
          (c (simplexRestriction S 0 p (p+q) (by omega) (S.δ ⟨p+1+i.val, by omega⟩ x)) *
           d (simplexRestriction S p q (p+q) (by omega) (S.δ ⟨p+1+i.val, by omega⟩ x)))) =
            (-1 : ℚ)^p * c F' * ∑ i : Fin (q+1), (-1 : ℚ)^i.succ.val * d (S.δ i.succ B') := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        have hback := simplexRestriction_face_within S p q (p+q) (by omega) i.succ x
        have hi : (⟨p+i.succ.val, by omega⟩ : Fin (p+q+2)) = ⟨p+1+i.val, by omega⟩ := by
          ext; simp; omega
        rw [hi] at hback
        rw [hback, simplexRestriction_face_after S 0 p (p+q) (by omega)
          ⟨p+1+i.val, by omega⟩ (by change 0+p < p+1+i.val; omega) x]
        dsimp only [F',B']
        have hpow : (-1 : ℚ)^(p+1+i.val) = (-1 : ℚ)^p * (-1 : ℚ)^i.succ.val := by
          rw [show p+1+i.val = p+i.succ.val by simp; omega, pow_add]
        rw [hpow]
        ring
      rw [hA, hD]
      have hFsum := Fin.sum_univ_castSucc (fun i : Fin (p+2) => (-1 : ℚ)^i.val * c (S.δ i F))
      have hBsum := Fin.sum_univ_succ (fun i : Fin (q+2) => (-1 : ℚ)^i.val * d (S.δ i B'))
      rw [hFsum, hBsum]
      have hF := faceLast_restriction S 0 p (p+q+1) (by omega) x
      have hB := faceFirst_restriction S p q (p+q+1) (by omega) x
      change S.δ (Fin.last (p+1)) F = F' at hF
      change S.δ (0 : Fin (q+2)) B' = B at hB
      rw [hF, hB, Fin.val_last, Fin.val_zero, pow_zero, pow_succ]
      simp only [Fin.val_castSucc]
      ring
    have simplicialCochainValues_ofValues (S : SSet.{u}) (n : ℕ) (c : simplicialCochains S n) :
        simplicialCochainValues S n (simplicialCochainOfValues S n c) = c := by
      funext x
      have h := ConcreteCategory.congr_hom (show S.ιChainComplex x (R := rationalCoefficient.{u}) ≫
          simplicialCochainLift S n c = ModuleCat.ofHom (X := rationalCoefficient.{u}) (Y := rationalCoefficient.{u})
            ((LinearMap.toSpanSingleton ℚ _ (ULift.up (c x))).comp ULift.moduleEquiv.toLinearMap) from
        Sigma.ι_comp_desc _ _) (ULift.up 1)
      change (simplicialCochainLift S n c) ((S.ιChainComplex x (R := rationalCoefficient.{u})) (ULift.up 1)) = ULift.up (1 • c x) at h
      simp only [one_smul] at h
      exact congrArg ULift.down h
    have simplicialCochainValues_injective (S : SSet.{u}) (n : ℕ) :
        Function.Injective (simplicialCochainValues S n) := by
      intro φ ψ h
      have h' : ModuleCat.ofHom (X := (S.chainComplex rationalCoefficient.{u}).X n) (Y := rationalCoefficient.{u})
          (ULift.moduleEquiv.symm.toLinearMap.comp φ) =
        ModuleCat.ofHom (X := (S.chainComplex rationalCoefficient.{u}).X n) (Y := rationalCoefficient.{u})
          (ULift.moduleEquiv.symm.toLinearMap.comp ψ) := by
        apply SSet.chainComplex_hom_ext
        intro x
        apply ModuleCat.hom_ext
        ext a
        change φ ((S.ιChainComplex x (R := rationalCoefficient.{u})) a) = ψ ((S.ιChainComplex x (R := rationalCoefficient.{u})) a)
        have ha : a = a.down • (ULift.up 1 : ULift.{u} ℚ) := by ext; simp
        rw [ha]
        simp only [map_smul, smul_eq_mul]
        exact congrArg (a.down * ·) (congrFun h x)
      apply LinearMap.ext
      intro a
      exact congrArg ULift.down (ConcreteCategory.congr_hom h' a)
    have simplicialCochainValues_coboundary (S : SSet.{u}) (n : ℕ)
        (φ : Module.Dual ℚ ((S.chainComplex rationalCoefficient.{u}).X n)) :
        simplicialCochainValues S (n+1) (((S.chainComplex rationalCoefficient.{u}).d (n+1) n).hom.dualMap φ) =
          simplicialCoboundary (simplicialCochainValues S n φ) := by
      funext x
      have h := ConcreteCategory.congr_hom (S.ιChainComplex_d rationalCoefficient.{u} x) (ULift.up 1)
      change ((S.chainComplex rationalCoefficient.{u}).d (n+1) n) ((S.ιChainComplex x (R := rationalCoefficient.{u})) (ULift.up 1)) = _ at h
      change φ (((S.chainComplex rationalCoefficient.{u}).d (n+1) n) ((S.ιChainComplex x (R := rationalCoefficient.{u})) (ULift.up 1))) = _
      rw [h]
      simp [simplicialCoboundary, simplicialCochainValues, ModuleCat.hom_sum, LinearMap.sum_apply, zsmul_eq_mul]
    have simplicialCup_cocycle {S : SSet.{u}} {p q : ℕ}
        (c : simplicialCochains S p) (d : simplicialCochains S q)
        (hc : simplicialCoboundary c = 0) (hd : simplicialCoboundary d = 0) :
        simplicialCoboundary (simplicialCup c d) = 0 := by
      funext x
      rw [simplicialCup_leibniz c d x, hc, hd]
      simp
    have rationalCupCochains_cocycle (X : TopCat.{u}) (p q : ℕ)
        (c : (rationalCochainComplex X).X p) (d : (rationalCochainComplex X).X q)
        (hc : (rationalCochainComplex X).d p (p+1) c = 0)
        (hd : (rationalCochainComplex X).d q (q+1) d = 0) :
        (rationalCochainComplex X).d (p+q) (p+q+1) (rationalCupCochains X p q c d) = 0 := by
      let S := TopCat.toSSet.obj X
      apply simplicialCochainValues_injective S (p+q+1)
      change simplicialCochainValues S (p+q+1)
        (((S.chainComplex rationalCoefficient.{u}).d (p+q+1) (p+q)).hom.dualMap
          (rationalCupCochains X p q c d)) = 0
      rw [simplicialCochainValues_coboundary]
      change simplicialCoboundary (simplicialCochainValues S (p+q) (simplicialCochainOfValues S (p+q) _)) = 0
      rw [simplicialCochainValues_ofValues]
      apply simplicialCup_cocycle
      · rw [← simplicialCochainValues_coboundary]
        change simplicialCochainValues S (p+1) ((rationalCochainComplex X).d p (p+1) c) = 0
        rw [hc]
        rfl
      · rw [← simplicialCochainValues_coboundary]
        change simplicialCochainValues S (q+1) ((rationalCochainComplex X).d q (q+1) d) = 0
        rw [hd]
        rfl
    exact LinearMap.mem_ker.mpr (rationalCupCochains_cocycle X p q c.1 d.1
      (LinearMap.mem_ker.mp c.2) (LinearMap.mem_ker.mp d.2))⟩

set_option backward.isDefEq.respectTransparency false in
def rationalCupCocyclesAt (X : TopCat.{u}) (p q r : ℕ) (h : p+q = r)
    (c : rationalCocycle X p) (d : rationalCocycle X q) : rationalCocycle X r :=
  ⟨rationalCupCochainsAt X p q r h c.1 d.1, by
    subst r
    exact (rationalCupCocycles X p q c d).2⟩

def rationalCohomologyRepresentative (X : TopCat.{u}) (n : ℕ) (a : rationalCohomology X n) : rationalCocycle X n :=
  ((show Function.Surjective (rationalCohomologyClass X n) from
    (rationalCohomologyClassEquiv X n).surjective.comp
      (Submodule.Quotient.mk_surjective (LinearMap.range (rationalDegreeShortComplex X n).moduleCatToCycles))) a).choose

def rationalCupProduct (X : TopCat.{u}) (p q r : ℕ) (h : p+q = r)
    (a : rationalCohomology X p) (b : rationalCohomology X q) : rationalCohomology X r :=
  rationalCohomologyClass X r (rationalCupCocyclesAt X p q r h
    (rationalCohomologyRepresentative X p a) (rationalCohomologyRepresentative X q b))

set_option backward.isDefEq.respectTransparency false in
def rationalCohomologyUnitCocycle (X : TopCat.{u}) : rationalCocycle X 0 := by
  have simplicialCochainValues_ofValues (S : SSet.{u}) (n : ℕ) (c : simplicialCochains S n) :
      simplicialCochainValues S n (simplicialCochainOfValues S n c) = c := by
    funext x
    have h := ConcreteCategory.congr_hom (show S.ιChainComplex x (R := rationalCoefficient.{u}) ≫
        simplicialCochainLift S n c = ModuleCat.ofHom (X := rationalCoefficient.{u}) (Y := rationalCoefficient.{u})
          ((LinearMap.toSpanSingleton ℚ _ (ULift.up (c x))).comp ULift.moduleEquiv.toLinearMap) from
      Sigma.ι_comp_desc _ _) (ULift.up 1)
    change (simplicialCochainLift S n c) ((S.ιChainComplex x (R := rationalCoefficient.{u})) (ULift.up 1)) = ULift.up (1 • c x) at h
    simp only [one_smul] at h
    exact congrArg ULift.down h
  have simplicialCochainValues_injective (S : SSet.{u}) (n : ℕ) :
      Function.Injective (simplicialCochainValues S n) := by
    intro φ ψ h
    have h' : ModuleCat.ofHom (X := (S.chainComplex rationalCoefficient.{u}).X n) (Y := rationalCoefficient.{u})
        (ULift.moduleEquiv.symm.toLinearMap.comp φ) =
      ModuleCat.ofHom (X := (S.chainComplex rationalCoefficient.{u}).X n) (Y := rationalCoefficient.{u})
        (ULift.moduleEquiv.symm.toLinearMap.comp ψ) := by
      apply SSet.chainComplex_hom_ext
      intro x
      apply ModuleCat.hom_ext
      ext a
      change φ ((S.ιChainComplex x (R := rationalCoefficient.{u})) a) = ψ ((S.ιChainComplex x (R := rationalCoefficient.{u})) a)
      have ha : a = a.down • (ULift.up 1 : ULift.{u} ℚ) := by ext; simp
      rw [ha]
      simp only [map_smul, smul_eq_mul]
      exact congrArg (a.down * ·) (congrFun h x)
    apply LinearMap.ext
    intro a
    exact congrArg ULift.down (ConcreteCategory.congr_hom h' a)
  have simplicialCochainValues_coboundary (S : SSet.{u}) (n : ℕ)
      (φ : Module.Dual ℚ ((S.chainComplex rationalCoefficient.{u}).X n)) :
      simplicialCochainValues S (n+1) (((S.chainComplex rationalCoefficient.{u}).d (n+1) n).hom.dualMap φ) =
        simplicialCoboundary (simplicialCochainValues S n φ) := by
    funext x
    have h := ConcreteCategory.congr_hom (S.ιChainComplex_d rationalCoefficient.{u} x) (ULift.up 1)
    change ((S.chainComplex rationalCoefficient.{u}).d (n+1) n) ((S.ιChainComplex x (R := rationalCoefficient.{u})) (ULift.up 1)) = _ at h
    change φ (((S.chainComplex rationalCoefficient.{u}).d (n+1) n) ((S.ιChainComplex x (R := rationalCoefficient.{u})) (ULift.up 1))) = _
    rw [h]
    simp [simplicialCoboundary, simplicialCochainValues, ModuleCat.hom_sum, LinearMap.sum_apply, zsmul_eq_mul]
  let S := TopCat.toSSet.obj X
  refine ⟨simplicialCochainOfValues S 0 (fun _ => 1), ?_⟩
  apply LinearMap.mem_ker.mpr
  change (rationalCochainComplex X).d 0 1 _ = 0
  apply simplicialCochainValues_injective S 1
  change simplicialCochainValues S 1 (((S.chainComplex rationalCoefficient.{u}).d 1 0).hom.dualMap
    (simplicialCochainOfValues S 0 (fun _ => 1))) = 0
  rw [simplicialCochainValues_coboundary, simplicialCochainValues_ofValues]
  funext x
  change (∑ i : Fin 2, (-1 : ℚ)^i.val * 1) = 0
  rw [Fin.sum_univ_two]
  norm_num

def rationalCohomologyUnit (X : TopCat.{u}) : rationalCohomology X 0 :=
  rationalCohomologyClass X 0 (rationalCohomologyUnitCocycle X)

def cupCharacteristicNumber {d : ℕ} {G : Type u} [Group G] (M : ClosedOrientedManifold.{u} d)
    (f : M.space ⟶ classifyingSpace G) (p q : ℕ) (h : p+q=d)
    (x : rationalCohomology (classifyingSpace G) p) (c : rationalCohomology M.space q) : ℚ :=
  (rationalCupProduct M.space p q d h (rationalCohomologyMap f p x) c) M.rationalFundamentalClass

end CupProduct

end Novikov
